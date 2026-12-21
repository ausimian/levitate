module

public import Std.Async.ContextAsync
public import Std.Sync.Semaphore
public import Std.Http.Data
public import Updraft.Upgrade
public import Updraft.WebSocket.Machine

/-!
# Sessions

A WebSocket session over an `UpgradedStream`: it reads frames with the pure `Machine`, sends the
frames it asks for, and closes the stream once the session ends.

One task receives, and closes the session; any task may send. `receive` answers pings and the
peer's close frame as it reads, so a session that is not read does not answer them.
-/

public section

namespace Updraft.WebSocketServer

open Std Std.Async Std.Http Updraft.WebSocket

/-- How sessions behave. -/
structure SessionConfig where
  /-- How frames are read: the largest message accepted. -/
  machine : Machine.Config := {}
  /--
  How long to wait, in milliseconds, for the peer's close frame after sending one, and for the
  peer to close its side after a protocol error, before closing the stream anyway.
  -/
  closeTimeout : Nat := 5000
  /-- How many bytes to read from the stream at a time. -/
  readSize : UInt64 := 65536
deriving Inhabited

/-- A WebSocket session. -/
structure Session where
  private mk ::
  /-- The connection. -/
  private stream : UpgradedStream
  /-- The frames read so far, and where the closing handshake is. -/
  private machine : IO.Ref Machine
  /-- Held while a frame is written, so that frames written by different tasks do not interleave. -/
  private writeLock : Semaphore
  /-- When the server sent its close frame, the time by which the peer's must arrive. -/
  private deadline : IO.Ref (Option Nat)
  /-- How the session behaves. -/
  private config : SessionConfig
  /-- The head of the request that opened the session. -/
  request : Request.Head
  /-- The subprotocol agreed on in the handshake, if any. -/
  protocol : Option String

namespace Session

/-- A session over `stream`, opened by `request`, with `protocol` agreed on. -/
def new (stream : UpgradedStream) (request : Request.Head) (protocol : Option String := none)
    (config : SessionConfig := {}) : BaseIO Session :=
  return {
    stream, request, protocol, config
    machine := ← IO.mkRef (Machine.new config.machine)
    writeLock := ← Semaphore.new 1
    deadline := ← IO.mkRef none
  }

/--
Writes a frame, unmasked as a server's are, after any frame another task is writing. With `ifOpen`,
throws instead once the session is no longer open: checked under the lock, so that no data frame
follows a close frame.
-/
private def write (s : Session) (frame : Frame) (ifOpen : Bool := false) : Async Unit := do
  await (← s.writeLock.acquire)
  try
    if ifOpen && (← s.machine.get).phase != .open then
      throw (.userError "the WebSocket session is closed")
    s.stream.sendAll #[encode frame]
  finally s.writeLock.release

/-- Writes a frame, returning whether it was written. -/
private def tryWrite (s : Session) (frame : Frame) : Async Bool := do
  try s.write frame; return true
  catch _ => return false

/--
Reads and drops what the client sends until it closes its side, or `closeTimeout` passes, so that
closing the stream does not reset the connection before the client reads what was written.
-/
private partial def drain (s : Session) (deadline : Nat) : Async Unit := do
  let now ← IO.monoMsNow
  if now ≥ deadline then return
  let more ← try
      Selectable.one #[
        .case (s.stream.recvSelector s.config.readSize) (fun bytes => pure bytes.isSome),
        .case (← Selector.sleep (.ofNat (deadline - now))) (fun _ => pure false)]
    catch _ => pure false
  if more then s.drain deadline

/--
Closes the stream once the session has ended. With `linger`, the server shuts down its side first
and waits for the client to close, as after a protocol error, where the client may still be
sending.
-/
private def finish (s : Session) (linger : Bool) : Async Unit := do
  if linger then
    if ← (try s.stream.shutdown catch _ => pure false) then
      s.drain ((← IO.monoMsNow) + s.config.closeTimeout)
  s.stream.close

/-- Starts the closing handshake with `code`, if the session is open. -/
private def startClose (s : Session) (code : UInt16) (reason : String) : Async Unit := do
  let (m, frame) := (← s.machine.get).close code reason
  s.machine.set m
  if let some frame := frame then
    s.deadline.set (some ((← IO.monoMsNow) + s.config.closeTimeout))
    unless ← s.tryWrite frame do
      s.machine.modify Machine.abort
      s.finish false

/-- Ends the session at once, because the stream ended or failed or the close timed out. -/
private def abort (s : Session) : Async Unit := do
  s.machine.modify Machine.abort
  s.finish false

/-- What reading the stream gave. -/
private inductive Read where
  /-- Bytes from the client. -/
  | bytes (data : ByteArray)
  /-- The client closed its side, or the stream failed. -/
  | ended
  /-- The connection was cancelled: the server is shutting down. -/
  | cancelled
  /-- The peer's close frame did not arrive in time. -/
  | timedOut

/--
Reads the stream. While the session is open it also watches the connection's cancellation; once the
server has sent its close frame, it waits for the peer's only until the deadline.
-/
private def read (s : Session) : ContextAsync Read := do
  let recv := Selectable.case (s.stream.recvSelector s.config.readSize) fun
    | some bytes => pure (Read.bytes bytes)
    | none => pure .ended
  try
    match ← s.deadline.get with
    | none => Selectable.one #[recv, .case (← ContextAsync.doneSelector) (fun _ => pure .cancelled)]
    | some deadline =>
      let now ← IO.monoMsNow
      if now ≥ deadline then return .timedOut
      Selectable.one #[recv,
        .case (← Selector.sleep (.ofNat (deadline - now))) (fun _ => pure .timedOut)]
  catch _ => return .ended

/--
Receives the next message, or `none` once the session has ended. It answers pings and the closing
handshake as it reads. When the connection is cancelled, because the server is shutting down, it
closes the session with `1001`. Once the session has ended, the stream is closed.
-/
partial def receive (s : Session) : ContextAsync (Option Message) := do
  let m ← s.machine.get
  if m.phase == .closed then return none
  let (m, step) := m.step
  s.machine.set m
  match step with
  | .message msg => return some msg
  | .send frame =>
    if ← s.tryWrite frame then s.receive else do s.abort; return none
  | .skip => s.receive
  | .closed _ _ reply =>
    if let some frame := reply then discard (s.tryWrite frame)
    s.finish false
    return none
  | .failed _ _ reply =>
    -- After a protocol error the client may still be sending, unlike after its close frame.
    let written ← match reply with
      | some frame => s.tryWrite frame
      | none => pure true
    s.finish written
    return none
  | .more =>
    match ← s.read with
    | .bytes data => s.machine.modify (·.feed data); s.receive
    | .cancelled => s.startClose CloseCode.goingAway ""; s.receive
    | .ended | .timedOut => s.abort; return none

/-- Sends a message. Throws if the session is no longer open, or the write fails. -/
def send (s : Session) (msg : Message) : Async Unit :=
  match msg with
  | .text text => s.write { opcode := .text, payload := text.toUTF8 } (ifOpen := true)
  | .binary data => s.write { opcode := .binary, payload := data } (ifOpen := true)

/-- Whether the session is open: neither end has sent a close frame. -/
def isOpen (s : Session) : BaseIO Bool :=
  return (← s.machine.get).phase == .open

/-- Sends a text message. -/
def sendText (s : Session) (text : String) : Async Unit :=
  s.send (.text text)

/-- Sends a binary message. -/
def sendBinary (s : Session) (data : ByteArray) : Async Unit :=
  s.send (.binary data)

/--
Closes the session with `code` and `reason`: sends a close frame, then reads, dropping messages,
until the peer's close frame arrives or `closeTimeout` passes, and closes the stream. Does only the
waiting if the session is already closing, and nothing once it has ended. The code must be one a
peer may receive (`isReceivableCloseCode`), and the reason at most 123 bytes of UTF-8.
-/
def close (s : Session) (code : UInt16 := CloseCode.normal) (reason : String := "") :
    ContextAsync Unit := do
  unless isReceivableCloseCode code do
    throw (.userError s!"the close code {code} is not one a peer may receive")
  unless reason.utf8ByteSize ≤ 123 do
    throw (.userError "a close reason must be at most 123 bytes")
  s.startClose code reason
  while (← s.receive).isSome do
    pure ()

end Session

end Updraft.WebSocketServer
