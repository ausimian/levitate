module

public import Std.Async.ContextAsync
public import Std.Sync.CancellationToken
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
  /--
  How long, in milliseconds, writing a frame may take before the session is ended without a closing
  handshake, so that a client that stops reading cannot hold it. A message is one frame, so a large
  one sent to a slow client must be written within this time.
  -/
  writeTimeout : Nat := 30000
  /--
  How many bytes to read from the stream at a time. A session waiting for the client holds a buffer of
  this size.
  -/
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
  /-- Once the server starts writing its close frame, the time by which the peer's must arrive. -/
  private deadline : IO.Ref (Option Nat)
  /-- Cancelled once the session is aborted: nothing more is written, and a waiting read ends. -/
  private aborted : CancellationToken
  /-- A read of the stream whose result nothing has taken yet. The receiving task owns it. -/
  private pending : IO.Ref (Option (AsyncTask (Option ByteArray)))
  /-- Resolved to wake the receiving task, while it waits in `readOpen`. -/
  private wake : IO.Ref (Option (IO.Promise Unit))
  /--
  The context `receive` was first called in, and a fork of it. Cancelling the context cancels the
  fork, which calls `wakeReader`.
  -/
  private watched : IO.Ref (Option (CancellationContext × CancellationContext))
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
    pending := ← IO.mkRef none
    wake := ← IO.mkRef none
    watched := ← IO.mkRef none
    aborted := ← CancellationToken.new
  }

/-- Wakes the receiving task if it waits in `readOpen`. -/
private def wakeReader (s : Session) : BaseIO Unit := do
  if let some promise ← s.wake.swap none then promise.resolve ()

/-- Stops watching the context, once the session has ended: its fork is cancelled, which frees it. -/
private def unwatch (s : Session) : BaseIO Unit := do
  if let some (_, fork) ← s.watched.get then fork.cancel .cancel

/--
Ends the session at once, because the stream ended or failed, or a write or the close timed out. Any
task may call it: a read the receiving task is waiting for ends.
-/
private def abort (s : Session) : Async Unit := do
  s.machine.modify Machine.abort
  s.aborted.cancel
  s.wakeReader
  s.unwatch
  s.stream.close

/-- A selector that fires once `task` finishes. -/
private def taskSelector (task : AsyncTask α) : Selector Unit where
  tryFn := do
    if ← IO.hasFinished task then return some () else return none
  registerFn waiter :=
    BaseIO.chainTask (sync := true) task fun _ =>
      waiter.race (pure ()) (fun promise => promise.resolve (.ok ()))
  unregisterFn := pure ()

/--
Sends `bytes`, or aborts the session and throws if that takes longer than `timeout` milliseconds.
The abandoned send is not waited for: closing the stream cancels it.
-/
private def sendWithin (s : Session) (bytes : ByteArray) (timeout : Nat) : Async Unit := do
  let sending : AsyncTask Unit ← EAsync.toBaseIO (s.stream.sendAll #[bytes])
  -- Most sends finish at once, and need no timer.
  unless ← IO.hasFinished sending do
    let sent ← Selectable.one #[
      .case (taskSelector sending) (fun _ => pure true),
      .case (← Selector.sleep (.ofNat timeout)) (fun _ => pure false)]
    unless sent do
      s.abort
      throw (.userError s!"a WebSocket frame was not written within {timeout} ms")
  Async.ofAsyncTask sending

/--
Writes a frame, unmasked as a server's are, after any frame another task is writing. With `ifOpen`,
throws instead once the session is no longer open: checked under the lock, so that no data frame
follows a close frame.

A write that takes longer than `writeTimeout` aborts the session. It does so under the lock, so the
writes waiting behind it fail at once. With `closing`, the frame starts the closing handshake:
`closeTimeout` counts from here, and bounds this write too. Time spent waiting for the lock does not
count against it, and is itself bounded by the other task's write.
-/
private def write (s : Session) (frame : Frame) (ifOpen closing : Bool := false) : Async Unit := do
  await (← s.writeLock.acquire)
  try
    if (← s.aborted.isCancelled) || (ifOpen && (← s.machine.get).phase != .open) then
      throw (.userError "the WebSocket session is closed")
    if closing then
      s.deadline.set (some ((← IO.monoMsNow) + s.config.closeTimeout))
    s.sendWithin (encode frame) <|
      if closing then min s.config.writeTimeout s.config.closeTimeout else s.config.writeTimeout
  finally s.writeLock.release

/-- Writes a frame, returning whether it was written. -/
private def tryWrite (s : Session) (frame : Frame) (closing : Bool := false) : Async Bool := do
  try s.write frame (closing := closing); return true
  catch _ => return false

/--
The read under way, starting one if there is none. If something else ends the wait for it, it stays
under way, and the next wait takes its bytes: cancelling it could lose them.
-/
private def startRecv (s : Session) : Async (AsyncTask (Option ByteArray)) := do
  if let some task ← s.pending.get then return task
  let task : AsyncTask (Option ByteArray) ← EAsync.toBaseIO (s.stream.recv s.config.readSize)
  s.pending.set (some task)
  return task

/-- Takes the result of the read under way. -/
private def takeRecv (s : Session) : Async (Option ByteArray) := do
  let task ← s.startRecv
  s.pending.set none
  Async.ofAsyncTask task

/--
Reads and drops what the client sends until it closes its side, or `closeTimeout` passes, so that
closing the stream does not reset the connection before the client reads what was written.
-/
private partial def drain (s : Session) (deadline : Nat) : Async Unit := do
  let now ← IO.monoMsNow
  if now ≥ deadline then return
  let more ← try
      Selectable.one #[
        .case (taskSelector (← s.startRecv)) (fun _ => return (← s.takeRecv).isSome),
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
  s.unwatch
  s.stream.close

/-- Starts the closing handshake with `code`, if the session is open. -/
private def startClose (s : Session) (code : UInt16) (reason : String) : Async Unit := do
  -- In one step, so as not to undo a sending task's `abort`.
  if let some frame ← s.machine.modifyGet (fun m => (m.close code reason).swap) then
    unless ← s.tryWrite frame (closing := true) do
      s.abort

/-- Implements `isSame`. -/
private unsafe def isSameUnsafe (a b : CancellationContext) : BaseIO Bool := return ptrEq a b

/--
Whether two contexts are the same object: never `true` of different contexts, but it may be `false`
of equal ones. Their `id`s do not tell, being unique only among forks of one root.
-/
@[implemented_by isSameUnsafe]
private opaque isSame (a b : CancellationContext) : BaseIO Bool

/--
Watches `ctx` until the session ends, if no context is watched yet. Returns its fork, or `none` if
the context watched is another.
-/
private def watch (s : Session) (ctx : CancellationContext) : Async (Option CancellationContext) := do
  match ← s.watched.get with
  | some (watched, fork) => return if ← isSame watched ctx then some fork else none
  | none =>
    let fork ← ctx.fork
    s.watched.set (some (ctx, fork))
    BaseIO.chainTask (sync := true) (← fork.done) fun _ => s.wakeReader
    return some fork

/-- What reading the stream gave. -/
private inductive Read where
  /-- Bytes from the client. -/
  | bytes (data : ByteArray)
  /-- The client closed its side, the stream failed, or a sending task aborted the session. -/
  | ended
  /-- The connection was cancelled: the server is shutting down. -/
  | cancelled
  /-- The peer's close frame did not arrive in time. -/
  | timedOut

/-- The result of the read under way. -/
private def takeRead (s : Session) : Async Read := do
  match ← s.takeRecv with
  | some bytes => return .bytes bytes
  | none => return .ended

/-- Reads the stream, until the session is aborted or `other` fires, which gives `result`. -/
private def readOr (s : Session) (other : Selector Unit) (result : Read) : Async Read := do
  Selectable.one #[
    .case (taskSelector (← s.startRecv)) (fun _ => s.takeRead),
    .case s.aborted.selector (fun _ => pure .ended),
    .case other (fun _ => pure result)]

/--
Reads the stream while the session is open, until it is aborted or the context `fork` is a fork of
is cancelled. It does the work of a `Selectable.one` over the three, which costs several tasks and
promises for each: here the read and `wakeReader` resolve one promise.
-/
private def readOpen (s : Session) (fork : CancellationContext) : Async Read := do
  let recv ← s.startRecv
  let woken ← IO.Promise.new
  s.wake.set (some woken)
  -- Checked once `wake` is set, so that a cancellation either finds it there or is seen here. The
  -- fork is checked, not its parent, which is marked cancelled only after its forks.
  if (← s.aborted.isCancelled) || (← fork.isCancelled) then
    s.wakeReader
  else
    BaseIO.chainTask (sync := true) recv fun _ => woken.resolve ()
  Async.ofAsyncTask <| woken.result?.map (sync := true) fun _ => .ok ()
  -- Cancellation comes first, so that a client that keeps sending cannot hold up a shutdown.
  if ← s.aborted.isCancelled then return .ended
  if ← fork.isCancelled then return .cancelled
  s.takeRead

/--
Reads the stream. While the session is open it also watches the connection's cancellation; once the
server has sent its close frame, it waits for the peer's only until the deadline.
-/
private def read (s : Session) : ContextAsync Read := do
  try
    match ← s.deadline.get with
    | none =>
      if let some fork ← s.watch (← ContextAsync.getContext) then
        s.readOpen fork
      else
        s.readOr (← ContextAsync.doneSelector) .cancelled
    | some deadline =>
      let now ← IO.monoMsNow
      if now ≥ deadline then return .timedOut
      s.readOr (← Selector.sleep (.ofNat (deadline - now))) .timedOut
  catch _ => return .ended

/--
Receives the next message, or `none` once the session has ended. It answers pings and the closing
handshake as it reads. When the connection is cancelled, because the server is shutting down, it
closes the session with `1001`. Once the session has ended, the stream is closed.
-/
partial def receive (s : Session) : ContextAsync (Option Message) := do
  let m ← s.machine.get
  if m.phase == .closed then return none
  -- Stepping may decode a large frame, so it does not hold the reference, which other tasks read.
  let (m, step) := m.step
  -- Only a sending task's `abort` can have changed the machine meanwhile: do not undo it.
  s.machine.modify fun now => if now.phase == .closed then now else m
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

/--
Sends a message. Throws if the session is no longer open, or the write fails. A write that takes
longer than `writeTimeout` fails and ends the session.
-/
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
