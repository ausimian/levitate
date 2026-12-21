module

public import Updraft.WebSocket.Frame

/-!
# The server's session machine

What a server does with the frames a client sends, as a pure state machine: it reassembles
fragmented messages, checks that text is UTF-8, answers pings, and runs the closing handshake
(RFC 6455 §5.4, §5.5, §7). Whoever drives it reads the connection, feeds the machine the bytes, and
carries out each `Step`: it sends the frames the machine asks for and closes the connection when
the machine says the session has ended.

A protocol error ends the session with a close frame whose code says why (RFC 6455 §7.4.1): `1002`
for a framing or protocol error, `1007` for text that is not UTF-8, and `1009` for a message over
the size limit. After it, the machine reads nothing more: the connection is closed.
-/

public section

namespace Updraft.WebSocket

/-- A complete message: its fragments reassembled. -/
inductive Message where
  /-- A text message: UTF-8. -/
  | text (text : String)
  /-- A binary message. -/
  | binary (data : ByteArray)
deriving Inhabited

instance : BEq Message where
  beq
    | .text a, .text b => a == b
    | .binary a, .binary b => a.data == b.data
    | _, _ => false

instance : Repr Message where
  reprPrec
    | .text t, _ => s!".text {repr t}"
    | .binary b, _ => s!".binary {b.data}"

/--
Whether a close frame received from the peer may carry `code` (RFC 6455 §7.4). The codes the RFC
and the IANA registry define for endpoints to send are accepted: `1000`–`1003` and `1007`–`1014`.
So are `3000`–`4999`, for libraries, frameworks and applications. The rest are refused with `1002`:
those below 1000 or from 5000, `1004`–`1006` and `1015`, which are reserved or only reported
locally, and the unassigned `1016`–`2999`, which only an extension could define.
-/
def isReceivableCloseCode (code : UInt16) : Bool :=
  (1000 ≤ code ∧ code ≤ 1003) ∨ (1007 ≤ code ∧ code ≤ 1014) ∨ (3000 ≤ code ∧ code < 5000)

/-! Status codes this module closes with (RFC 6455 §7.4.1). -/
namespace CloseCode

/-- The session ended normally. -/
def normal : UInt16 := 1000

/-- The server is going away, for example shutting down. -/
def goingAway : UInt16 := 1001

/-- The peer broke the protocol. -/
def protocolError : UInt16 := 1002

/-- A text message, or a close frame's reason, is not UTF-8. -/
def invalidData : UInt16 := 1007

/-- A message is larger than the limit. -/
def tooBig : UInt16 := 1009

/-- The server met an unexpected condition. -/
def internalError : UInt16 := 1011

end CloseCode

/-- The close frame for a status code and a reason. -/
def closeFrame (code : UInt16) (reason : String := "") : Frame :=
  { opcode := .close, payload := closePayload code reason }

/-- Where the closing handshake is. -/
inductive Machine.Phase where
  /-- Neither end has sent a close frame. -/
  | open
  /-- The server sent a close frame and waits for the peer's. -/
  | closing
  /-- The session has ended: the connection is to be closed, and nothing more is read. -/
  | closed
deriving Repr, BEq, DecidableEq, Inhabited

/-- How the machine reads frames. -/
structure Machine.Config where
  /-- The largest message accepted, in bytes, after reassembly. A larger one closes with `1009`. -/
  maxMessage : Nat := 16 * 1024 * 1024
deriving Inhabited

/-- What the driver does next. -/
inductive Machine.Step where
  /-- Read more bytes and feed them to the machine. -/
  | more
  /-- A message arrived. -/
  | message (message : Message)
  /-- Send this frame, a pong, then step again. -/
  | send (frame : Frame)
  /-- A frame was read that asks for nothing: step again. -/
  | skip
  /--
  The peer's close frame arrived, and the session has ended: send `reply` if there is one, then
  close the connection. `code` and `reason` are the close frame's.
  -/
  | closed (code : Option UInt16) (reason : String) (reply : Option Frame)
  /--
  The peer broke the protocol, and the session has ended: send `reply` if there is one, then close
  the connection. `code` and `reason` say why.
  -/
  | failed (code : UInt16) (reason : String) (reply : Option Frame)
deriving Inhabited

/-- A server's session: the bytes not yet read as frames, and the message being reassembled. -/
structure Machine where
  /-- How frames are read. -/
  config : Machine.Config := {}
  /-- Bytes received and not yet decoded. -/
  buffer : ByteArray := .empty
  /-- The fragments so far of a message that has not ended: whether it is text, and its bytes. -/
  fragments : Option (Bool × ByteArray) := none
  /-- Where the closing handshake is. -/
  phase : Machine.Phase := .open
deriving Inhabited

namespace Machine

/-- A machine with nothing read yet. -/
def new (config : Config := {}) : Machine := { config }

/-- How a server decodes the client's frames: they are masked, and no extension is negotiated. -/
def decodeConfig (m : Machine) : DecodeConfig :=
  { role := .server, maxPayload := m.config.maxMessage, allowedRsv := 0 }

/-- Adds bytes received from the client. Once the session has ended, they are dropped. -/
def feed (m : Machine) (bytes : ByteArray) : Machine :=
  if m.phase == .closed then m else { m with buffer := m.buffer ++ bytes }

/--
Ends the session because the client broke the protocol: the server sends a close frame with `code`
and closes the connection (RFC 6455 §7.1.7). If the server has already sent its close frame, it
sends no other.
-/
def fail (m : Machine) (code : UInt16) (reason : String) : Machine × Step :=
  let reply := if m.phase == .open then some (closeFrame code reason) else none
  ({ m with phase := .closed, buffer := .empty, fragments := none }, .failed code reason reply)

/--
Starts the closing handshake from the server's side: returns the close frame to send. Until the
peer's close frame arrives, messages are dropped and pings are not answered. Does nothing, and
returns `none`, unless the session is open.
-/
def close (m : Machine) (code : UInt16) (reason : String := "") : Machine × Option Frame :=
  if m.phase == .open then
    ({ m with phase := .closing, fragments := none }, some (closeFrame code reason))
  else
    (m, none)

/-- Ends the session at once, without a closing handshake: the connection ended or timed out. -/
def abort (m : Machine) : Machine :=
  { m with phase := .closed, buffer := .empty, fragments := none }

/-- The status code that answers a framing error. -/
def errorCode : Error → UInt16
  | .tooLarge _ => CloseCode.tooBig
  | _ => CloseCode.protocolError

/-- A complete message's payload as a message, or the close code if text is not UTF-8. -/
def toMessage (text : Bool) (payload : ByteArray) : Except UInt16 Message :=
  if text then
    match String.fromUTF8? payload with
    | some s => .ok (.text s)
    | none => .error CloseCode.invalidData
  else
    .ok (.binary payload)

/--
Reads a close frame's payload: `none` for an empty one, or its code and reason. A payload of one
byte or with a code the peer may not send gets `1002`; a reason that is not UTF-8, `1007`.
-/
def readClose (payload : ByteArray) : Except (UInt16 × String) (Option (UInt16 × String)) :=
  if payload.isEmpty then .ok none
  else if payload.size < 2 then .error (CloseCode.protocolError, "a close payload of one byte")
  else
    let code := (payload.get! 0).toUInt16 <<< 8 ||| (payload.get! 1).toUInt16
    if !isReceivableCloseCode code then
      .error (CloseCode.protocolError, s!"the close code {code}, which no peer may send")
    else
      match String.fromUTF8? (payload.extract 2 payload.size) with
      | some reason => .ok (some (code, reason))
      | none => .error (CloseCode.invalidData, "a close reason that is not UTF-8")

/-- Handles a close frame from the peer. -/
def onClose (m : Machine) (payload : ByteArray) : Machine × Step :=
  match readClose payload with
  | .error (code, reason) => m.fail code reason
  | .ok peer =>
    let started := m.phase == .closing
    let m := { m with phase := .closed, buffer := .empty, fragments := none }
    let (code, reason) := match peer with
      | some (code, reason) => (some code, reason)
      | none => (none, "")
    -- The server answers a close it did not start, echoing the code (RFC 6455 §5.5.1).
    let reply := if started then none else
      some (match peer with
        | some (code, _) => closeFrame code
        | none => { opcode := .close })
    (m, .closed code reason reply)

/-- Handles a data frame, a fragment or a whole message, while the session is open. -/
def onData (m : Machine) (frame : Frame) : Machine × Step :=
  match frame.opcode, m.fragments with
  | .continuation, none => m.fail CloseCode.protocolError "a continuation frame with no message"
  | .continuation, some (text, data) =>
    let data := data ++ frame.payload
    if data.size > m.config.maxMessage then
      m.fail CloseCode.tooBig "the message is too large"
    else if frame.fin then
      match toMessage text data with
      | .ok msg => ({ m with fragments := none }, .message msg)
      | .error code => m.fail code "a text message that is not UTF-8"
    else ({ m with fragments := some (text, data) }, .skip)
  | _, some _ => m.fail CloseCode.protocolError "a new message before the last one ended"
  | opcode, none =>
    let text := opcode == .text
    if frame.fin then
      match toMessage text frame.payload with
      | .ok msg => (m, .message msg)
      | .error code => m.fail code "a text message that is not UTF-8"
    else ({ m with fragments := some (text, frame.payload) }, .skip)

/-- Handles a frame the client sent. -/
def onFrame (m : Machine) (frame : Frame) : Machine × Step :=
  match frame.opcode with
  | .close => m.onClose frame.payload
  | .ping => if m.phase == .open then (m, .send { opcode := .pong, payload := frame.payload })
    else (m, .skip)
  | .pong => (m, .skip)
  | _ => if m.phase == .open then m.onData frame else (m, .skip)

/--
Reads the next frame from the bytes fed so far, and says what to do about it. Returns `.more` when
they hold no whole frame, and once the session has ended.
-/
def step (m : Machine) : Machine × Step :=
  if m.phase == .closed then (m, .more) else
  match decode m.decodeConfig m.buffer with
  | .error e => m.fail (errorCode e) (toString e)
  | .ok none => (m, .more)
  | .ok (some (frame, n)) => { m with buffer := m.buffer.extract n m.buffer.size }.onFrame frame

end Machine

end Updraft.WebSocket
