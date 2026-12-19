module

public import Levitate.Lockdown.PairRecord

/-!
# The lockdown client

A `Lockdown.Client` talks to lockdown over a connection. Its type records whether a session has
started: `startSession` takes a client without one and returns a client with one, encrypted if
the device asks for TLS, and only a client with a session can stop it. A session is terminal
(ADR 0002): stopping it closes the connection.
-/

public section

namespace Levitate.Lockdown

open Std.Async Levitate.Wire Levitate.Wire.Lockdown

/-- How to reach lockdown and talk to it. -/
structure Config where
  /-- How to reach usbmuxd. -/
  usbmux : Usbmux.Config := {}
  /-- The label sent with every request. -/
  label : String := defaultLabel
  /-- The deadline for each request, in milliseconds. -/
  timeoutMs : UInt32 := 10000
  /-- The deadline for the TLS handshake, in milliseconds. -/
  handshakeTimeoutMs : UInt32 := 10000
  /-- Accept a session the device does not encrypt. Sessions are refused without TLS unless
  this is set; it exists for tests against a fake lockdown. -/
  allowPlaintextSession : Bool := false
  deriving Inhabited

/-- Whether a lockdown connection has a session. -/
inductive SessionState where
  /-- No session: only some properties can be read. -/
  | plain
  /-- A session authenticated by a pair record. -/
  | session
  deriving DecidableEq, Repr

/-- What a client knows about a session it has. -/
structure Session where
  /-- The session's identifier. -/
  id : String
  /-- The pair record that authenticated it, which services started in it use for TLS. -/
  record : PairRecord

/-- What a client knows about its session: nothing without one. -/
def SessionData : SessionState → Type
  | .plain => Unit
  | .session => Session

/-- A connection to lockdown, with or without a session. -/
structure Client (s : SessionState) where
  /-- How this client talks to lockdown. -/
  config : Config
  /-- The device. -/
  udid : UDID
  /-- The connection's stream: plaintext, or TLS once a session asked for it. -/
  stream : Stream
  /-- Why this client can no longer be used, if it cannot. -/
  retired : IO.Ref (Option String)
  /-- The session, if there is one. -/
  sessionData : SessionData s

namespace Client

/-- A client over a stream to lockdown, whatever socket carries it. -/
def ofStream (config : Config) (udid : UDID) (stream : Stream) : IO (Client .plain) := do
  return { config, udid, stream, retired := ← IO.mkRef none, sessionData := () }

/-- A client over a connection to lockdown. -/
def ofConnection (config : Config) (udid : UDID) (conn : Usbmux.Connection) :
    IO (Client .plain) :=
  ofStream config udid conn.stream

/-- Close the connection. -/
def closeTransport (c : Client s) : IO Unit :=
  c.stream.close

/-- Connect to lockdown on a USB-attached device: the one with `udid` if given, otherwise the
only one. -/
def connect (udid : Option UDID := none) (config : Config := {}) : LevitateM (Client .plain) := do
  let (device, conn) ← Usbmux.connect udid Port.lockdown config.usbmux
  ofConnection config device.udid conn

/-- Close the connection. -/
def close (c : Client s) : IO Unit := do
  c.retired.set (some "close")
  c.closeTransport

/-- Retire the client and close its connection. -/
private def fail (c : Client s) (why : String) : IO Unit := do
  c.retired.set (some why)
  c.closeTransport

/-- Send a request and read its reply. A transport, protocol or timeout failure closes the
connection, since its stream may be out of step. -/
def request (c : Client s) (req : Request) : LevitateM Plister.Plist := do
  if let some why ← c.retired.get then
    throw (.invalidState s!"lockdown client used after {why}")
  let bytes ← liftExcept (req.encode c.config.label)
  try
    withDeadline c.config.timeoutMs s!"lockdown {req.name}" c.closeTransport do
      c.stream.send bytes
      let ((), payload) ← c.stream.readFrame framing
      liftExcept (decodeReply req payload)
  catch e =>
    match e with
    | .transport _ | .protocol _ | .timeout _ => c.fail "a failed request"
    | _ => pure ()
    throw e

/-- The type of service answering, `com.apple.mobile.lockdown` for lockdown itself. -/
def queryType (c : Client s) : LevitateM String := do
  liftExcept (decodeQueryType (← c.request .queryType))

/-- Read a property: `key` within `domain`, the whole of `domain`, or the global domain. `none`
if the device sent no value. -/
def getValue (c : Client s) (domain : Option String := none) (key : Option String := none) :
    LevitateM (Option Plister.Plist) := do
  liftExcept (decodeGetValue (← c.request (.getValue domain key)))

/-- The well-known properties of the global domain. -/
def summary (c : Client s) : LevitateM DeviceSummary := do
  return match ← c.getValue with
    | some v => DeviceSummary.ofPlist v
    | none => DeviceSummary.ofPlist (.dict #[])

/-- Start a session authenticated by `record`. This client is retired; use the one returned. The
connection switches to TLS, pinning the device's certificate and presenting the host's. A device
that does not ask for TLS is refused unless the config allows plaintext sessions. -/
def startSession (c : Client .plain) (record : PairRecord) : LevitateM (Client .session) := do
  let reply ← c.request (.startSession record.hostId record.systemBUID)
  let info ← liftExcept (decodeStartSession reply)
  c.retired.set (some "startSession")
  if !info.enableSSL then
    if c.config.allowPlaintextSession then
      return { c with retired := ← IO.mkRef none, sessionData := ⟨info.sessionId, record⟩ }
    c.closeTransport
    throw (.protocol (.unexpectedReply "StartSession did not enable TLS"))
  let early ← c.stream.takeBuffered
  let tls ← try
      transport (c.stream.socket.upgrade (record.tlsConfig c.config.handshakeTimeoutMs)
        (initialCiphertext := early))
    catch e =>
      c.closeTransport
      throw e
  return { c with stream := ← Stream.ofSocket tls, retired := ← IO.mkRef none,
                  sessionData := ⟨info.sessionId, record⟩ }

/-- The session's identifier. -/
def sessionId (c : Client .session) : String := c.sessionData.id

/-- Start `service` on the device and connect to it. The device is reached through usbmuxd
again, by UDID. If the device asks for it, the connection switches to TLS with the session's
pair record before it is returned. Read the service through the stream and not its socket: the
stream's buffer holds any bytes the service sent along with usbmuxd's reply. -/
def startService (c : Client .session) (service : String) : LevitateM Stream := do
  let info ← liftExcept (decodeStartService (← c.request (.startService service)))
  let (_, conn) ← Usbmux.connect (some c.udid) info.port c.config.usbmux
  unless info.enableSSL do return conn.stream
  let early ← conn.stream.takeBuffered
  let tls ← transport (conn.stream.socket.upgrade
    (c.sessionData.record.tlsConfig c.config.handshakeTimeoutMs) (initialCiphertext := early))
  Stream.ofSocket tls

/-- Stop the session and close the connection (ADR 0002). -/
def stopSession (c : Client .session) : LevitateM Unit := do
  try
    discard (c.request (.stopSession c.sessionId))
  finally
    c.close

end Client

/-- Connect to a device, start a session with its pair record, run `f`, then stop the session.
The device is the one with `udid` if given, otherwise the only one attached by USB. The
connection is closed however this ends; stopping the session is best effort, so a failure to
stop does not discard `f`'s result. -/
def withSession (f : Client .session → LevitateM α) (udid : Option UDID := none)
    (source : PairRecordSource := .usbmuxd) (config : Config := {}) : LevitateM α := do
  let plain ← Client.connect udid config
  -- The session runs over the plain client's socket, so close it only if starting fails.
  let started ← IO.mkRef false
  let session ← try
      let s ← plain.startSession (← source.load plain.udid config.usbmux)
      started.set true
      pure s
    finally
      unless ← started.get do plain.close
  try
    let result ← f session
    tryCatch session.stopSession fun _ => pure ()
    return result
  finally
    session.close

end Levitate.Lockdown
