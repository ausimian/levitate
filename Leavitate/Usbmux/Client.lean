module

public import Leavitate.Usbmux.Stream

/-!
# The usbmuxd client

A `Usbmux.Client` is one connection to usbmuxd. It can list devices and read pair records any
number of times, until `connect` turns its socket into a `Connection` to a port on a device.
-/

public section

namespace Leavitate.Usbmux

open Std.Async Leavitate.Wire Leavitate.Wire.Usbmux

/-- Where usbmuxd listens and how to talk to it. -/
structure Config where
  /-- usbmuxd's socket. -/
  socketPath : System.FilePath := "/var/run/usbmuxd"
  /-- How the client names itself. -/
  client : ClientInfo := {}
  /-- The deadline for each request, in milliseconds. -/
  timeoutMs : UInt32 := 5000
  deriving Inhabited

/-- A byte stream to a port on a device, tunnelled through usbmuxd. -/
structure Connection where
  /-- The socket to usbmuxd, which now carries the device's bytes. -/
  socket : Domino.Socket.Client
  /-- The stream over `socket`, holding any bytes the device sent with usbmuxd's reply. -/
  stream : Stream

/-- Close the connection. -/
def Connection.close (c : Connection) : IO Unit :=
  c.socket.close

/-- A connection to usbmuxd. -/
structure Client where
  /-- How this client talks to usbmuxd. -/
  config : Config
  /-- The socket to usbmuxd. -/
  socket : Domino.Socket.Client
  /-- The stream over `socket`. -/
  stream : Stream
  /-- The tag of the next request. -/
  nextTag : IO.Ref UInt32
  /-- Why the client can no longer be used: its socket was handed on by `connect` or `listen`,
  or a request failed in a way that leaves the stream out of step. -/
  retired : IO.Ref (Option String)

namespace Client

/-- Connect to usbmuxd. A socket that cannot be connected to is `usbmuxdUnreachable`. -/
def «open» (config : Config := {}) : LeavitateM Client := do
  let socket ← Domino.Socket.Client.mk
  withDeadline config.timeoutMs "connecting to usbmuxd" socket.close do
    tryCatchThe IO.Error (liftM (socket.connect config.socketPath)) fun e => do
      socket.close
      -- The first line only: the rest names a file, which is empty for a socket.
      throw (.usbmuxdUnreachable config.socketPath.toString ((toString e).splitOn "\n").head!)
  return { config, socket, stream := ← Stream.ofSocket socket, nextTag := ← IO.mkRef 1,
           retired := ← IO.mkRef none }

/-- The `retired` reasons under which the socket belongs to something else. -/
def handedOn : List String := ["connect", "listen"]

/-- Close the client. Does nothing once `connect` or `listen` has handed the socket on. -/
def close (c : Client) : IO Unit := do
  unless (← c.retired.get).any handedOn.contains do c.socket.close

/-- Send a request and read the reply with the same tag. A transport, protocol or timeout
failure closes the client, since its stream may be out of step. -/
def request (c : Client) (req : Request) : LeavitateM Plister.Plist := do
  if let some why ← c.retired.get then
    throw (.invalidState s!"usbmuxd client used after {why}")
  let tag ← c.nextTag.modifyGet fun t => (t, t + 1)
  let bytes ← liftExcept (req.encode c.config.client tag)
  try
    withDeadline c.config.timeoutMs s!"usbmuxd {req.name}" c.socket.close do
      c.stream.send bytes
      let (h, payload) ← c.stream.readFrame framing
      unless h.tag == tag do
        throw (.protocol (.unexpectedReply s!"usbmuxd reply tag {h.tag} for request tag {tag}"))
      liftExcept (decodeReply h payload)
  catch e =>
    match e with
    | .transport _ | .protocol _ | .timeout _ =>
      c.retired.set (some "a failed request")
      c.socket.close
    | _ => pure ()
    throw e

/-- The attached devices. -/
def listDevices (c : Client) : LeavitateM (Array DeviceEntry) := do
  liftExcept (decodeDeviceList (← c.request .listDevices))

/-- The bytes of the pair record usbmuxd stores for a device. -/
def readPairRecord (c : Client) (udid : UDID) : LeavitateM ByteArray := do
  try
    liftExcept (decodePairRecordData (← c.request (.readPairRecord udid)))
  catch
    | .usbmux .badDevice => throw (.notPaired udid)
    | e => throw e

/-- The identifier of this usbmuxd installation. -/
def readBUID (c : Client) : LeavitateM String := do
  liftExcept (decodeBUID (← c.request .readBUID))

/-- Connect to a port on a device. The client's socket becomes the connection's, so the client
cannot be used afterwards. -/
def connect (c : Client) (device : AttachmentId) (port : Port) : LeavitateM Connection := do
  liftExcept (decodeConnect (← c.request (.connect device port)))
  c.retired.set (some "connect")
  return { socket := c.socket, stream := c.stream }

end Client

/-- Run `f` with a new client, closing it afterwards. -/
def withClient (config : Config) (f : Client → LeavitateM α) : LeavitateM α := do
  let c ← Client.open config
  try f c finally c.close

/-- The attached devices. -/
def listDevices (config : Config := {}) : LeavitateM (Array DeviceEntry) :=
  withClient config (·.listDevices)

/-- The bytes of the pair record usbmuxd stores for a device. -/
def readPairRecord (udid : UDID) (config : Config := {}) : LeavitateM ByteArray :=
  withClient config (·.readPairRecord udid)

/-- Connect to a port on a USB-attached device: the one with `udid` if given, otherwise the only
one. -/
def connect (udid : Option UDID) (port : Port) (config : Config := {}) :
    LeavitateM (DeviceEntry × Connection) := do
  let device ← liftExcept (selectDevice (← listDevices config) udid)
  let c ← Client.open config
  try
    return (device, ← c.connect device.attachmentId port)
  catch e =>
    c.close
    throw e

end Leavitate.Usbmux
