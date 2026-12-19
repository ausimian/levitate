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
  /-- Set once `connect` has handed the socket to a `Connection`. -/
  consumed : IO.Ref Bool

namespace Client

/-- Connect to usbmuxd. -/
def «open» (config : Config := {}) : LeavitateM Client := do
  let socket ← Domino.Socket.Client.mk
  withDeadline config.timeoutMs "connecting to usbmuxd" socket.close do
    transport (socket.connect config.socketPath)
  return { config, socket, stream := ← Stream.ofSocket socket, nextTag := ← IO.mkRef 1,
           consumed := ← IO.mkRef false }

/-- Close the client. Does nothing once `connect` has handed the socket on. -/
def close (c : Client) : IO Unit := do
  unless ← c.consumed.get do c.socket.close

/-- Send a request and read the reply with the same tag. -/
def request (c : Client) (req : Request) : LeavitateM Plister.Plist := do
  if ← c.consumed.get then
    throw (.invalidState "usbmuxd client used after connect")
  let tag ← c.nextTag.modifyGet fun t => (t, t + 1)
  let bytes ← liftExcept (req.encode c.config.client tag)
  withDeadline c.config.timeoutMs s!"usbmuxd {req.name}" c.socket.close do
    c.stream.send bytes
    let (h, payload) ← c.stream.readFrame framing
    unless h.tag == tag do
      throw (.protocol (.unexpectedReply s!"usbmuxd reply tag {h.tag} for request tag {tag}"))
    liftExcept (decodeReply h payload)

/-- The attached devices. -/
def listDevices (c : Client) : LeavitateM (Array DeviceEntry) := do
  liftExcept (decodeDeviceList (← c.request .listDevices))

/-- The bytes of the pair record usbmuxd stores for a device. -/
def readPairRecord (c : Client) (udid : UDID) : LeavitateM ByteArray := do
  liftExcept (decodePairRecordData (← c.request (.readPairRecord udid)))

/-- The identifier of this usbmuxd installation. -/
def readBUID (c : Client) : LeavitateM String := do
  liftExcept (decodeBUID (← c.request .readBUID))

/-- Connect to a port on a device. The client's socket becomes the connection's, so the client
cannot be used afterwards. -/
def connect (c : Client) (device : AttachmentId) (port : Port) : LeavitateM Connection := do
  liftExcept (decodeConnect (← c.request (.connect device port)))
  c.consumed.set true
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
