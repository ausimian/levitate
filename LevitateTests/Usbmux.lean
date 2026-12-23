module

public import Levitate.Usbmux
public import LevitateTests.Harness

/-!
# usbmuxd client tests

The client against a fake usbmuxd on a temporary socket, and device selection.
-/

public section

namespace LevitateTests.Usbmux

open Std.Async Levitate Levitate.Wire Levitate.Wire.Usbmux Plister

/-- Run a levitate operation to completion. -/
def runM (x : LevitateM α) : IO (Except Error α) :=
  Async.block x.run

/-- The error's description, if it failed. -/
def errOf : Except Error α → Option String
  | .error e => some (toString e)
  | .ok _ => none

/-- A usbmuxd reply frame carrying `p`. -/
def frame (tag : UInt32) (p : Plist) : ByteArray :=
  match (toXml p).toOption.bind fun body =>
      (framing.encode { version := 1, messageType := 8, tag } body).toOption with
  | some b => b
  | none => panic! "cannot encode fake reply"

/-- How the fake usbmuxd answers a request: the bytes to send back, or `none` to stay silent. -/
abbrev Responder := Header → Plist → Option ByteArray

/-- Serve one usbmuxd connection, answering with `respond`. -/
partial def serveClient (client : Domino.Socket.Client) (respond : Responder) : Async Unit := do
  let stream ← Stream.ofSocket (Socket.ofDomino client)
  let rec loop : LevitateM Unit := do
    let (h, payload) ← stream.readFrame framing
    let p ← liftExcept (decodeReply h payload)
    if let some bytes := respond h p then stream.send bytes
    loop
  discard loop.run

private partial def acceptLoop (server : Domino.Socket.Server)
    (serve : Domino.Socket.Client → Async Unit) : Async Unit := do
  let client ← server.accept
  background (t := AsyncTask) (serve client)
  acceptLoop server serve

/-- Run `f` with the path of a socket whose connections are served by `serve`. -/
def withServer (serve : Domino.Socket.Client → Async Unit) (f : System.FilePath → IO α) : IO α := do
  let path : System.FilePath := s!"/tmp/levitate-test-{← IO.rand 0 1000000000}.sock"
  let server ← Domino.Socket.Server.mk
  server.bind path
  server.listen 8
  Async.block (background (t := AsyncTask) (try acceptLoop server serve catch _ => pure ()))
  try f path finally server.close

/-- Run `f` against a fake usbmuxd that answers with `respond`. -/
def withFake (respond : Responder) (f : Usbmux.Config → LevitateM α) : IO (Except Error α) :=
  withServer (serveClient · respond) fun path => runM (f { socketPath := path, timeoutMs := 300 })

/-- A usbmuxd request's message type. -/
def messageType (p : Plist) : String :=
  (p.getAs? (α := String) "MessageType").toOption.getD ""

private def deviceList : Plist := .dict #[("DeviceList", .array #[
  .dict #[("DeviceID", .int 7), ("Properties", .dict #[("ConnectionType", .string "USB"),
    ("SerialNumber", .string "00000000-0000000000000001")])]])]

/-- A usbmuxd `Result` reply. -/
def result (n : Int) : Plist := .dict #[("MessageType", .string "Result"), ("Number", .int n)]

/-- A well-behaved fake: lists one device and accepts connections to any port but 1. -/
def goodResponder : Responder := fun h p =>
  match messageType p with
  | "ListDevices" => some (frame h.tag deviceList)
  | "ReadBUID" => some (frame h.tag (.dict #[("BUID", .string "B")]))
  | "Connect" =>
    if (p.getAs? (α := Nat) "PortNumber").toOption == some (Port.toWire ⟨1⟩).toNat then
      some (frame h.tag (result 3))
    else
      -- The device's first bytes arrive in the same write as usbmuxd's reply.
      some (frame h.tag (result 0) ++ "LEFT".toUTF8)
  | "ReadPairRecord" => some (frame h.tag (result 2))
  | _ => some (frame h.tag (result 1))

/-- The client against fake usbmuxd servers. -/
def client : TestM Unit := do
  let r ← withFake goodResponder fun cfg => Usbmux.listDevices cfg
  checkEq "list devices" (r.toOption.map (·.map (·.udid.value)))
    (some #["00000000-0000000000000001"])
  let r ← withFake goodResponder fun cfg => Usbmux.withClient cfg fun c => do
    let a ← c.readBUID
    let b ← c.listDevices
    return (a, b.size)
  checkEq "several requests on one client" r.toOption (some ("B", 1))
  let r ← withFake (fun h _ => some (frame (h.tag + 1) deviceList)) fun cfg =>
    Usbmux.withClient cfg fun c => do
      let attempt : LevitateM (Option String) :=
        tryCatch (do discard c.listDevices; pure none) (fun e => pure (some (toString e)))
      let first ← attempt
      let second ← attempt
      return (first, second)
  checkEq "client retired after a failed request" (r.toOption.map (·.2))
    (some (some "invalid state: usbmuxd client used after a failed request"))
  let r ← withFake (fun h _ => some (frame (h.tag + 1) deviceList)) fun cfg => Usbmux.listDevices cfg
  check "reply with the wrong tag" ((errOf r).any (·.startsWith "protocol: unexpected reply: usbmuxd reply tag"))
    (toString (errOf r))
  let r ← withFake (fun _ _ => none) fun cfg => Usbmux.listDevices cfg
  checkEq "silent usbmuxd times out" (errOf r) (some "timed out: usbmuxd ListDevices")
  let r ← withFake (fun h _ => some (frame h.tag (result 2))) fun cfg => Usbmux.listDevices cfg
  checkEq "result instead of a list" (errOf r) (some "usbmuxd: Levitate.UsbmuxResult.badDevice")
  let r ← withFake goodResponder fun cfg => do
    let (device, conn) ← Usbmux.connect none Port.lockdown cfg
    let left ← conn.stream.takeBuffered
    conn.close
    return (device.attachmentId.value, String.fromUTF8? left)
  checkEq "connect keeps the device's first bytes" r.toOption (some (7, some "LEFT"))
  let r ← withFake goodResponder fun cfg => Usbmux.connect none ⟨1⟩ cfg
  checkEq "connection refused" (errOf r) (some "usbmuxd: Levitate.UsbmuxResult.connectionRefused")
  let r ← withFake goodResponder fun cfg => Usbmux.withClient cfg fun c => do
    let conn ← c.connect ⟨7⟩ Port.lockdown
    try c.listDevices finally conn.close
  checkEq "client unusable after connect" (errOf r)
    (some "invalid state: usbmuxd client used after connect")
  let r ← withFake goodResponder fun cfg => Usbmux.readPairRecord ⟨"x"⟩ cfg
  checkEq "no pair record" (errOf r) (some "device x has not trusted this computer: no pair record")
  let r ← runM (Usbmux.listDevices { socketPath := "/nonexistent/usbmuxd" })
  check "missing usbmuxd is unreachable"
    ((errOf r).any (·.startsWith "cannot reach usbmuxd at /nonexistent/usbmuxd: no such file"))
    (toString (errOf r))

/-- Choosing a device. -/
def selection : TestM Unit := do
  let e (id : Nat) (u : String) (c : ConnectionType) : DeviceEntry :=
    { attachmentId := ⟨id⟩, udid := ⟨u⟩, connectionType := c }
  let one := #[e 1 "a" .network, e 2 "b" .usb]
  checkEq "only USB device" ((selectDevice one none).toOption.map (·.udid.value)) (some "b")
  checkEq "named network device is not chosen" (errOf (selectDevice one (some ⟨"a"⟩)))
    (some "device a is not attached by USB")
  checkEq "no USB device" (errOf (selectDevice #[e 1 "a" .network] none))
    (some "no USB device attached")
  check "several USB devices" ((errOf (selectDevice #[e 1 "a" .usb, e 2 "b" .usb] none)).any
    (·.startsWith "several USB devices"))
  checkEq "named USB device" ((selectDevice #[e 1 "a" .usb, e 2 "b" .usb] (some ⟨"b"⟩)).toOption.map
    (·.attachmentId.value)) (some 2)

/-- All usbmuxd tests. -/
def all : TestM Unit := do
  client
  selection

end LevitateTests.Usbmux
