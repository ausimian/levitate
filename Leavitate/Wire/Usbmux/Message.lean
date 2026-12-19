module

public import Plister
public import Leavitate.Wire.Ids
public import Leavitate.Wire.Plist
public import Leavitate.Wire.Usbmux.Framing

/-!
# usbmuxd messages

Requests to usbmuxd and the replies leavitate reads from them. Every request may instead be
answered with a `Result` message carrying a non-zero `Number`.
-/

public section

namespace Leavitate.Wire.Usbmux

open Plister

/-- How the client names itself to usbmuxd. -/
structure ClientInfo where
  /-- The program name. -/
  progName : String := "leavitate"
  /-- The client version string. -/
  clientVersion : String := "leavitate"
  deriving Repr, Inhabited

/-- A request to usbmuxd. -/
inductive Request where
  /-- List the attached devices. -/
  | listDevices
  /-- Read the pair record stored for a device. -/
  | readPairRecord (udid : UDID)
  /-- Read the identifier of this usbmuxd installation. -/
  | readBUID
  /-- Turn this connection into a byte stream to a port on a device. -/
  | connect (device : AttachmentId) (port : Port)
  deriving Repr

/-- The request as the plist usbmuxd expects. -/
def Request.toPlist (client : ClientInfo) : Request → Plist
  | .listDevices => base "ListDevices" #[]
  | .readPairRecord udid => base "ReadPairRecord" #[("PairRecordID", .string udid.value)]
  | .readBUID => base "ReadBUID" #[]
  | .connect device port =>
    base "Connect" #[("DeviceID", .int device.value), ("PortNumber", .int port.toWire.toNat)]
where
  /-- The fields every request carries. -/
  base (messageType : String) (fields : Array (String × Plist)) : Plist :=
    .dict (#[("MessageType", .string messageType), ("ProgName", .string client.progName),
      ("ClientVersionString", .string client.clientVersion)] ++ fields)

/-- The bytes of a request frame. -/
def Request.encode (client : ClientInfo) (tag : UInt32) (r : Request) : Except Error ByteArray := do
  let body ← toXml (r.toPlist client)
  (framing.encode { version := protocolVersion, messageType := plistMessage, tag } body).mapError
    (.protocol ∘ .frame)

/-- Read a reply frame's plist, checking its header. -/
def decodeReply (h : Header) (payload : ByteArray) : Except Error Plist := do
  unless h.version == protocolVersion do
    throw (.protocol (.unexpectedReply s!"usbmuxd protocol version {h.version}"))
  unless h.messageType == plistMessage do
    throw (.protocol (.unexpectedReply s!"usbmuxd message type {h.messageType}"))
  ofBytes payload

/-- Fail if the reply is a `Result` with a non-zero `Number`. -/
def checkResult (p : Plist) : Except Error Unit := do
  if (p.getAs? (α := String) "MessageType").toOption == some "Result" then
    let n : Nat ← field p "Number"
    if let some r := UsbmuxResult.ofCode? n then throw (.usbmux r)

/-- How a device is attached. -/
inductive ConnectionType where
  /-- By cable. -/
  | usb
  /-- Over the network. -/
  | network
  /-- Any other kind usbmuxd reports. -/
  | other (name : String)
  deriving DecidableEq, Repr, Inhabited

/-- The connection type a usbmuxd `ConnectionType` string names. -/
def ConnectionType.ofString : String → ConnectionType
  | "USB" => .usb
  | "Network" => .network
  | s => .other s

/-- One device in a `ListDevices` reply. -/
structure DeviceEntry where
  /-- usbmuxd's handle for this attachment. -/
  attachmentId : AttachmentId
  /-- The device's identity. -/
  udid : UDID
  /-- How it is attached. -/
  connectionType : ConnectionType
  deriving DecidableEq, Repr, Inhabited

/-- Read one `DeviceList` entry. -/
def DeviceEntry.ofPlist (p : Plist) : Except Error DeviceEntry := do
  let id : Nat ← field p "DeviceID"
  let props : Plist ← field p "Properties"
  let udid : String ← field props "SerialNumber"
  let conn : String ← field props "ConnectionType"
  return { attachmentId := ⟨id⟩, udid := ⟨udid⟩, connectionType := .ofString conn }

/-- Read a `ListDevices` reply. -/
def decodeDeviceList (p : Plist) : Except Error (Array DeviceEntry) := do
  checkResult p
  let entries : Array Plist ← field p "DeviceList"
  entries.mapM DeviceEntry.ofPlist

/-- Read a `ReadPairRecord` reply: the pair record's bytes, themselves a plist. -/
def decodePairRecordData (p : Plist) : Except Error ByteArray := do
  checkResult p
  field p "PairRecordData"

/-- Read a `ReadBUID` reply. -/
def decodeBUID (p : Plist) : Except Error String := do
  checkResult p
  field p "BUID"

/-- Read a `Connect` reply: a `Result` with `Number` 0 on success. -/
def decodeConnect (p : Plist) : Except Error Unit := do
  let kind : String ← field p "MessageType"
  unless kind == "Result" do throw (.protocol (.unexpectedReply s!"{kind} in reply to Connect"))
  checkResult p

end Leavitate.Wire.Usbmux
