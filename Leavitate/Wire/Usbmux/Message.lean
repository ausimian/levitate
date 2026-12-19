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

/-- The request's `MessageType`. -/
def Request.name : Request → String
  | .listDevices => "ListDevices"
  | .readPairRecord _ => "ReadPairRecord"
  | .readBUID => "ReadBUID"
  | .connect .. => "Connect"

/-- The request as the plist usbmuxd expects. -/
def Request.toPlist (client : ClientInfo) : Request → Plist
  | r@(.listDevices) => base r.name #[]
  | r@(.readPairRecord udid) => base r.name #[("PairRecordID", .string udid.value)]
  | r@(.readBUID) => base r.name #[]
  | r@(.connect device port) =>
    base r.name #[("DeviceID", .int device.value), ("PortNumber", .int port.toWire.toNat)]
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

/-- Choose a USB-attached device: the one with `udid` if given, otherwise the only one. -/
def selectDevice (entries : Array DeviceEntry) (udid : Option UDID) : Except Error DeviceEntry :=
  let usb := entries.filter (·.connectionType == .usb)
  match udid with
  | some u =>
    match usb.find? (·.udid == u) with
    | some e => .ok e
    | none => .error (.deviceNotFound (some u))
  | none =>
    if h : usb.size = 1 then .ok usb[0]
    else if usb.isEmpty then .error (.deviceNotFound none)
    else .error (.multipleDevices (usb.map (·.udid)))

/-- The chosen device is one of the entries, attached by USB, with the requested UDID if one
was given. -/
theorem selectDevice_spec {entries : Array DeviceEntry} {udid : Option UDID} {e : DeviceEntry}
    (h : selectDevice entries udid = .ok e) :
    e ∈ entries ∧ e.connectionType = .usb ∧ ∀ u, udid = some u → e.udid = u := by
  cases udid with
  | some u =>
    simp only [selectDevice] at h
    cases hf : (entries.filter (·.connectionType == .usb)).find? (·.udid == u) with
    | none => simp [hf] at h
    | some x =>
      simp only [hf, Except.ok.injEq] at h
      subst h
      have hmem := Array.mem_of_find?_eq_some hf
      have hu := Array.find?_some hf
      simp only [Array.mem_filter, beq_iff_eq] at hmem hu
      exact ⟨hmem.1, hmem.2, fun u' hu' => by cases hu'; exact hu⟩
  | none =>
    simp only [selectDevice] at h
    by_cases hs : (entries.filter (·.connectionType == .usb)).size = 1
    · simp only [hs, ↓reduceDIte, Except.ok.injEq] at h
      subst h
      have hmem := Array.getElem_mem (xs := entries.filter (·.connectionType == .usb)) (i := 0)
        (by omega)
      simp only [Array.mem_filter, beq_iff_eq] at hmem
      exact ⟨hmem.1, hmem.2, fun _ h => by cases h⟩
    · simp only [hs, ↓reduceDIte] at h
      split at h <;> cases h

end Leavitate.Wire.Usbmux
