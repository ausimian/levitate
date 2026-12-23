module

public import Levitate.Wire.Xpc

/-!
# The RSD service directory

Remote Service Discovery (RSD) listens inside the tunnel on the port the CDTunnel handshake
names. A client opens a RemoteXPC connection to it and sends a handshake dictionary; RSD answers
with one of its own, which describes the device under `Properties` and lists the services
reachable through the tunnel under `Services`, each with the port it listens on.

The handshake and the reading of entries follow a reference implementation: a port may be a
decimal string or an integer, `Entitlement` is at the top level of an entry, and `UsesRemoteXPC`
is under its `Properties`. An entry that cannot be read is kept by name in `skipped`, not fatal.
-/

public section

namespace Levitate.Wire.Rsd

open Levitate.Wire.Xpc

/-- The messaging protocol version the client's handshake declares. -/
def messagingProtocolVersion : UInt64 := 7

/-- The RemoteXPC version flags the client's handshake declares. -/
def remoteXpcVersionFlags : UInt64 := 0x0100000000000006

/-- The client's handshake, identifying the client by the 16 bytes of `uuid`. -/
def handshakeRequest (uuid : ByteArray) : Value :=
  .dict #[
    ("MessageType", .string "Handshake"),
    ("MessagingProtocolVersion", .uint64 messagingProtocolVersion),
    ("Properties", .dict #[
      ("RemoteXPCVersionFlags", .uint64 remoteXpcVersionFlags),
      ("SensitivePropertiesVisible", .bool true)]),
    ("Services", .dict #[]),
    ("UUID", .uuid uuid)]

/-- A service reachable through the tunnel. -/
structure Service where
  /-- The service's name, such as `com.apple.mobile.lockdown.remote.trusted`. -/
  name : String
  /-- The port it listens on, at the device's tunnel address. -/
  port : UInt16
  /-- The entitlement a client needs, if the entry names one. -/
  entitlement : Option String
  /-- Whether it speaks RemoteXPC; if not, it speaks its own protocol over TCP, as lockdown's
  services do. -/
  usesRemoteXpc : Bool

/-- What RSD answers with. -/
structure Directory where
  /-- What RSD says about the device, such as its UDID and OS version. -/
  properties : Value
  /-- The services it lists, in the order it listed them. -/
  services : Array Service
  /-- The names of entries that could not be read. -/
  skipped : Array String

/-- A port, from a decimal string or an integer, between 1 and 65535. -/
def port? : Value → Option UInt16
  | .string s => s.toNat?.bind fun n => if 0 < n && n < 65536 then some n.toUInt16 else none
  | .uint64 n => if 0 < n && n < 65536 then some n.toUInt16 else none
  | .int64 n => if 0 < n && n < 65536 then some n.toNatClampNeg.toUInt16 else none
  | _ => none

/-- Read one entry of `Services`. -/
def decodeService (name : String) (entry : Value) : Option Service := do
  let port ← (entry.get? "Port").bind port?
  let entitlement := match entry.get? "Entitlement" with
    | some (.string s) => some s
    | _ => none
  let usesRemoteXpc := match (entry.get? "Properties").bind (·.get? "UsesRemoteXPC") with
    | some (.bool b) => b
    | _ => entry.get? "UsesRemoteXPC" matches some (.bool true)
  return { name, port, entitlement, usesRemoteXpc }

/-- Read RSD's handshake. -/
def decodeDirectory (v : Value) : Except String Directory := do
  let some (.dict entries) := v.get? "Services"
    | throw "RSD's handshake has no Services dictionary"
  let (services, skipped) := entries.foldl (init := (#[], #[])) fun (ok, bad) (name, entry) =>
    match decodeService name entry with
    | some s => (ok.push s, bad)
    | none => (ok, bad.push name)
  return { properties := (v.get? "Properties").getD (.dict #[]), services, skipped }

/-- A string property of the device, such as `UniqueDeviceID` or `OSVersion`. -/
def Directory.property? (d : Directory) (key : String) : Option String :=
  match d.properties.get? key with
  | some (.string s) => some s
  | _ => none

/-- The service named `name`. -/
def Directory.find? (d : Directory) (name : String) : Option Service :=
  d.services.find? (·.name == name)

end Levitate.Wire.Rsd
