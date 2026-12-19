module

public import Plister
public import Leavitate.Wire.Plist
public import Leavitate.Wire.Lockdown.Framing

/-!
# Lockdown messages

Requests to lockdown and the replies leavitate reads from them. A reply echoes the request's
name in `Request` and reports failure in `Error`.
-/

public section

namespace Leavitate.Wire.Lockdown

open Plister

/-- The label leavitate sends with lockdown requests unless told otherwise. -/
def defaultLabel : String := "leavitate"

/-- A request to lockdown. -/
inductive Request where
  /-- Ask what service answers on this connection. -/
  | queryType
  /-- Read a property: a key within a domain, a whole domain, or the global domain. -/
  | getValue (domain : Option String) (key : Option String)
  /-- Start a session authenticated by a pair record's host. -/
  | startSession (hostId : String) (systemBUID : String)
  /-- End a session. -/
  | stopSession (sessionId : String)
  deriving DecidableEq, Repr

/-- The request's name, which the reply echoes. -/
def Request.name : Request → String
  | .queryType => "QueryType"
  | .getValue .. => "GetValue"
  | .startSession .. => "StartSession"
  | .stopSession _ => "StopSession"

/-- The request as the plist lockdown expects. -/
def Request.toPlist (label : String) (r : Request) : Plist :=
  .dict (#[("Label", .string label), ("Request", .string r.name)] ++ fields r)
where
  /-- The fields specific to each request. -/
  fields : Request → Array (String × Plist)
    | .queryType => #[]
    | .getValue domain key =>
      (domain.map (("Domain", Plist.string ·))).toArray ++ (key.map (("Key", Plist.string ·))).toArray
    | .startSession hostId buid => #[("HostID", .string hostId), ("SystemBUID", .string buid)]
    | .stopSession sessionId => #[("SessionID", .string sessionId)]

/-- The bytes of a request frame. -/
def Request.encode (label : String) (r : Request) : Except Error ByteArray := do
  (framing.encode () (← toXml (r.toPlist label))).mapError (.protocol ∘ .frame)

/-- Read a reply to `r`: fail with its `Error` if it has one, or if it answers another
request. -/
def decodeReply (r : Request) (payload : ByteArray) : Except Error Plist := do
  let p ← ofBytes payload
  if let some e ← (field? p "Error" : Except Error (Option String)) then
    throw (.lockdown (.ofString e))
  let name : String ← field p "Request"
  unless name == r.name do
    throw (.protocol (.unexpectedReply s!"{name} in reply to {r.name}"))
  return p

/-- Read a `QueryType` reply: the type of service answering. -/
def decodeQueryType (p : Plist) : Except Error String :=
  field p "Type"

/-- Read a `GetValue` reply: the value, if the device sent one. -/
def decodeGetValue (p : Plist) : Except Error (Option Plist) :=
  field? p "Value"

/-- What a successful `StartSession` reports. -/
structure SessionInfo where
  /-- Identifies the session in `StopSession`. -/
  sessionId : String
  /-- Whether the connection must switch to TLS now. -/
  enableSSL : Bool
  deriving DecidableEq, Repr

/-- Read a `StartSession` reply. -/
def decodeStartSession (p : Plist) : Except Error SessionInfo := do
  return { sessionId := ← field p "SessionID", enableSSL := (← field? p "EnableSessionSSL").getD false }

/-- Well-known properties of the global domain, each absent if the device did not report it. -/
structure DeviceSummary where
  /-- The name the user gave the device. -/
  deviceName : Option String
  /-- The hardware model, such as `iPhone13,1`. -/
  productType : Option String
  /-- The OS version, such as `18.2`. -/
  productVersion : Option String
  /-- The OS build, such as `22C152`. -/
  buildVersion : Option String
  /-- The device's UDID. -/
  uniqueDeviceId : Option String
  deriving DecidableEq, Repr

/-- Read the well-known properties from a global-domain `GetValue` value. A property of the
wrong type counts as absent. -/
def DeviceSummary.ofPlist (p : Plist) : DeviceSummary :=
  let str (k : String) : Option String := (p.getAs? (α := String) k).toOption
  { deviceName := str "DeviceName", productType := str "ProductType",
    productVersion := str "ProductVersion", buildVersion := str "BuildVersion",
    uniqueDeviceId := str "UniqueDeviceID" }

end Leavitate.Wire.Lockdown
