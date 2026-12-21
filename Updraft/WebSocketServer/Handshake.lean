module

public import Std.Http.Data
public import Updraft.WebSocket.Accept

/-!
# The opening handshake

Whether a request is a valid WebSocket upgrade (RFC 6455 §4.2.1), and the fields of the `101`
response that accepts it (RFC 6455 §4.2.2). Pure: it reads the request's head and builds fields,
and leaves writing the response to the server.
-/

public section

namespace Updraft.WebSocketServer

open Std.Http Updraft.WebSocket

/-- The WebSocket version this server speaks (RFC 6455 §4.1). -/
def version : String := "13"

/-- Why a request is not a WebSocket upgrade the server accepts. -/
inductive Refusal where
  /-- The request is not a valid WebSocket upgrade: answered with `400 Bad Request`. -/
  | badRequest (reason : String)
  /--
  The request asks for a WebSocket version other than 13: answered with `426 Upgrade Required` and
  the version the server speaks (RFC 6455 §4.4).
  -/
  | unsupportedVersion
deriving Repr, BEq, Inhabited

/-- What a valid upgrade request asks for. -/
structure Offer where
  /-- The client's `Sec-WebSocket-Key`. -/
  key : String
  /-- The subprotocols the client offers in `Sec-WebSocket-Protocol`, most preferred first. -/
  protocols : Array String := #[]
deriving Repr, BEq, Inhabited

/-! The header fields the handshake reads. -/
namespace FieldName

/-- `Upgrade`. -/
def upgrade : Header.Name := .mk "upgrade"

/-- `Sec-WebSocket-Key`. -/
def key : Header.Name := .mk "sec-websocket-key"

/-- `Sec-WebSocket-Version`. -/
def version : Header.Name := .mk "sec-websocket-version"

/-- `Sec-WebSocket-Protocol`. -/
def protocol : Header.Name := .mk "sec-websocket-protocol"

/-- `Sec-WebSocket-Accept`. -/
def accept : Header.Name := .mk "sec-websocket-accept"

end FieldName

/-- The comma-separated elements of every field line of `name`, trimmed, with empty ones dropped. -/
def listElements (headers : Headers) (name : Header.Name) : Array String :=
  (headers.getAll? name |>.getD #[]).flatMap fun value =>
    (value.value.splitOn ",").toArray.filterMap fun element =>
      let element := element.trimAscii.toString
      if element.isEmpty then none else some element

/-- Whether a list field `name` has the element `token`, ignoring case. -/
def hasToken (headers : Headers) (name : Header.Name) (token : String) : Bool :=
  (listElements headers name).any (·.toLower == token.toLower)

/-- The value of a field that must appear on exactly one line, or `none`. -/
def single? (headers : Headers) (name : Header.Name) : Option String :=
  match headers.getAll? name with
  | some #[value] => some value.value
  | _ => none

/--
Checks that a request is a WebSocket upgrade this server accepts: a `GET` over HTTP/1.1, with
`Host`, `Upgrade: websocket`, `upgrade` among the `Connection` options, a `Sec-WebSocket-Key` of 16
bytes in base64, and `Sec-WebSocket-Version: 13` (RFC 6455 §4.2.1). A request that is valid but for
its version is refused as `unsupportedVersion`.
-/
def check (head : Request.Head) : Except Refusal Offer := do
  let headers := head.headers
  unless head.method == .get do
    throw (.badRequest "a WebSocket upgrade must be a GET request")
  unless head.version == .v11 do
    throw (.badRequest "a WebSocket upgrade must be an HTTP/1.1 request")
  unless headers.contains .host do
    throw (.badRequest "the request has no Host field")
  unless hasToken headers FieldName.upgrade "websocket" do
    throw (.badRequest "the request does not ask to upgrade to websocket")
  unless hasToken headers .connection "upgrade" do
    throw (.badRequest "the Connection field does not have the upgrade option")
  let some key := single? headers FieldName.key
    | throw (.badRequest "the request does not have exactly one Sec-WebSocket-Key")
  unless isValidKey key do
    throw (.badRequest "the Sec-WebSocket-Key is not 16 bytes in base64")
  unless single? headers FieldName.version == some version do
    throw .unsupportedVersion
  return { key, protocols := listElements headers FieldName.protocol }

/-- The subprotocol agreed on: `chosen`, if the client offered it. -/
def agreedProtocol (offer : Offer) (chosen : Option String) : Option String :=
  chosen.filter offer.protocols.contains

/--
The fields of the `101` response that accepts `offer`, agreeing on `protocol` if the client offered
it. No extension is agreed on, so the response has no `Sec-WebSocket-Extensions` field.
-/
def acceptFields (offer : Offer) (protocol : Option String) : Array (String × String) :=
  let fields := #[("Upgrade", "websocket"), ("Connection", "Upgrade"),
    ("Sec-WebSocket-Accept", acceptKey offer.key)]
  match agreedProtocol offer protocol with
  | some p => fields.push ("Sec-WebSocket-Protocol", p)
  | none => fields

end Updraft.WebSocketServer
