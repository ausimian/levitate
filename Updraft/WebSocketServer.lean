module

public import Std.Http
public import Updraft.Upgrade
public import Updraft.WebSocketServer.Handshake
public import Updraft.WebSocketServer.Session

/-!
# WebSocket server

WebSocket (RFC 6455) over the HTTP server. A handler passes a request to `accept`, which answers it
with a refusal, or with a `101` response that upgrades the connection and runs a function over the
session:

```lean
def handler : Server.StatelessHandler :=
  Server.Handler.ofFns fun req =>
    WebSocketServer.accept req fun session => do
      while true do
        let some msg ← session.receive | break
        session.send msg
```

When the function returns, the session is closed with `1000`; if it throws, with `1011`. When the
server shuts down, `receive` closes the session with `1001` and returns `none`, so a function that
keeps receiving ends with the server.

No extension, such as `permessage-deflate`, is agreed on: frames with RSV bits set are refused.
-/

public section

namespace Updraft.WebSocketServer

open Std Std.Async Std.Http Updraft.WebSocket

/-- How a server accepts WebSocket upgrades. -/
structure Options where
  /--
  Picks a subprotocol from those the client offers, most preferred first, or none. One the client
  did not offer is not agreed on.
  -/
  selectProtocol : Array String → Option String := fun _ => none
  /-- How sessions behave. -/
  session : SessionConfig := {}
deriving Inhabited

/-- A response with a text body. -/
private def textResponse (builder : Response.Builder) (body : String) :
    Async (Response Body.Any) := do
  let res ← builder.text body
  return { res with body := Body.Any.ofBody res.body }

/--
The response that refuses an upgrade. It closes the connection: a client whose handshake failed
does not go on to send HTTP requests, and some wait for the server to close before giving up.
-/
def refusalResponse : Refusal → Async (Response Body.Any)
  | .badRequest reason => textResponse (Response.badRequest.header! "Connection" "close") reason
  | .unsupportedVersion =>
    textResponse (Response.withStatus .upgradeRequired |>.header! "Sec-WebSocket-Version" version
      |>.header! "Connection" "close") "this server speaks WebSocket version 13"

/--
Runs `onSession` over a session on `stream`, then closes it: with `1000` if `onSession` returns
with the session open, and with `1011` if it throws, whose error is thrown again.
-/
def runSession (stream : UpgradedStream) (request : Request.Head) (protocol : Option String)
    (config : SessionConfig) (onSession : Session → ContextAsync Unit) : ContextAsync Unit := do
  let session ← Session.new stream request protocol config
  try
    onSession session
  catch e =>
    try session.close CloseCode.internalError catch _ => pure ()
    throw e
  session.close

/--
Answers a WebSocket upgrade request. A request that is not a valid upgrade is refused with `400`, or
`426` for a WebSocket version other than 13, and `onSession` is not called. A valid one is answered
with `101 Switching Protocols`, and `onSession` runs over the session once the server has written
it. See the module documentation.
-/
def accept (req : Request α) (onSession : Session → ContextAsync Unit) (options : Options := {}) :
    Async (Response Body.Any) := do
  match check req.line with
  | .error refusal => refusalResponse refusal
  | .ok offer =>
    let protocol := agreedProtocol offer (options.selectProtocol offer.protocols)
    let builder := (acceptFields offer protocol).foldl (fun b (name, value) => b.header! name value)
      (Response.new.upgrade (runSession · req.line protocol options.session onSession))
    let res ← builder.empty
    return { res with body := Body.Any.ofBody res.body }

end Updraft.WebSocketServer
