module

public import Updraft.WebSocketServer
public import LevitateTests.Http
public import LevitateTests.WebSocket

/-!
# WebSocket server tests

The opening handshake's checks, and sessions over the forked connection loop: refusals that never
call the session function, echo and the closing handshake over the mock transport, and server
shutdown closing a session with `1001` over loopback TCP.
-/

public section

namespace LevitateTests.WebSocketServer

open Std Std.Async Std.Http Updraft Updraft.WebSocket Updraft.WebSocketServer
open LevitateTests.Http (within text occurrences onMock readAll readUntil serveLoopback connect
  recvUntil stop guarded)
open LevitateTests.WebSocket (clientFrame hello)

/-- The RFC 6455 §1.3 example key. -/
def key : String := "dGhlIHNhbXBsZSBub25jZQ=="

/-- A request head with `fields`, as `GET` over HTTP/1.1 unless told otherwise. -/
def head (fields : List (String × String)) (method : Method := .get) (version : Version := .v11) :
    Request.Head :=
  { method, version, uri := .originForm! "/ws",
    headers := fields.foldl (fun h (n, v) => h.insert! n v) .empty }

/-- The fields of a valid upgrade request. -/
def validFields : List (String × String) :=
  [("Host", "example.com"), ("Upgrade", "websocket"), ("Connection", "Upgrade"),
    ("Sec-WebSocket-Key", key), ("Sec-WebSocket-Version", "13")]

/-- `validFields` with `name` dropped, and `extra` added. -/
def fieldsWithout (name : String) (extra : List (String × String) := []) : List (String × String) :=
  validFields.filter (·.1 != name) ++ extra

/-- The handshake's check of a request, named apart from the harness's `check`. -/
def checkHead : Request.Head → Except Refusal Offer := Updraft.WebSocketServer.check

/-- Whether a check refuses with `400`. -/
def isBadRequest : Except Refusal Offer → Bool
  | .error (.badRequest _) => true
  | _ => false

/-- The handshake's checks of the request. -/
def handshake : TestM Unit := do
  check "a valid upgrade is accepted" (checkHead (head validFields) matches .ok { key := "dGhlIHNhbXBsZSBub25jZQ==", .. })
  for (name, h) in [
      ("a POST", head validFields (method := .post)),
      ("an HTTP/1.0 request", head validFields (version := .v10)),
      ("a request with no Host", head (fieldsWithout "Host")),
      ("a request with no Upgrade", head (fieldsWithout "Upgrade")),
      ("an upgrade to another protocol", head (fieldsWithout "Upgrade" [("Upgrade", "h2c")])),
      ("a Connection without upgrade", head (fieldsWithout "Connection" [("Connection", "keep-alive")])),
      ("a request with no key", head (fieldsWithout "Sec-WebSocket-Key")),
      ("a key of the wrong size",
        head (fieldsWithout "Sec-WebSocket-Key" [("Sec-WebSocket-Key", "c2hvcnQ=")])),
      ("two keys", head (validFields ++ [("Sec-WebSocket-Key", key)]))] do
    check s!"{name} is refused with 400" (isBadRequest (checkHead h))
  checkEq "a wrong version is refused with 426"
    (checkHead (head (fieldsWithout "Sec-WebSocket-Version" [("Sec-WebSocket-Version", "8")])))
    (.error .unsupportedVersion)
  checkEq "a missing version is refused with 426"
    (checkHead (head (fieldsWithout "Sec-WebSocket-Version"))) (.error .unsupportedVersion)
  check "a wrong version and a bad key are refused with 400"
    (isBadRequest (checkHead (head ((fieldsWithout "Sec-WebSocket-Version" [("Sec-WebSocket-Version", "8")]).filter
      (·.1 != "Sec-WebSocket-Key")))))
  check "upgrade among several Connection options, in any case, is accepted"
    (checkHead (head (fieldsWithout "Connection" [("Connection", "keep-alive, UPGRADE")])) matches .ok _)
  check "upgrade on a second Connection field line is accepted"
    (checkHead (head (fieldsWithout "Connection" [("Connection", "keep-alive"), ("Connection", "upgrade")]))
      matches .ok _)
  check "websocket among the Upgrade protocols, in any case, is accepted"
    (checkHead (head (fieldsWithout "Upgrade" [("Upgrade", "h2c, WebSocket")])) matches .ok _)
  let offer := checkHead (head (validFields ++ [("Sec-WebSocket-Protocol", "chat, echo"),
    ("Sec-WebSocket-Protocol", "v2")]))
  checkEq "the offered subprotocols are read in order, from every field line"
    (offer.toOption.map (·.protocols)) (some #["chat", "echo", "v2"])
  let offer := offer.toOption.getD default
  checkEq "an offered subprotocol is agreed on" (agreedProtocol offer (some "echo")) (some "echo")
  checkEq "a subprotocol not offered is not agreed on" (agreedProtocol offer (some "other")) none
  checkEq "the accept fields answer the key"
    (acceptFields offer none) #[("Upgrade", "websocket"), ("Connection", "Upgrade"),
      ("Sec-WebSocket-Accept", "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")]
  checkEq "the accept fields carry the agreed subprotocol"
    ((acceptFields offer (some "echo")).back?) (some ("Sec-WebSocket-Protocol", "echo"))

/-- A request for `/ws` with the fields of a valid upgrade, as bytes, but for `version`. -/
def upgradeRequest (version : String := "13") (extra : String := "") : ByteArray :=
  (s!"GET /ws HTTP/1.1\r\nHost: example.com\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n" ++
    s!"Sec-WebSocket-Key: {key}\r\nSec-WebSocket-Version: {version}\r\n{extra}\r\n").toUTF8

/-- Where the response head in `out` ends: just past its empty line. -/
def headEnd (out : ByteArray) : Option Nat :=
  (List.range out.size).find? (fun i => out.extract i (i + 4) == "\r\n\r\n".toUTF8) |>.map (· + 4)

/-- The response head in `out`, as text. -/
def headText (out : ByteArray) : String :=
  text (out.extract 0 ((headEnd out).getD out.size))

/-- The values of the field `name` in a response head, matching the name in any case. -/
def fieldValues (head name : String) : List String :=
  (head.splitOn "\r\n").filterMap fun line =>
    match line.splitOn ": " with
    | n :: rest => if n.toLower == name.toLower then some (": ".intercalate rest) else none
    | [] => none

/-- Decodes the server frames after the response head in `out`. -/
partial def serverFrames (out : ByteArray) : Array Frame :=
  match headEnd out with
  | some n => go (out.extract n out.size) #[]
  | none => #[]
where
  go (bytes : ByteArray) (acc : Array Frame) : Array Frame :=
    match decode { role := .client } bytes with
    | .ok (some (frame, n)) => go (bytes.extract n bytes.size) (acc.push frame)
    | _ => acc

/-- The opcodes and close codes of frames. -/
def summary (frames : Array Frame) : Array (Opcode × Option UInt16) :=
  frames.map fun f => (f.opcode, if f.opcode == .close then
    (parseClosePayload f.payload).toOption.join.map (·.1) else none)

/-- Reads from a mock client until `out` holds `count` server frames or the server closes. -/
partial def mockFrames (c : Std.Http.Internal.Mock.Client) (count : Nat) (out : ByteArray := .empty) :
    Async ByteArray := do
  if (serverFrames out).size ≥ count then return out
  match ← c.recv? with
  | some more => mockFrames c count (out ++ more)
  | none => return out

/-- Reads from a TCP client until `out` holds `count` server frames or the server closes. -/
partial def tcpFrames (c : TCP.Socket.Client) (count : Nat) (out : ByteArray := .empty) :
    Async ByteArray := do
  if (serverFrames out).size ≥ count then return out
  match ← c.recv? 65536 with
  | some more => tcpFrames c count (out ++ more)
  | none => return out

/-- Echoes messages until the session ends, counting the sessions started. -/
partial def echo (started : IO.Ref Nat) (session : Session) : ContextAsync Unit := do
  started.modify (· + 1)
  loop
where
  loop : ContextAsync Unit := do
    if let some msg ← session.receive then
      session.send msg
      loop

/-- A handler that accepts upgrades with `onSession`, agreeing on `echo` if it is offered. -/
def acceptingHandler (onSession : Session → ContextAsync Unit) : Server.StatelessHandler :=
  Server.Handler.ofFns fun req =>
    accept req onSession { selectProtocol := fun offered => offered.find? (· == "echo") }

/-- Invalid handshakes are refused with the right status and the connection closed, and the session
function never runs. -/
def refusals : TestM Unit := do
  for (name, request, status) in [
      ("a wrong version", upgradeRequest "12", "426"),
      ("a bad key", (text (upgradeRequest)).replace key "c2hvcnQ=" |>.toUTF8, "400"),
      ("a plain request", "GET /ws HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n".toUTF8, "400")] do
    let started ← IO.mkRef 0
    -- The client keeps its side open: the server closes the connection after refusing.
    let r ← onMock (acceptingHandler (echo started)) fun c => do
      c.send request
      return text (← readAll c)
    check s!"the server closes the connection after refusing {name}" r.isSome
    let out := r.getD ""
    check s!"{name} is answered with {status}" (out.startsWith s!"HTTP/1.1 {status}") out
    checkEq s!"{name} does not start a session" (← started.get) 0
    if status == "426" then
      check "a 426 names the version the server speaks"
        (fieldValues out "Sec-WebSocket-Version" == ["13"]) out

/-- An upgrade with frames sent after it in one write: the server answers with the RFC's accept
value and echoes the frames, then echoes the client's close and closes the connection. -/
def echoOverMock : TestM Unit := do
  let started ← IO.mkRef 0
  let r ← onMock (acceptingHandler (echo started)) fun c => do
    c.send (upgradeRequest (extra := "Sec-WebSocket-Protocol: chat, echo\r\n") ++
      clientFrame { opcode := .text, payload := hello } ++
      clientFrame { fin := false, opcode := .binary, payload := ByteArray.mk #[1] } ++
      clientFrame { opcode := .ping, payload := "p".toUTF8 } ++
      clientFrame { opcode := .continuation, payload := ByteArray.mk #[2] } ++
      clientFrame { opcode := .close, payload := closePayload 1000 "done" })
    readAll c
  let out := r.getD .empty
  let outText := headText out
  check "the upgrade is answered with 101" (outText.startsWith "HTTP/1.1 101 Switching Protocols\r\n")
    outText
  check "the 101 carries the RFC's accept value"
    (fieldValues outText "Sec-WebSocket-Accept" == ["s3pPLMBiTxaQ9kYGzzhZRbK+xOo="]) outText
  check "the 101 agrees on the offered subprotocol"
    (fieldValues outText "Sec-WebSocket-Protocol" == ["echo"]) outText
  check "the 101 agrees on no extension" (occurrences outText "Extensions" == 0) outText
  checkEq "one session started" (← started.get) 1
  checkEq "the frames sent with the upgrade are echoed, the ping answered and the close echoed"
    (serverFrames out) #[{ opcode := .text, payload := hello },
      { opcode := .pong, payload := "p".toUTF8 },
      { opcode := .binary, payload := ByteArray.mk #[1, 2] },
      { opcode := .close, payload := closePayload 1000 }]

/-- A protocol error closes the session with `1002`, and the connection after it. -/
def protocolErrorOverMock : TestM Unit := do
  let started ← IO.mkRef 0
  let r ← onMock (acceptingHandler (echo started)) fun c => do
    c.send (upgradeRequest ++ encode { opcode := .text, payload := hello })
    c.getSendChan.close
    readAll c
  checkEq "an unmasked frame is answered with a 1002 close" (summary (serverFrames (r.getD .empty)))
    #[(.close, some 1002)]

/-- A session function that returns, or throws, closes the session with `1000` or `1011`. -/
def sessionEnds : TestM Unit := do
  for (name, code, onSession) in [
      ("returns", (1000 : UInt16), fun (_ : Session) => (pure () : ContextAsync Unit)),
      ("throws", 1011, fun _ => throw (.userError "the session function failed"))] do
    let r ← onMock (acceptingHandler onSession) fun c => do
      c.send upgradeRequest
      -- Wait for the server's close frame, then answer it.
      let out ← mockFrames c 1
      c.send (clientFrame { opcode := .close, payload := closePayload code })
      return out ++ (← readAll c)
    checkEq s!"a session function that {name} closes with {code}"
      (summary (serverFrames (r.getD .empty))) #[(.close, some code)]

/-- Server shutdown closes an open session with `1001`, and `waitShutdown` returns once the session
has ended. -/
def shutdownClosesSession : TestM Unit := do
  let started ← IO.mkRef 0
  let finished ← IO.mkRef false
  let handler := acceptingHandler fun session => do
    try echo started session finally finished.set true
  let r ← Async.block do
    let server ← serveLoopback handler
    let ws ← connect server
    ws.send (upgradeRequest ++ clientFrame { opcode := .text, payload := hello })
    let echoed ← tcpFrames ws 1
    server.shutdown
    -- The server's close frame arrives; the client answers it, as a client would.
    let out ← tcpFrames ws 2 echoed
    ws.send (clientFrame { opcode := .close, payload := closePayload 1001 })
    let stopped ← within 5000 server.waitShutdown
    let finishedAtStop ← finished.get
    let eof ← within 5000 (recvUntil ws "")
    ws.close
    return (out, stopped.isSome, finishedAtStop, eof.isSome)
  let (out, stopped, finishedAtStop, eof) := r
  checkEq "the message is echoed, then shutdown closes the session with 1001"
    (summary (serverFrames out)) #[(.text, none), (.close, some 1001)]
  check "waitShutdown returns once the session has ended" stopped
  check "the session function finished before waitShutdown returned" finishedAtStop
  check "the server closes the connection after the closing handshake" eof

/-- Run every WebSocket server test. -/
def all : TestM Unit := do
  guarded "handshake" handshake
  guarded "refusals" refusals
  guarded "echoOverMock" echoOverMock
  guarded "protocolErrorOverMock" protocolErrorOverMock
  guarded "sessionEnds" sessionEnds
  guarded "shutdownClosesSession" shutdownClosesSession

end LevitateTests.WebSocketServer
