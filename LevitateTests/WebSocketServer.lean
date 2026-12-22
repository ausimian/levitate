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
def acceptingHandler (onSession : Session → ContextAsync Unit) (session : SessionConfig := {}) :
    Server.StatelessHandler :=
  Server.Handler.ofFns fun req =>
    accept req onSession { selectProtocol := fun offered => offered.find? (· == "echo"), session }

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

/--
Cancelling the context `receive` is called in closes the session with `1001`, whether that is the
context it was first called in or, with `other`, another. The client's close frame then arrives by
the read that the cancellation interrupted: were its bytes lost, the session would wait for them
until `closeTimeout`, longer than `onMock` allows.
-/
def cancelledContext (other : Bool) : TestM Unit := do
  let name := if other then "another context" else "the first context"
  let received : IO.Ref (Array Bool) ← IO.mkRef #[]
  let receive (session : Session) : ContextAsync Unit := do
    let msg ← session.receive
    received.modify (·.push msg.isSome)
  let handler := acceptingHandler (session := { closeTimeout := 10000 }) fun session => do
    let ctx ← (← ContextAsync.getContext).fork
    if other then receive session else receive session ctx
    background do
      Async.sleep 100
      ctx.cancel .cancel
    receive session ctx
  let r ← onMock handler fun c => do
    c.send (upgradeRequest ++ clientFrame { opcode := .text, payload := hello })
    let out ← mockFrames c 1
    c.send (clientFrame { opcode := .close, payload := closePayload 1001 })
    return out ++ (← readAll c)
  checkEq s!"cancelling {name} closes the session with 1001"
    (summary (serverFrames (r.getD .empty))) #[(.close, some 1001)]
  checkEq s!"cancelling {name} ends the session for the receiving task" (← received.get)
    #[true, false]

/-- Sends messages until the session refuses one, counting those sent. -/
partial def flood (session : Session) (payload : ByteArray) (sent : IO.Ref Nat) : Async Unit := do
  session.sendBinary payload
  sent.modify (· + 1)
  flood session payload sent

/-- Whether `count` stops growing, because a send is stuck, within `tries` checks 100 ms apart. -/
def getsStuck (count : IO.Ref Nat) (last : Nat := 0) : (tries : Nat := 50) → Async Bool
  | 0 => return false
  | tries + 1 => do
    Async.sleep 100
    let now ← count.get
    if now > 0 ∧ now == last then return true
    getsStuck count now tries

/-- Whether `cond` comes to hold within `tries` checks 10 ms apart. -/
def eventually (cond : BaseIO Bool) : (tries : Nat := 100) → Async Bool
  | 0 => cond
  | tries + 1 => do
    if ← cond then return true
    Async.sleep 10
    eventually cond tries

/--
A client that never reads fills the socket's buffers, so a send gets stuck holding the write lock.
Once it has taken `writeTimeout` the session ends: the send throws, and so do the sends waiting
behind it, and the receiving task gets `none`. With `shutdown`, the server shuts down while the send
is stuck, and `waitShutdown` still returns.
-/
def stuckWrite (shutdown : Bool) : TestM Unit := do
  let name := if shutdown then "with a shutdown" else "without a shutdown"
  let sent ← IO.mkRef 0
  let refused ← IO.mkRef 0
  let opened : IO.Ref (Option Session) ← IO.mkRef none
  let isOpen : BaseIO Bool := do
    if let some session ← opened.get then session.isOpen else return false
  let received : IO.Promise (Except IO.Error Bool) ← IO.Promise.new
  let payload := ByteArray.mk (Array.replicate 65536 0)
  let handler := acceptingHandler (session := { writeTimeout := 2000 }) fun session => do
    opened.set (some session)
    for _ in [0, 1] do
      background do
        try flood session payload sent
        catch _ => refused.modify (· + 1)
    let msg ← session.receive
    received.resolve (.ok msg.isNone)
  let r ← Async.block do
    let server ← serveLoopback handler
    let ws ← connect server
    ws.send upgradeRequest
    let stuck ← getsStuck sent
    if shutdown then server.shutdown
    -- Less than `closeTimeout`, so that only `writeTimeout` can end the session in time.
    let ended ← within 4000 (Async.ofPromise (pure received))
    server.shutdown
    let stopped ← within 1000 server.waitShutdown
    let bothRefused ← eventually (return (← refused.get) == 2)
    ws.close
    return (stuck, ended, stopped.isSome, bothRefused)
  let (stuck, ended, stopped, bothRefused) := r
  check s!"{name}, a send to a client that never reads gets stuck" stuck
  checkEq s!"{name}, a stuck send ends the session for the receiving task" ended (some true)
  check s!"{name}, the session is not open after a stuck send" !(← isOpen)
  check s!"{name}, the stuck send and the one behind it throw" bothRefused
  check s!"{name}, waitShutdown returns after a stuck send" stopped

/-- A transport whose reads and writes never complete, even once it is closed. -/
structure Stalled where
  /-- Resolved once a write has started. -/
  writing : IO.Promise (Except IO.Error Unit)
  /-- Never resolved. -/
  never : IO.Promise (Except IO.Error Unit)

instance : Transport Stalled where
  recv t _ := do Async.ofPromise (pure t.never); return none
  recvSelector _ _ :=
    { tryFn := return none, registerFn := fun _ => pure (), unregisterFn := pure () }
  sendAll t _ := do
    t.writing.resolve (.ok ())
    Async.ofPromise (pure t.never)

/-- A stuck send ends the session for the tasks waiting for it: a second send, and a receive or a
close, even though closing the transport wakes nothing. -/
def stuckWriteReleasesOthers : TestM Unit := do
  for (name, wait) in [
      ("receive", fun (s : Session) => (do return (← s.receive).isNone : ContextAsync Bool)),
      ("close", fun s => do s.close; return true)] do
    let refused ← IO.mkRef 0
    let (ended, bothRefused) ← Async.block do
      let transport : Stalled := { writing := ← IO.Promise.new, never := ← IO.Promise.new }
      let stream ← UpgradedStream.ofTransport transport .empty
      let session ← Session.new stream (head validFields) (config := { writeTimeout := 500 })
      let send : Async Unit := do
        try session.sendText "x" catch _ => refused.modify (· + 1)
      background send
      Async.ofPromise (pure transport.writing)
      -- The first send holds the write lock, and never completes.
      background send
      -- Less than `closeTimeout`, so that only `writeTimeout` can end the session in time.
      let ended ← within 4000 (wait session).run
      return (ended, ← eventually (return (← refused.get) == 2))
    checkEq s!"a stuck send ends a {name} on the same session" ended (some true)
    check s!"with a {name}, the stuck send and the one behind it throw" bothRefused

/-- Run every WebSocket server test. -/
def all : TestM Unit := do
  guarded "handshake" handshake
  guarded "refusals" refusals
  guarded "echoOverMock" echoOverMock
  guarded "protocolErrorOverMock" protocolErrorOverMock
  guarded "sessionEnds" sessionEnds
  guarded "shutdownClosesSession" shutdownClosesSession
  guarded "cancelledContext, first" (cancelledContext (other := false))
  guarded "cancelledContext, other" (cancelledContext (other := true))
  guarded "stuckWriteReleasesOthers" stuckWriteReleasesOthers
  guarded "stuckWrite" (stuckWrite (shutdown := false))
  guarded "stuckWrite, shutdown" (stuckWrite (shutdown := true))

end LevitateTests.WebSocketServer
