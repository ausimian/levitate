module

public import Updraft
public import LevitateTests.Harness

/-!
# HTTP server tests

The forked connection loop over the stdlib's mock transport, and the server over loopback TCP:
plain requests still behave as in the stdlib, and a `101` response with an `UpgradeCallback` hands
the connection over.
-/

public section

namespace LevitateTests.Http

open Std Std.Async Std.Http Std.Http.Internal Updraft

/-- `act`, or `none` if it does not finish within `ms` milliseconds. -/
def within (ms : Nat) (act : Async α) : Async (Option α) :=
  Async.race (some <$> act) (do Async.sleep (.ofNat ms); pure none)

/-- The text of `bytes`. -/
def text (bytes : ByteArray) : String :=
  String.fromUTF8? bytes |>.getD "<not UTF-8>"

/-- How many times `pattern` occurs in `s`. -/
def occurrences (s pattern : String) : Nat :=
  (s.splitOn pattern).length - 1

/-- A `200 OK` response with `body`. -/
def textResponse (body : String) : Async (Response Body.Any) := do
  let res ← Response.ok |>.text body
  return { res with body := Body.Any.ofBody res.body }

/-- A `101` response asking for a WebSocket upgrade, which `onUpgrade` speaks. -/
def upgradeResponse (onUpgrade : UpgradedStream → ContextAsync Unit) :
    Async (Response Body.Any) := do
  let res ← Response.new |>.upgrade onUpgrade
    |>.header! "Upgrade" "websocket" |>.header! "Connection" "Upgrade" |>.empty
  return { res with body := Body.Any.ofBody res.body }

/-- Whether a request asks for an upgrade. -/
def asksUpgrade (req : Request Body.Stream) : Bool :=
  req.line.headers.contains (Header.Name.ofString! "upgrade")

/-- What a test's handler saw: the failures it was told about, and the upgrade callbacks run. -/
structure Log where
  /-- The errors given to `onFailure`. -/
  failures : IO.Ref (Array String)
  /-- How many upgrade callbacks started. -/
  upgrades : IO.Ref Nat

/-- An empty log. -/
def Log.new : BaseIO Log :=
  return { failures := ← IO.mkRef #[], upgrades := ← IO.mkRef 0 }

/-- A handler that answers with `respond` and records failures in `log`. -/
def handlerOf (log : Log) (respond : Request Body.Stream → ContextAsync (Response Body.Any)) :
    Server.StatelessHandler :=
  Server.Handler.ofFns respond (onFailure := fun e => log.failures.modify (·.push (toString e)))

/-- Counts the upgrade in `log`, then runs `f`. -/
def counted (log : Log) (f : UpgradedStream → ContextAsync Unit) :
    UpgradedStream → ContextAsync Unit := fun stream => do
  log.upgrades.modify (· + 1)
  f stream

/-- Receives the next bytes, or `none` once the stream ends or its context is cancelled. -/
def recvOrDone (stream : UpgradedStream) (size : UInt64 := 4096) :
    ContextAsync (Option ByteArray) := do
  Selectable.one #[
    .case (stream.recvSelector size) pure,
    .case (← ContextAsync.doneSelector) (fun _ => pure none)]

/-- Echoes everything received until the stream ends or the connection is cancelled. -/
partial def echo (stream : UpgradedStream) : ContextAsync Unit := do
  if let some bytes ← recvOrDone stream then
    stream.sendAll #[bytes]
    echo stream

/-- Configuration for the tests: short timeouts and no `Date` field. -/
def testConfig : Config :=
  { lingeringTimeout := 1000, generateDate := false }

/-- A WebSocket upgrade request, as HTTP/1.1 unless `version` says otherwise. -/
def upgradeRequest (version : String := "HTTP/1.1") (extra : String := "") : String :=
  s!"GET /ws {version}\r\nHost: example.com\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n{extra}\r\n"

/-! ## Over the mock transport -/

/-- Reads from the client until the server closes the connection. -/
partial def readAll (client : Mock.Client) (acc : ByteArray := .empty) : Async ByteArray := do
  match ← client.recv? with
  | some bytes => readAll client (acc ++ bytes)
  | none => return acc

/-- Reads from the client until what was read contains `pattern`, or the server closes. -/
partial def readUntil (client : Mock.Client) (pattern : String) (acc : ByteArray := .empty) :
    Async ByteArray := do
  if occurrences (text acc) pattern > 0 then return acc
  match ← client.recv? with
  | some bytes => readUntil client pattern (acc ++ bytes)
  | none => return acc

/-- Serves one mock connection with the forked loop, runs `client` against it, then waits for the
connection to end. Returns `none` if that takes longer than 5 s. -/
def onMock (handler : Server.StatelessHandler) (client : Mock.Client → Async α)
    (config : Config := testConfig) : IO (Option α) := Async.block do
  let (c, s) ← Mock.new
  let served : IO.Promise (Except IO.Error Unit) ← IO.Promise.new
  background do
    try (Updraft.Server.serveConnection s handler config).run
    finally served.resolve (.ok ())
  within 5000 do
    let result ← client c
    Async.ofPromise (pure served)
    return result

/-- Keep-alive: two pipelined requests get two responses on one connection. -/
def keepAlive : TestM Unit := do
  let log ← Log.new
  let r ← onMock (handlerOf log fun _ => textResponse "hello") fun c => do
    c.send ("GET /a HTTP/1.1\r\nHost: x\r\n\r\nGET /b HTTP/1.1\r\nHost: x\r\n\r\n".toUTF8)
    c.getSendChan.close
    return text (← readAll c)
  let out := r.getD ""
  checkEq "keep-alive answers both pipelined requests" (occurrences out "HTTP/1.1 200 OK") 2

/-- `Connection: close` ends the connection after the first response. -/
def connectionClose : TestM Unit := do
  let log ← Log.new
  let r ← onMock (handlerOf log fun _ => textResponse "bye") fun c => do
    c.send ("GET /a HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\nGET /b HTTP/1.1\r\nHost: x\r\n\r\n".toUTF8)
    return text (← readAll c)
  let out := r.getD ""
  checkEq "Connection: close answers only the first request" (occurrences out "HTTP/1.1 200 OK") 1
  check "Connection: close is echoed" (occurrences out "Connection: close" == 1) out

/-- A `101` without an upgrade callback is still answered with `500`. -/
def informationalWithoutCallback : TestM Unit := do
  let log ← Log.new
  let r ← onMock (handlerOf log fun _ => do
      let res ← Response.withStatus .switchingProtocols |>.header! "Upgrade" "websocket" |>.empty
      return { res with body := Body.Any.ofBody res.body }) fun c => do
    c.send (upgradeRequest).toUTF8
    return text (← readAll c)
  let out := r.getD ""
  check "a 101 without a callback is answered with 500"
    (out.startsWith "HTTP/1.1 500 Internal Server Error") out
  check "a 101 without a callback is reported" !(← log.failures.get).isEmpty

/-- The upgrade request and the first bytes of the new protocol arrive in one write: the callback
reads those bytes first, in order and in pieces no larger than it asked for, then reads the socket. -/
def upgradeLeftover : TestM Unit := do
  let log ← Log.new
  let reads ← IO.mkRef (#[] : Array String)
  let onUpgrade := counted log fun stream => do
    let mut n := 0
    while n < 3 do
      let size : UInt64 := if n == 0 then 2 else 4096
      let some bytes ← stream.recv size | break
      reads.modify (·.push (text bytes))
      stream.sendAll #["got:".toUTF8 ++ bytes]
      n := n + 1
  let r ← onMock (handlerOf log fun _ => upgradeResponse onUpgrade) fun c => do
    c.send (upgradeRequest ++ "HELLO").toUTF8
    let first ← readUntil c "got:LLO"
    -- If the upgrade failed, the server has closed the connection.
    try c.send "WORLD".toUTF8 catch _ => pure ()
    return text (first ++ (← readAll c))
  let out := r.getD ""
  check "the 101 head is written as the handler set it"
    (out.startsWith "HTTP/1.1 101 Switching Protocols\r\n") out
  check "the 101 head carries the handler's fields"
    (occurrences out "Upgrade: websocket\r\n" == 1 ∧ occurrences out "Connection: Upgrade\r\n" == 1) out
  check "the 101 head has no framing fields"
    (occurrences out "Content-Length" == 0 ∧ occurrences out "Transfer-Encoding" == 0) out
  checkEq "left-over bytes come first, in order, then the socket's" (← reads.get) #["HE", "LLO", "WORLD"]
  check "the upgraded stream carries the new protocol"
    (out.endsWith "\r\n\r\ngot:HEgot:LLOgot:WORLD") out
  checkEq "an upgrade reports no failure" (← log.failures.get) #[]

/-- A stream closed before its left-over bytes are read does not hand them out afterwards. -/
def upgradeClosedDropsLeftover : TestM Unit := do
  let log ← Log.new
  let after ← IO.mkRef (none : Option String)
  let onUpgrade := counted log fun stream => do
    stream.close
    let read ← try
        pure ((← stream.recv 4096).map text |>.getD "end of stream")
      catch _ => pure "an error"
    after.set (some read)
  let _ ← onMock (handlerOf log fun _ => upgradeResponse onUpgrade) fun c => do
    c.send (upgradeRequest ++ "HELLO").toUTF8
    readAll c
  let read ← after.get
  check "a read after closing returns no bytes"
    (read == some "end of stream" ∨ read == some "an error") s!"{read}"

/-- A handler that reads the empty body before upgrading still upgrades, even on the last request
the connection allows, where the HTTP reader closes once the request ends. -/
def upgradeAfterReadingBody : TestM Unit := do
  let log ← Log.new
  let handler := handlerOf log fun req => do
    let body : ByteArray ← req.body.readAll
    if body.isEmpty then upgradeResponse (counted log echo) else textResponse "body"
  let r ← onMock handler (config := { testConfig with maxRequests := 1 }) fun c => do
    c.send (upgradeRequest ++ "ping").toUTF8
    let out ← readUntil c "\r\n\r\nping"
    -- The server has closed the connection if it refused the upgrade.
    try c.getSendChan.close catch _ => pure ()
    return text (out ++ (← readAll c))
  let out := r.getD ""
  check "an upgrade after reading the empty body succeeds"
    (out.startsWith "HTTP/1.1 101" ∧ out.endsWith "\r\n\r\nping") out
  checkEq "an upgrade after reading the empty body reports no failure" (← log.failures.get) #[]

/-- An upgrade of an HTTP/1.0 request is refused with `500`, without calling the callback. -/
def upgradeHttp10 : TestM Unit := do
  let log ← Log.new
  let r ← onMock (handlerOf log fun _ => upgradeResponse (counted log echo)) fun c => do
    c.send (upgradeRequest "HTTP/1.0").toUTF8
    return text (← readAll c)
  let out := r.getD ""
  check "an HTTP/1.0 upgrade is answered with 500" (out.startsWith "HTTP/1.1 500") out
  checkEq "an HTTP/1.0 upgrade does not call the callback" (← log.upgrades.get) 0
  check "an HTTP/1.0 upgrade is reported" !(← log.failures.get).isEmpty

/-- An upgrade request with a body is refused with `500`, without calling the callback. -/
def upgradeWithBody (name : String) (framing : String) (body : String) : TestM Unit := do
  let log ← Log.new
  let r ← onMock (handlerOf log fun _ => upgradeResponse (counted log echo)) fun c => do
    c.send (upgradeRequest (extra := framing) ++ body).toUTF8
    return text (← readAll c)
  let out := r.getD ""
  check s!"an upgrade request with a {name} body is answered with 500" (out.startsWith "HTTP/1.1 500") out
  checkEq s!"an upgrade request with a {name} body does not call the callback" (← log.upgrades.get) 0
  check s!"an upgrade request with a {name} body is reported" !(← log.failures.get).isEmpty

/-- A mock server whose writes can be made to fail or to never complete. -/
structure Faulty where
  /-- The connection. -/
  inner : Mock.Server
  /-- `some true` makes writes fail, `some false` makes them hang, `none` lets them through. -/
  fault : IO.Ref (Option Bool)
  /-- Never resolved: a hanging write waits for it. -/
  never : IO.Promise (Except IO.Error Unit)

instance : Transport Faulty where
  recv s n := Transport.recv s.inner n
  recvSelector s n := Transport.recvSelector s.inner n
  sendAll s data := do
    match ← s.fault.get with
    | some true => throw (.userError "the write failed")
    | some false => Async.ofPromise (pure s.never)
    | none => Transport.sendAll s.inner data
  close s := Transport.close s.inner

/-- A failed or timed-out write of the `101` head closes the connection without calling the
callback. -/
def upgradeWriteFails (name : String) (hang : Bool) : TestM Unit := do
  let log ← Log.new
  let r ← Async.block do
    let (c, s) ← Mock.new
    let fault ← IO.mkRef none
    let faulty : Faulty := { inner := s, fault, never := ← IO.Promise.new }
    let handler := handlerOf log fun _ => do
      fault.set (some !hang)
      upgradeResponse (counted log echo)
    let served : IO.Promise (Except IO.Error Unit) ← IO.Promise.new
    background do
      try (Updraft.Server.serveConnection faulty handler { testConfig with writeTimeout := 200 }).run
      finally served.resolve (.ok ())
    within 5000 do
      c.send (upgradeRequest ++ "HELLO").toUTF8
      Async.ofPromise (pure served)
      -- The mock reads `none` once the server closed the connection.
      readAll c
  check s!"a {name} 101 write ends the connection" r.isSome
  checkEq s!"a {name} 101 write does not call the callback" (← log.upgrades.get) 0
  check s!"a {name} 101 write is reported" !(← log.failures.get).isEmpty

/-! ## Over loopback TCP -/

/-- Serves `handler` on an ephemeral loopback port. -/
def serveLoopback (handler : Server.StatelessHandler) (config : Config := testConfig) :
    Async Updraft.Server :=
  Updraft.Server.serve (.v4 ⟨.ofParts 127 0 0 1, 0⟩) handler config

/-- A client connected to `server`. -/
def connect (server : Updraft.Server) : Async TCP.Socket.Client := do
  let client ← TCP.Socket.Client.mk
  client.connect server.localAddr.get!
  return client

/-- Reads until what was read contains `pattern` or the server closes its side. -/
partial def recvUntil (client : TCP.Socket.Client) (pattern : String) (acc : ByteArray := .empty) :
    Async ByteArray := do
  if !pattern.isEmpty ∧ occurrences (text acc) pattern > 0 then return acc
  match ← client.recv? 65536 with
  | some bytes => recvUntil client pattern (acc ++ bytes)
  | none => return acc

/-- Shuts the server down and waits for it, for at most 5 s. -/
def stop (server : Updraft.Server) : Async Bool := do
  server.shutdown
  return (← within 5000 server.waitShutdown).isSome

/-- One server and port serves both plain responses and upgrades. -/
def onePort : TestM Unit := do
  let log ← Log.new
  let handler := handlerOf log fun req =>
    if asksUpgrade req then upgradeResponse (counted log echo) else textResponse "plain"
  let r ← Async.block do
    let server ← serveLoopback handler
    let result ← within 5000 do
      let plain ← connect server
      plain.send "GET /plain HTTP/1.1\r\nHost: x\r\n\r\n".toUTF8
      let plainOut ← recvUntil plain "\r\n\r\nplain"
      let ws ← connect server
      ws.send (upgradeRequest ++ "ping").toUTF8
      let wsOut ← recvUntil ws "\r\n\r\nping"
      -- The plain connection still serves after the other one was upgraded.
      plain.send "GET /again HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n".toUTF8
      let againOut ← recvUntil plain ""
      plain.close
      ws.close
      return (text plainOut, text wsOut, text againOut)
    discard (stop server)
    return result
  let (plain, ws, again) := r.getD ("", "", "")
  check "the port serves a plain request" (plain.startsWith "HTTP/1.1 200 OK" ∧ plain.endsWith "plain") plain
  check "the port serves an upgrade" (ws.startsWith "HTTP/1.1 101" ∧ ws.endsWith "\r\n\r\nping") ws
  check "the port serves plain requests next to an upgrade" (again.startsWith "HTTP/1.1 200 OK") again

/-- Lingering close: a response written while the client is still sending its body reaches the
client whole, though the client reads it only after the server is done with the connection. Closing
the socket with the body unread would make the kernel reset the connection, which discards the
response the client has not read yet. -/
def lingeringClose : TestM Unit := do
  let log ← Log.new
  let handler := handlerOf log fun _ => textResponse "early"
  let chunk := ByteArray.mk (Array.replicate 65536 ('a'.toUInt8))
  let r ← Async.block do
    let server ← serveLoopback handler
    let result ← within 5000 do
      let client ← connect server
      client.send ("POST /upload HTTP/1.1\r\nHost: x\r\nConnection: close\r\n" ++
        "Content-Length: 1000000\r\n\r\n").toUTF8
      client.send chunk
      -- The server answers without reading the body, and ends the connection.
      Async.sleep 300
      let out ← try recvUntil client "" catch e => pure s!"<{e}>".toUTF8
      -- A lingering server still reads and discards the body after its side ended; a closed
      -- socket would answer with a reset, failing one of these sends.
      let accepted ← try
          client.send chunk
          Async.sleep 100
          client.send chunk
          pure true
        catch _ => pure false
      client.close
      return (text out, accepted)
    discard (stop server)
    return result
  let (out, accepted) := r.getD ("", false)
  check "a response written before the body was read reaches the client"
    (out.startsWith "HTTP/1.1 200 OK" ∧ out.endsWith "early") out
  check "the server reads the rest of the body after its response" accepted

/-- An upgraded connection holds its slot of `maxConnections` until its callback returns. -/
def upgradeHoldsSlot : TestM Unit := do
  let log ← Log.new
  let handler := handlerOf log fun req =>
    if asksUpgrade req then upgradeResponse (counted log echo) else textResponse "plain"
  let r ← Async.block do
    let server ← serveLoopback handler { testConfig with maxConnections := 1 }
    let result ← within 5000 do
      let ws ← connect server
      ws.send (upgradeRequest ++ "ping").toUTF8
      discard (recvUntil ws "\r\n\r\nping")
      let plain ← connect server
      plain.send "GET /plain HTTP/1.1\r\nHost: x\r\nConnection: close\r\n\r\n".toUTF8
      -- A selector, unlike a raced `recv?`, withdraws its read when the timer wins.
      let early ← Selectable.one #[
        .case (plain.recvSelector 65536) (fun _ => pure true),
        .case (← Selector.sleep 300) (fun _ => pure false)]
      ws.close
      let served ← recvUntil plain ""
      plain.close
      return (!early, text served)
    discard (stop server)
    return result
  let (waited, served) := r.getD (false, "")
  check "a second connection waits while the upgraded one holds the only slot" waited
  check "the slot is freed once the callback returns" (served.startsWith "HTTP/1.1 200 OK") served

/-- Shutdown cancels an upgraded connection, and `waitShutdown` returns only after its callback
finished and its slot was freed. -/
def shutdownCancelsUpgrade : TestM Unit := do
  let log ← Log.new
  let finished ← IO.mkRef false
  let handler := handlerOf log fun _ =>
    upgradeResponse (counted log fun stream => do
      try echo stream finally finished.set true)
  let r ← Async.block do
    let server ← serveLoopback handler
    let ws ← connect server
    ws.send (upgradeRequest ++ "ping").toUTF8
    let upgraded ← within 5000 (recvUntil ws "\r\n\r\nping")
    let stopped ← stop server
    let finishedAtStop ← finished.get
    let active ← server.activeConnections.atomically get
    let eof ← within 5000 (recvUntil ws "")
    ws.close
    return (upgraded.isSome, stopped, finishedAtStop, active, eof.map text)
  let (upgraded, stopped, finishedAtStop, active, eof) := r
  check "the connection was upgraded before shutdown" upgraded
  check "waitShutdown returns with an upgraded connection open" stopped
  check "the callback finished before waitShutdown returned" finishedAtStop
  checkEq "no connection is active after waitShutdown" active 0
  checkEq "the client reads the end of the stream after shutdown" eof (some "")

/-- Runs `test`, recording an exception it throws as a failure named `name`. -/
def guarded (name : String) (test : TestM Unit) : TestM Unit :=
  tryCatch test fun e => check name false s!"threw {e}"

/-- Run every HTTP test. -/
def all : TestM Unit := do
  guarded "keepAlive" keepAlive
  guarded "connectionClose" connectionClose
  guarded "informationalWithoutCallback" informationalWithoutCallback
  guarded "upgradeLeftover" upgradeLeftover
  guarded "upgradeClosedDropsLeftover" upgradeClosedDropsLeftover
  guarded "upgradeAfterReadingBody" upgradeAfterReadingBody
  guarded "upgradeHttp10" upgradeHttp10
  guarded "upgradeWithBody Content-Length" <|
    upgradeWithBody "Content-Length" "Content-Length: 3\r\n" "abc"
  guarded "upgradeWithBody chunked" <|
    upgradeWithBody "chunked" "Transfer-Encoding: chunked\r\n" "3\r\nabc\r\n0\r\n\r\n"
  guarded "upgradeWriteFails failed" <| upgradeWriteFails "failed" (hang := false)
  guarded "upgradeWriteFails timed-out" <| upgradeWriteFails "timed-out" (hang := true)
  guarded "onePort" onePort
  guarded "lingeringClose" lingeringClose
  guarded "upgradeHoldsSlot" upgradeHoldsSlot
  guarded "shutdownCancelsUpgrade" shutdownCancelsUpgrade

end LevitateTests.Http
