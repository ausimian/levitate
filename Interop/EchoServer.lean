module

import Updraft
import Updraft.WebSocketServer

/-!
# WebSocket echo server

Echoes every message back, for interoperability tests with other WebSocket clients, and for the
benchmark in `Bench/websocket`. It serves on `127.0.0.1` at the port given as its first argument, or
an ephemeral one, prints `listening on <port>`, and shuts down once its standard input ends, closing
open sessions with `1001`. A second argument sets how many connections it serves at once, instead of
the HTTP server's default; `0` means no limit.

On `/close`, it echoes one message, then closes the session itself with `1000` and the reason
`bye`. It agrees on the subprotocol `echo` when a client offers it.
-/

open Std Std.Async Std.Http Updraft Updraft.WebSocketServer

/-- Echoes messages until the session ends. -/
partial def echo (session : Session) : ContextAsync Unit := do
  if let some msg ← session.receive then
    session.send msg
    echo session

/-- Echoes one message, then closes the session. -/
def echoOnceThenClose (session : Session) : ContextAsync Unit := do
  if let some msg ← session.receive then
    session.send msg
    session.close Updraft.WebSocket.CloseCode.normal "bye"

/-- Accepts WebSocket upgrades on every path. -/
def handler : Std.Http.Server.StatelessHandler :=
  Std.Http.Server.Handler.ofFns fun req =>
    let onSession := if toString req.line.uri == "/close" then echoOnceThenClose else echo
    accept req onSession { selectProtocol := fun offered => offered.find? (· == "echo") }

/-- Reads standard input until it ends. -/
partial def waitForEof (stdin : IO.FS.Stream) : IO Unit := do
  unless (← stdin.getLine).isEmpty do
    waitForEof stdin

/-- Serves until standard input ends. -/
public def main (args : List String) : IO UInt32 := do
  let port := (args[0]? >>= String.toNat?).getD 0
  let config : Std.Http.Config := match args[1]? >>= String.toNat? with
    | some maxConnections => { maxConnections }
    | none => {}
  let server ← Async.block <|
    Updraft.Server.serve (.v4 ⟨.ofParts 127 0 0 1, port.toUInt16⟩) handler config
  let some addr := server.localAddr | throw (.userError "the server has no address")
  let stdout ← IO.getStdout
  stdout.putStrLn s!"listening on {addr.port}"
  stdout.flush
  waitForEof (← IO.getStdin)
  Async.block server.shutdownAndWait
  return 0
