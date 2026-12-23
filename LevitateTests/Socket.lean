module

public import Levitate.Lockdown
public import LevitateTests.Harness
public import LevitateTests.Lockdown

/-!
# Socket conformance tests

What the clients built on a `Socket` rely on, checked for each kind of socket that can be made
without a device: `recv?` and `recvSelector` give a nonempty chunk or the end of the stream, a
selection that loses consumes nothing, and a second `close` does nothing. TLS sockets are tested
against a real device in `LevitateTests.Device`.
-/

public section

namespace LevitateTests.Socket

open Std.Async Levitate Levitate.Lockdown

/-- A socket that records in `broken` each rule its inner socket breaks while a client uses it:
a read gave an empty chunk, or a second `close` threw. -/
def checked (s : Socket) (broken : IO.Ref (Array String)) : Socket where
  recv? n := do
    let r ← s.recv? n
    if r.any (·.isEmpty) then broken.modify (·.push "recv? gave an empty chunk")
    return r
  recvSelector := s.recvSelector
  sendAll := s.sendAll
  shutdown := s.shutdown
  close := do
    s.close
    try s.close catch e => broken.modify (·.push s!"a second close threw: {e}")

/-- Read exactly `n` bytes, or fewer if the stream ends first. -/
private partial def readExactly (s : Socket) (n : Nat) (acc : ByteArray := .empty) :
    Async ByteArray := do
  if acc.size ≥ n then return acc
  match ← s.recv? (n - acc.size).toUInt64 with
  | none => return acc
  | some chunk =>
    if chunk.isEmpty then throw (IO.userError "recv? gave an empty chunk")
    readExactly s n (acc ++ chunk)

/-- The outcome of one check: its name, whether it passed, and a detail if it did not. -/
abbrev Outcome := String × Bool × String

/-- The selector and close rules, over a connected pair. -/
private def rules (a b : Socket) : Async (Array Outcome) := do
  let mut out : Array Outcome := #[]
  -- With nothing to read, the selector loses to a timer.
  let lost ← Selectable.one #[
    .case (b.recvSelector 3) fun _ => pure false,
    .case (← Selector.sleep 25) fun _ => pure true]
  out := out.push ("a selection with nothing to read loses", lost, "")
  -- The selection that lost took nothing: every byte sent afterwards arrives, in order.
  a.send "message!".toUTF8
  let first ← Selectable.one #[.case (b.recvSelector 3) pure]
  let prefixOk := first.any fun c => !c.isEmpty && c.size ≤ 3
  out := out.push ("the selector gives a nonempty chunk within the limit", prefixOk,
    s!"{first.map (·.size)}")
  let rest ← readExactly b (8 - (first.map (·.size)).getD 0)
  out := out.push ("a read after a selection continues the stream",
    (first.getD .empty) ++ rest == "message!".toUTF8, s!"{((first.getD .empty) ++ rest).size} bytes")
  -- The end of the stream is `none` from the selector and from `recv?`.
  a.shutdown
  let eof ← Selectable.one #[.case (b.recvSelector 16) pure]
  out := out.push ("the selector gives none at the end of the stream", eof.isNone, "")
  let eof ← b.recv? 16
  out := out.push ("recv? gives none at the end of the stream", eof.isNone, "")
  -- Closing twice does nothing.
  for (name, s) in [("the sending side", a), ("the receiving side", b)] do
    s.close
    let second ← try s.close; pure none catch e => pure (some (toString e))
    out := out.push (s!"a second close of {name} does nothing", second.isNone, second.getD "")
  return out

private def record : PairRecord :=
  { hostId := "HOST", systemBUID := "BUID", hostCertificate := .empty, hostPrivateKey := .empty,
    deviceCertificate := .empty }

/-- The lockdown client over `client`, against a fake lockdown over `server`. Both are wrapped
by `checked`; gives what the client saw and the rules that were broken. -/
private def lockdown (client server : Socket) :
    Async (Except Error (String × Option String × Option String) × Array String) := do
  let broken ← IO.mkRef #[]
  let client := checked client broken
  let server := checked server broken
  let serve : Async Unit := do
    -- The fake serves until the client closes its side, which ends its stream.
    discard (LevitateTests.Lockdown.serveStream (← Stream.ofSocket server)
      LevitateTests.Lockdown.goodResponder).run
    server.close
  let use : Async (Except Error (String × Option String × Option String)) := do
    try
      (do
        let c ← Client.ofStream { timeoutMs := 1000, allowPlaintextSession := true } ⟨"fake"⟩
          (← Stream.ofSocket client)
        let ty ← c.queryType
        let version := (← c.summary).productVersion
        let s ← c.startSession record
        let inSession := (← s.summary).productVersion
        s.stopSession
        return (ty, version, inSession) : LevitateM _).run
    finally
      client.close
  let (r, ()) ← Async.concurrently use serve
  return (r, ← broken.get)

/-- Check one kind of socket. `pair` makes a connected pair, and is run twice. -/
def conforms (kind : String) (pair : Async (Socket × Socket)) : TestM Unit := do
  -- A socket that breaks a rule can leave a read waiting forever, so the rules have a deadline.
  let outcomes ← (Async.block do
    let (a, b) ← pair
    (withDeadline 5000 "the socket rules" (do a.close; b.close) (transport (rules a b))).run : IO _)
  match outcomes with
  | .error e => check s!"{kind}: the socket rules finish" false (toString e)
  | .ok outcomes =>
    for (name, ok, detail) in outcomes do
      check s!"{kind}: {name}" ok detail
  -- The fake lockdown ends only when it sees the client's close, so this run has a deadline too.
  let ran ← (Async.block do
    let (a, b) ← pair
    (withDeadline 10000 "the lockdown run" (do a.close; b.close) (transport (lockdown a b))).run
      : IO _)
  match ran with
  | .error e => check s!"{kind}: the lockdown run finishes" false (toString e)
  | .ok (r, broken) =>
    checkEq s!"{kind}: the lockdown client runs over it" (r.toOption)
      (some ("com.apple.mobile.lockdown", some "18.2", some "18.2"))
    checkEq s!"{kind}: no socket rule was broken" broken #[]

/-- A connected pair of Unix domain sockets from domino. -/
private def dominoPair : Async (Socket × Socket) := do
  let path : System.FilePath := s!"/tmp/levitate-test-{← IO.rand 0 1000000000}.sock"
  let server ← Domino.Socket.Server.mk
  server.bind path
  server.listen 1
  try
    let c ← Domino.Socket.Client.mk
    let (_, peer) ← Async.concurrently (c.connect path) server.accept
    return (.ofDomino c, .ofDomino peer)
  finally
    server.close
    try IO.FS.removeFile path catch _ => pure ()

/-- A connected pair of TCP sockets from Lean's standard library, on loopback. -/
private def tcpPair : Async (Socket × Socket) := do
  let server ← TCP.Socket.Server.mk
  server.bind (.v4 { addr := ⟨#v[127, 0, 0, 1]⟩, port := 0 })
  server.listen 1
  let c ← TCP.Socket.Client.mk
  let (_, peer) ← Async.concurrently (c.connect (← server.getSockName)) server.accept
  return (.ofTcp c, .ofTcp peer)

/-- All socket tests. -/
def all : TestM Unit := do
  conforms "domino socket" dominoPair
  conforms "TCP socket" tcpPair

end LevitateTests.Socket
