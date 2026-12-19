module

public import Leavitate.Lockdown
public import LeavitateTests.Harness
public import LeavitateTests.Usbmux

/-!
# Lockdown client tests

Pair records, and the client against a fake lockdown that never asks for TLS. TLS sessions are
tested against a real device in `LeavitateTests.Device`.
-/

public section

namespace LeavitateTests.Lockdown

open Std.Async Leavitate Leavitate.Lockdown Leavitate.Wire Plister LeavitateTests.Usbmux

/-- A pair record plist with made-up contents. -/
def fakeRecord : Plist := .dict #[
  ("HostID", .string "HOST"), ("SystemBUID", .string "BUID"),
  ("HostCertificate", .data "host-cert".toUTF8), ("HostPrivateKey", .data "secret-key".toUTF8),
  ("DeviceCertificate", .data "device-cert".toUTF8), ("EscrowBag", .data "bag".toUTF8)]

/-- A plist in binary form. -/
def bytesOf (p : Plist) : ByteArray :=
  (encodeBinary p).toOption.getD .empty

/-- Pair records. -/
def pairRecords : TestM Unit := do
  match PairRecord.ofBytes (bytesOf fakeRecord) with
  | .error e => check "parse pair record" false (toString e)
  | .ok r =>
    checkEq "pair record fields" (r.hostId, r.systemBUID, r.hostPrivateKey.size) ("HOST", "BUID", 10)
    let shown := toString (repr r)
    check "repr hides the private key" (!(shown.contains "secret") && (shown.splitOn "<redacted>").length == 2) shown
  check "pair record without a host" ((PairRecord.ofBytes (bytesOf (.dict #[]))).toOption.isNone)
  let dir : System.FilePath := s!"/tmp/leavitate-test-{← IO.rand 0 1000000000}"
  IO.FS.createDirAll dir
  try
    IO.FS.writeBinFile (dir / "0000-0001.plist") (bytesOf fakeRecord)
    let r ← runM ((PairRecordSource.directory dir).load ⟨"0000-0001"⟩)
    checkEq "pair record from a directory" (r.toOption.map (·.hostId)) (some "HOST")
    let r ← runM ((PairRecordSource.file (dir / "0000-0001.plist")).load ⟨"ignored"⟩)
    checkEq "pair record from a file" (r.toOption.map (·.systemBUID)) (some "BUID")
    let r ← runM ((PairRecordSource.directory dir).load ⟨"missing"⟩)
    checkEq "missing pair record file" (errOf r)
      (some "device missing has not trusted this computer: no pair record")
    let r ← runM ((PairRecordSource.directory dir).load ⟨"../0000-0001"⟩)
    check "UDID with a path separator" ((errOf r).any (·.startsWith "invalid argument:"))
  finally
    IO.FS.removeDirAll dir

/-- How the fake lockdown answers a request: the reply plist, or `none` to stay silent. -/
abbrev Responder := Plist → Option Plist

private def reply (req : Plist) (fields : Array (String × Plist)) : Plist :=
  .dict (#[("Request", (req.getAs? (α := Plist) "Request").toOption.getD (.string "?"))] ++ fields)

/-- Answer lockdown requests on `stream` with `respond` until it closes. -/
partial def serveStream (stream : Stream) (respond : Responder) : LeavitateM Unit := do
  let rec loop : LeavitateM Unit := do
    let ((), payload) ← stream.readFrame Lockdown.framing
    let p ← liftExcept (Wire.ofBytes payload)
    if let some r := respond p then
      let body ← liftExcept (toXml r)
      stream.send (← liftExcept ((Lockdown.framing.encode () body).mapError fun e => Error.protocol (.frame e)))
    loop
  loop

private def serve (client : Domino.Socket.Client) (respond : Responder) : Async Unit := do
  discard (serveStream (← Stream.ofSocket client) respond).run

/-- Run `f` with a client connected to a fake lockdown that answers with `respond`. -/
def withFake (respond : Responder) (f : Client .plain → LeavitateM α) : IO (Except Error α) := do
  let path : System.FilePath := s!"/tmp/leavitate-test-{← IO.rand 0 1000000000}.sock"
  let server ← Domino.Socket.Server.mk
  server.bind path
  server.listen 1
  try
    runM do
      let socket ← Domino.Socket.Client.mk
      let (_, peer) ← transport (Async.concurrently (socket.connect path) server.accept)
      transport (background (t := AsyncTask) (serve peer respond))
      let conn : Usbmux.Connection := { socket, stream := ← Stream.ofSocket socket }
      f (← Client.ofConnection { timeoutMs := 300, allowPlaintextSession := true } ⟨"fake"⟩ conn)
  finally
    server.close

private def requestName (p : Plist) : String :=
  (p.getAs? (α := String) "Request").toOption.getD ""

/-- A fake lockdown whose sessions never use TLS. -/
def goodResponder : Responder := fun p =>
  match requestName p with
  | "QueryType" => some (reply p #[("Type", .string "com.apple.mobile.lockdown")])
  | "GetValue" =>
    match (p.getAs? (α := String) "Domain").toOption with
    | some "com.apple.private" => some (reply p #[("Error", .string "GetProhibited")])
    | _ => some (reply p #[("Value", .dict #[("ProductVersion", .string "18.2")])])
  | "StartSession" =>
    if (p.getAs? (α := String) "HostID").toOption == some "HOST" then
      some (reply p #[("SessionID", .string "S1"), ("EnableSessionSSL", .bool false)])
    else some (reply p #[("Error", .string "InvalidHostID")])
  | "StopSession" => some (reply p #[])
  | _ => some (reply p #[("Error", .string "UnknownRequest")])

private def record : PairRecord :=
  { hostId := "HOST", systemBUID := "BUID", hostCertificate := "host-cert".toUTF8,
    hostPrivateKey := "secret-key".toUTF8, deviceCertificate := "device-cert".toUTF8 }

/-- The client against a fake lockdown. -/
def client : TestM Unit := do
  let r ← withFake goodResponder fun c => c.queryType
  checkEq "query type" r.toOption (some "com.apple.mobile.lockdown")
  let r ← withFake goodResponder fun c => do
    let first ← tryCatch (do discard (c.getValue (some "com.apple.private")); pure none)
      (fun e => pure (some (toString e)))
    return (first, (← c.summary).productVersion)
  checkEq "lockdown error leaves the client usable" r.toOption
    (some (some "lockdown: GetProhibited", some "18.2"))
  let r ← withFake goodResponder fun c => do
    let s ← c.startSession record
    let v := (← s.summary).productVersion
    let stale ← tryCatch (do discard c.queryType; pure none) (fun e => pure (some (toString e)))
    s.stopSession
    let after ← tryCatch (do discard s.queryType; pure none) (fun e => pure (some (toString e)))
    return (s.sessionId, v, stale, after)
  checkEq "session lifecycle" r.toOption (some ("S1", some "18.2",
    some "invalid state: lockdown client used after startSession",
    some "invalid state: lockdown client used after close"))
  let r ← withFake goodResponder fun c => c.startSession { record with hostId := "OTHER" }
  checkEq "unknown host" (errOf r) (some "lockdown: InvalidHostID")
  let r ← withFake goodResponder fun c => do
    let strict := { c with config := { c.config with allowPlaintextSession := false } }
    let s ← tryCatch (do discard (strict.startSession record); pure none)
      (fun e => pure (some (toString e)))
    let after ← tryCatch (do discard c.queryType; pure none) (fun e => pure (some (toString e)))
    return (s, after.isSome)
  checkEq "plaintext session refused by default" r.toOption
    (some (some "protocol: unexpected reply: StartSession did not enable TLS", true))
  let r ← withFake (fun _ => none) fun c => c.queryType
  checkEq "silent lockdown times out" (errOf r) (some "timed out: lockdown QueryType")
  let r ← withFake (fun _ => some (.dict #[("Request", .string "GetValue")])) fun c =>
    do
      let first ← tryCatch (do discard c.queryType; pure none) (fun e => pure (some (toString e)))
      let second ← tryCatch (do discard c.queryType; pure none) (fun e => pure (some (toString e)))
      return (first, second)
  checkEq "reply to another request retires the client" r.toOption
    (some (some "protocol: unexpected reply: GetValue in reply to QueryType",
           some "invalid state: lockdown client used after a failed request"))

/-- All lockdown tests. -/
def all : TestM Unit := do
  pairRecords
  client

end LeavitateTests.Lockdown

/-! Session-only operations need a session: this does not typecheck. -/

/--
error: Application type mismatch: The argument
  c
has type
  Leavitate.Lockdown.Client Leavitate.Lockdown.SessionState.plain
but is expected to have type
  Leavitate.Lockdown.Client Leavitate.Lockdown.SessionState.session
in the application
  c.stopSession
-/
#guard_msgs in
example (c : Leavitate.Lockdown.Client .plain) : Leavitate.LeavitateM Unit :=
  Leavitate.Lockdown.Client.stopSession c
