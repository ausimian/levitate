module

public import Leavitate.Cli
public import LeavitateTests.Harness
public import LeavitateTests.Usbmux
public import LeavitateTests.Listener
public import LeavitateTests.Lockdown

/-!
# CLI tests

Argument parsing; the commands in-process against a fake usbmuxd that answers as lockdown after
`Connect`; and the built `leavitate` binary, run as a child process. The fake never asks for TLS,
so `info` runs in-process with plaintext sessions allowed; the binary refuses them, and runs
`info` only against a real device, in `LeavitateTests.Device`. `listen` runs in-process until
the fake closes the connection, and as the binary until it is sent a signal.
-/

public section

namespace LeavitateTests.Cli

open Std Std.Async Leavitate Leavitate.Cli Leavitate.Wire Plister
open LeavitateTests.Usbmux (withServer result)
open LeavitateTests.Listener (attached message push endScript serveListen)

private def parseError (args : List String) : Option String :=
  match parse args with
  | .error e => some e
  | .ok _ => none

/-- Reading the command line. -/
def parsing : TestM Unit := do
  let parses (args : List String) (expected : Command) :=
    checkEq s!"parse {args}" (parse args).toOption (some expected)
  parses ["help"] .help
  parses ["--help"] .help
  parses ["list"] (.list none)
  parses ["list", "--socket", "/s"] (.list (some "/s"))
  parses ["info"] (.info none none none none)
  parses ["info", "--key", "K"] (.info none none (some "K") none)
  parses ["info", "--domain", "D"] (.info none (some "D") none none)
  parses ["info", "--key", "K", "--socket", "/s", "--udid", "U", "--domain", "D"]
    (.info (some ⟨"U"⟩) (some "D") (some "K") (some "/s"))
  let fails (args : List String) (expected : String) :=
    checkEq s!"parse {args}" (parseError args) (some expected)
  fails [] "no command given"
  fails ["frobnicate"] "unknown command frobnicate"
  fails ["info", "--bogus", "x"] "unknown option --bogus"
  fails ["list", "--udid", "U"] "unknown option --udid"
  fails ["info", "--key"] "--key needs a value"
  fails ["info", "--key", "--domain", "D"] "--key needs a value"
  fails ["info", "--key", "A", "--key", "B"] "--key given more than once"
  parses ["help", "list"] .help
  parses ["list", "--help"] .help
  parses ["info", "--key", "K", "-h"] .help
  parses ["listen"] (.listen none none)
  parses ["listen", "--udid", "U", "--socket", "/s"] (.listen (some ⟨"U"⟩) (some "/s"))
  fails ["listen", "--key", "K"] "unknown option --key"

/-- How the fake device's lockdown answers. -/
abbrev LockdownResponder := Lockdown.Responder

/-- Serve one usbmuxd connection: the usual fake replies, the fake pair record, and, after
`Connect`, lockdown answered by `lockdown`. -/
partial def serveDevice (lockdown : LockdownResponder) (client : Domino.Socket.Client) :
    Async Unit := do
  let stream ← Stream.ofSocket client
  let rec loop : LeavitateM Unit := do
    let (h, payload) ← stream.readFrame Wire.Usbmux.framing
    let p ← liftExcept (Wire.Usbmux.decodeReply h payload)
    match LeavitateTests.Usbmux.messageType p with
    | "Connect" =>
      stream.send (LeavitateTests.Usbmux.frame h.tag (LeavitateTests.Usbmux.result 0))
      LeavitateTests.Lockdown.serveStream stream lockdown
    | "ReadPairRecord" =>
      stream.send (LeavitateTests.Usbmux.frame h.tag
        (.dict #[("PairRecordData", .data (LeavitateTests.Lockdown.bytesOf LeavitateTests.Lockdown.fakeRecord))]))
      loop
    | _ =>
      if let some b := LeavitateTests.Usbmux.goodResponder h p then stream.send b
      loop
  discard loop.run

/-- Settings for running commands in-process against the fake. -/
def fakeConfig : Lockdown.Config :=
  { timeoutMs := 300, allowPlaintextSession := true, usbmux := { timeoutMs := 300 } }

/-- A lockdown that has no value for any key. -/
def noValues : LockdownResponder := fun p =>
  if (p.getAs? (α := String) "Request").toOption == some "GetValue" then
    some (.dict #[("Request", .string "GetValue")])
  else LeavitateTests.Lockdown.goodResponder p

/-- The commands, run in-process. -/
def inProcess : TestM Unit := do
  let o ← withServer (serveDevice Lockdown.goodResponder) fun path =>
    execute ["list", "--socket", path.toString] fakeConfig
  check "list" (o.exitCode == 0 && o.stderr.isEmpty &&
    (o.stdout.splitOn "<string>00000000-0000000000000001</string>").length == 2 &&
    (o.stdout.splitOn "<integer>7</integer>").length == 2) (repr o).pretty
  let o ← withServer (LeavitateTests.Usbmux.serveClient · (fun h p =>
      if LeavitateTests.Usbmux.messageType p == "ListDevices" then
        some (LeavitateTests.Usbmux.frame h.tag (.dict #[("DeviceList", .array #[])]))
      else none)) fun path => execute ["list", "--socket", path.toString] fakeConfig
  check "list with no devices" (o.exitCode == 0 && (o.stdout.splitOn "<array").length == 2 &&
    (o.stdout.splitOn "<dict>").length == 1) (repr o).pretty
  -- A session needs the fake's pair record, so this also shows it came from the given socket.
  let o ← withServer (serveDevice Lockdown.goodResponder) fun path =>
    execute ["info", "--key", "ProductVersion", "--socket", path.toString] fakeConfig
  check "info" (o.exitCode == 0 && o.stderr.isEmpty &&
    (o.stdout.splitOn "<string>18.2</string>").length == 2) (repr o).pretty
  let o ← withServer (serveDevice Lockdown.goodResponder) fun path =>
    execute ["info", "--domain", "com.apple.private", "--socket", path.toString] fakeConfig
  checkEq "info refused by lockdown" o { exitCode := 1, stderr := "leavitate: lockdown: GetProhibited\n" }
  let o ← withServer (serveDevice noValues) fun path =>
    execute ["info", "--key", "Missing", "--socket", path.toString] fakeConfig
  checkEq "info with no value" o
    { exitCode := 1, stderr := "leavitate: the device has no value for Missing\n" }
  let o ← withServer (serveDevice Lockdown.goodResponder) fun path =>
    execute ["info", "--udid", "nope", "--socket", path.toString] fakeConfig
  checkEq "info for a device not attached" o
    { exitCode := 1, stderr := "leavitate: device nope is not attached by USB\n" }
  let o ← withServer (serveDevice Lockdown.goodResponder) fun path =>
    execute ["info", "--socket", path.toString] { fakeConfig with allowPlaintextSession := false }
  checkEq "info refuses a plaintext session" o
    { exitCode := 1, stderr := "leavitate: protocol: unexpected reply: StartSession did not enable TLS\n" }

/-- Run `listen` with `args` in-process against a fake usbmuxd that sends `first`, then `rest`
once the first line is printed, then closes the connection. The outcome, and what was printed. -/
def listenInProcess (args : List String) (first rest : List Plist) : IO (Outcome × String) := do
  let script ← CloseableChannel.new
  push script first
  let printed ← IO.mkRef ""
  let emit (line : String) : IO Unit := do
    if (← printed.modifyGet fun s => (s, s ++ line)).isEmpty then
      push script rest
      endScript script
  try
    let o ← withServer (serveListen (result 0) script) fun path =>
      execute (["listen", "--socket", path.toString] ++ args) fakeConfig emit
    return (o, ← printed.get)
  finally endScript script

/-- `listen`, run in-process. -/
def listening : TestM Unit := do
  let (o, printed) ← listenInProcess [] [attached 7 "a"]
    [attached 8 "b" "Network", attached 9 "c", message "Detached" 7]
  checkEq "listen prints USB devices as they come and go" printed
    "attached\t7\ta\nattached\t9\tc\ndetached\t7\ta\n"
  checkEq "listen fails when usbmuxd closes" o
    { exitCode := 1, stderr := "leavitate: protocol: unexpected end of stream\n" }
  let (_, printed) ← listenInProcess ["--udid", "a"] [attached 9 "c", attached 7 "a"]
    [message "Detached" 9, message "Detached" 7]
  checkEq "listen --udid prints only that device" printed "attached\t7\ta\ndetached\t7\ta\n"

/-- The built `leavitate` binary, which sits beside the test driver. -/
def binaryPath : IO System.FilePath :=
  return (← IO.appPath).parent.getD "." / "leavitate"

/-- Run the built `leavitate` binary. -/
def runBinary (args : List String) : IO IO.Process.Output := do
  IO.Process.output { cmd := (← binaryPath).toString, args := args.toArray }

/-- Run the binary's `listen` with `args`, read its first line, then send it `signal`, such as
`INT`. The first line, the exit code and standard error. A binary that prints nothing is killed
after ten seconds instead of hanging the suite. -/
def listenThenSignal (args : List String) (signal : String) : IO (String × UInt32 × String) := do
  let bin ← binaryPath
  let child ← IO.Process.spawn {
    cmd := bin.toString
    args := ("listen" :: args).toArray
    stdout := .piped
    stderr := .piped }
  let done ← IO.mkRef false
  discard <| IO.asTask do
    IO.sleep 10000
    unless ← done.get do child.kill
  -- Once a line is printed, the binary is listening for signals.
  let line ← child.stdout.getLine
  discard (IO.Process.output { cmd := "kill", args := #[s!"-{signal}", toString child.pid] })
  let stderr ← child.stderr.readToEnd
  let code ← child.wait
  done.set true
  return (line, code, stderr)

/-- The built binary: what goes to standard output and error, and the exit code. -/
def binary : TestM Unit := do
  let o ← runBinary ["help"]
  check "binary help" (o.exitCode == 0 && o.stdout.startsWith "usage:" && o.stderr.isEmpty)
  let o ← runBinary ["info", "--key"]
  check "binary usage error" (o.exitCode == 2 && o.stdout.isEmpty &&
    o.stderr.startsWith "leavitate: --key needs a value\nusage:") o.stderr
  let o ← runBinary ["list", "--socket", "/nonexistent/usbmuxd"]
  check "binary without usbmuxd" (o.exitCode == 1 && o.stdout.isEmpty &&
    o.stderr.startsWith "leavitate: cannot reach usbmuxd at /nonexistent/usbmuxd:") o.stderr
  let o ← withServer (serveDevice Lockdown.goodResponder) fun path =>
    runBinary ["list", "--socket", path.toString]
  check "binary list" (o.exitCode == 0 && o.stderr.isEmpty &&
    (o.stdout.splitOn "<string>00000000-0000000000000001</string>").length == 2) o.stderr
  for signal in ["INT", "TERM"] do
    let script ← CloseableChannel.new
    push script [attached 7 "a"]
    let r ← try
        withServer (serveListen (result 0) script) fun path =>
          listenThenSignal ["--socket", path.toString] signal
      finally endScript script
    checkEq s!"binary listen until SIG{signal}" r ("attached\t7\ta\n", 0, "")

/-- All CLI tests. -/
def all : TestM Unit := do
  parsing
  inProcess
  listening
  binary

end LeavitateTests.Cli
