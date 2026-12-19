module

public import Leavitate.Lockdown
public import Std.Async.Signal

/-!
# Leavitate.Cli

The `leavitate` command-line tool, as a library so it can be tested in-process. `parse` reads the
arguments and `execute` runs them, returning what to print and the exit code. Results go to
standard output as XML plists; errors go to standard error. The exit code is 0 on success, 1 when
the command fails and 2 when the arguments are wrong. `listen` prints its events as they arrive,
through an `emit` function, one tab-separated line per event.
-/

public section

namespace Leavitate.Cli

open Plister Leavitate.Wire Leavitate.Wire.Usbmux

/-- A command and its options. -/
inductive Command where
  /-- Print usage. -/
  | help
  /-- List the devices attached by USB. -/
  | list (socket : Option System.FilePath)
  /-- Read a property from a device in a session: `key` within `domain`, the whole of
  `domain`, or the global domain. -/
  | info (udid : Option UDID) (domain key : Option String) (socket : Option System.FilePath)
  /-- Print devices being attached and detached by USB, only the one with `udid` if given,
  until interrupted. -/
  | listen (udid : Option UDID) (socket : Option System.FilePath)
  deriving Repr, BEq

/-- How to use the tool. -/
def usage : String := String.join <| [
  "usage: leavitate list [--socket PATH]",
  "       leavitate info [--udid UDID] [--domain DOMAIN] [--key KEY] [--socket PATH]",
  "       leavitate listen [--udid UDID] [--socket PATH]",
  "       leavitate help",
  "",
  "list    print the devices attached by USB",
  "info    print a property read in a session: KEY in DOMAIN, all of DOMAIN, or the global domain",
  "listen  print a line as each device is attached or detached by USB, until interrupted:",
  "        attached or detached, the attachment ID and the UDID, separated by tabs",
  "",
  "--udid    the device to use; defaults to the only device attached by USB.",
  "          With listen, only that device's events are printed",
  "--socket  usbmuxd's socket; defaults to /var/run/usbmuxd"].map (· ++ "\n")

/-- The options given after a command, by flag. -/
private abbrev Options := List (String × String)

/-- Read `--flag value` pairs, allowing only the flags in `allowed`, each at most once. -/
private def parseOptions (allowed : List String) : List String → Options → Except String Options
  | [], opts => .ok opts
  | [flag], _ =>
    if allowed.contains flag then .error s!"{flag} needs a value" else .error s!"unknown option {flag}"
  | flag :: value :: rest, opts =>
    if !allowed.contains flag then .error s!"unknown option {flag}"
    else if value.startsWith "--" then .error s!"{flag} needs a value"
    else if (opts.lookup flag).isSome then .error s!"{flag} given more than once"
    else parseOptions allowed rest (opts ++ [(flag, value)])

/-- Read the command line. `help`, or `--help` or `-h` anywhere, asks for usage. -/
def parse : List String → Except String Command
  | [] => .error "no command given"
  | "help" :: _ => .ok .help
  | args@(_ :: _) =>
    if args.contains "--help" || args.contains "-h" then .ok .help else parseCommand args
where
  /-- Read a command and its options. -/
  parseCommand : List String → Except String Command
  | [] => .error "no command given"
  | "list" :: args => do
    let opts ← parseOptions ["--socket"] args []
    return .list ((opts.lookup "--socket").map System.FilePath.mk)
  | "info" :: args => do
    let opts ← parseOptions ["--udid", "--domain", "--key", "--socket"] args []
    return .info ((opts.lookup "--udid").map UDID.mk) (opts.lookup "--domain") (opts.lookup "--key")
      ((opts.lookup "--socket").map System.FilePath.mk)
  | "listen" :: args => do
    let opts ← parseOptions ["--udid", "--socket"] args []
    return .listen ((opts.lookup "--udid").map UDID.mk) ((opts.lookup "--socket").map System.FilePath.mk)
  | cmd :: _ => .error s!"unknown command {cmd}"

/-- What running a command produced. -/
structure Outcome where
  /-- The process exit code. -/
  exitCode : UInt32
  /-- What to print on standard output. -/
  stdout : String := ""
  /-- What to print on standard error. -/
  stderr : String := ""
  deriving Repr, BEq

/-- The outcome of a command that failed. -/
def failure (message : String) : Outcome :=
  { exitCode := 1, stderr := s!"leavitate: {message}\n" }

/-- The outcome of arguments that could not be read. -/
def usageError (message : String) : Outcome :=
  { exitCode := 2, stderr := s!"leavitate: {message}\n{usage}" }

/-- The outcome of a command that printed `p`. -/
private def printed (p : Plist) : Outcome :=
  match encodeXml p with
  | .ok xml => { exitCode := 0, stdout := if xml.endsWith "\n" then xml else xml ++ "\n" }
  | .error e => failure s!"cannot print the result: {e}"

/-- `config` with usbmuxd reached through `socket`, if given. -/
private def withSocket (config : Lockdown.Config) : Option System.FilePath → Lockdown.Config
  | some path => { config with usbmux := { config.usbmux with socketPath := path } }
  | none => config

/-- The devices attached by USB, as a plist. -/
def listPlist (devices : Array Wire.Usbmux.DeviceEntry) : Plist :=
  .array <| (devices.filter (·.connectionType == .usb)).map fun d =>
    .dict #[("DeviceID", .int d.attachmentId.value), ("UDID", .string d.udid.value)]

/-- What was asked for, for messages. -/
private def describe (domain key : Option String) : String :=
  match domain, key with
  | some d, some k => s!"{k} in {d}"
  | none, some k => k
  | some d, none => s!"domain {d}"
  | none, none => "the global domain"

/-- The line `listen` prints for an event: only for devices attached by USB, and only for the one
with `udid` if given. -/
def eventLine (udid : Option UDID) (event : Wire.Usbmux.DeviceEvent) : Option String :=
  let e := event.entry
  if e.connectionType != .usb || udid.any (· != e.udid) then none
  else
    let kind := match event with
      | .attached _ => "attached"
      | .detached _ => "detached"
    some s!"{kind}\t{e.attachmentId.value}\t{e.udid.value}\n"

/-- Emit the line for each event until the subscription ends. -/
private partial def printEvents (s : Usbmux.Subscription) (udid : Option UDID)
    (emit : String → IO Unit) : Std.Async.Async Unit := do
  if let some event ← s.recv then
    if let some line := eventLine udid event then emit line
    printEvents s udid emit

/-- Print device events until SIGINT or SIGTERM, which close the listener and succeed, or until
usbmuxd's stream ends, which fails. -/
private def listen (udid : Option UDID) (config : Usbmux.Config) (emit : String → IO Unit) :
    LeavitateM Outcome := do
  -- Listen for the signals before anything is printed: until then, they would end the process.
  let waiters : List Std.Async.Signal.Waiter ←
    [Std.Async.Signal.sigint, .sigterm].mapM (Std.Async.Signal.Waiter.mk · false)
  try
    let signals : List (Std.Async.AsyncTask Int) ← waiters.mapM fun w => w.wait
    Usbmux.withListener config fun l => do
      for signal in signals do
        IO.chainTask signal fun (r : Except IO.Error Int) =>
          if r matches .ok _ then l.close else pure ()
      l.withSubscription fun s => printEvents s udid emit
      l.wait
      return { exitCode := 0 }
  finally
    for w in waiters do Std.Async.Signal.Waiter.stop w

/-- Print `s` on standard output at once. -/
def printNow (s : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStr s
  out.flush

/-- Run a command. `config` sets how to reach usbmuxd and lockdown; a `--socket` option
overrides its usbmuxd socket. `listen` prints through `emit` as it goes. -/
def run (cmd : Command) (config : Lockdown.Config := {}) (emit : String → IO Unit := printNow) :
    IO Outcome := do
  let attempt (x : LeavitateM Outcome) : IO Outcome := do
    try
      match ← Std.Async.Async.block x.run with
      | .ok o => pure o
      | .error e => pure (failure (toString e))
    catch e => pure (failure (toString e))
  match cmd with
  | .help => return { exitCode := 0, stdout := usage }
  | .list socket =>
    attempt do
      return printed (listPlist (← Usbmux.listDevices (withSocket config socket).usbmux))
  | .info udid domain key socket =>
    attempt do
      let config := withSocket config socket
      match ← Lockdown.withSession (udid := udid) (config := config) (·.getValue domain key) with
      | some v => return printed v
      | none => return failure s!"the device has no value for {describe domain key}"
  | .listen udid socket => attempt (listen udid (withSocket config socket).usbmux emit)

/-- Read the command line and run it. -/
def execute (args : List String) (config : Lockdown.Config := {})
    (emit : String → IO Unit := printNow) : IO Outcome :=
  match parse args with
  | .ok cmd => run cmd config emit
  | .error message => pure (usageError message)

end Leavitate.Cli
