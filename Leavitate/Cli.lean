module

public import Leavitate.Lockdown

/-!
# Leavitate.Cli

The `leavitate` command-line tool, as a library so it can be tested in-process. `parse` reads the
arguments and `execute` runs them, returning what to print and the exit code. Results go to
standard output as XML plists; errors go to standard error. The exit code is 0 on success, 1 when
the command fails and 2 when the arguments are wrong.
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
  deriving Repr, BEq

/-- How to use the tool. -/
def usage : String := String.join <| [
  "usage: leavitate list [--socket PATH]",
  "       leavitate info [--udid UDID] [--domain DOMAIN] [--key KEY] [--socket PATH]",
  "       leavitate help",
  "",
  "list   print the devices attached by USB",
  "info   print a property read in a session: KEY in DOMAIN, all of DOMAIN, or the global domain",
  "",
  "--udid    the device to use; defaults to the only device attached by USB",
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

/-- Run a command. `config` sets how to reach usbmuxd and lockdown; a `--socket` option
overrides its usbmuxd socket. -/
def run (cmd : Command) (config : Lockdown.Config := {}) : IO Outcome := do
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

/-- Read the command line and run it. -/
def execute (args : List String) (config : Lockdown.Config := {}) : IO Outcome :=
  match parse args with
  | .ok cmd => run cmd config
  | .error message => pure (usageError message)

end Leavitate.Cli
