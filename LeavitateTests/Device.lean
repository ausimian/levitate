module

public import Leavitate.Lockdown
public import LeavitateTests.Harness
public import LeavitateTests.Usbmux
public import LeavitateTests.Listener
public import LeavitateTests.Cli

/-!
# Device tests

Run only when `LEAVITATE_DEVICE_UDID` names a trusted device attached by USB, or is `auto` to use
the only one attached. Nothing these tests read from the device is printed.
-/

public section

namespace LeavitateTests.Device

open Leavitate Leavitate.Wire LeavitateTests.Usbmux Plister

/-- Tests against the real usbmuxd and the device named by `LEAVITATE_DEVICE_UDID`. -/
def all : TestM Unit := do
  let some udid := (← IO.getEnv "LEAVITATE_DEVICE_UDID") | do
    IO.println "device tests skipped: LEAVITATE_DEVICE_UDID is not set"
  let udid : UDID ← if udid == "auto" then
      match ← runM (do liftExcept (Wire.Usbmux.selectDevice (← Usbmux.listDevices) none)) with
      | .ok d => pure d.udid
      | .error e => do check "select the attached device" false (toString e); return
    else pure ⟨udid⟩
  let r ← runM (Usbmux.listDevices)
  check "device is listed by USB" (r.toOption.any fun ds =>
    ds.any fun d => d.udid == udid && d.connectionType == .usb) (toString (errOf r))
  let r ← runM (Usbmux.readPairRecord udid)
  check "pair record has a HostID" (r.toOption.any fun bytes =>
    (decode bytes).toOption.any fun p => (p.getAs? (α := String) "HostID").toOption.isSome)
    (toString (errOf r))
  let r ← runM (Usbmux.readPairRecord ⟨"00000000-0000000000000000"⟩)
  checkEq "unpaired device" (errOf r)
    (some "device 00000000-0000000000000000 has not trusted this computer: no pair record")
  let r ← runM (Usbmux.withClient {} (·.readBUID))
  check "BUID" (r.toOption.any (!·.isEmpty)) (toString (errOf r))
  let r ← runM do
    let (_, conn) ← Usbmux.connect (some udid) Port.lockdown
    try
      conn.stream.send (← liftExcept (Lockdown.Request.queryType.encode "leavitate-test"))
      let ((), payload) ← conn.stream.readFrame Lockdown.framing
      liftExcept (Lockdown.decodeQueryType (← liftExcept (Lockdown.decodeReply .queryType payload)))
    finally conn.close
  checkEq "lockdown answers QueryType through usbmuxd" r.toOption (some "com.apple.mobile.lockdown")
  let r ← runM do
    let c ← Lockdown.Client.connect (some udid)
    try
      tryCatch (do discard (c.getValue (some "com.apple.disk_usage") (some "TotalDiskCapacity")); pure none)
        (fun e => pure (some (toString e)))
    finally c.close
  checkEq "disk usage needs a session" r.toOption (some (some "lockdown: GetProhibited"))
  let r ← runM (Lockdown.withSession (udid := some udid) fun s => do
    let summary ← s.summary
    let capacity ← s.getValue (some "com.apple.disk_usage") (some "TotalDiskCapacity")
    return (summary.productVersion.isSome, summary.uniqueDeviceId == some udid.value,
      capacity.any fun | .int n => n > 0 | _ => false))
  checkEq "TLS session reads protected values" r.toOption (some (true, true, true))
  if r.toOption.isNone then IO.eprintln s!"   {errOf r}"
  let r ← runM do
    let record ← PairRecordSource.usbmuxd.load udid
    let c ← Lockdown.Client.connect (some udid)
    let pinned ← tryCatch (do discard (c.startSession { record with deviceCertificate := record.hostCertificate }); pure none)
      (fun e => pure (some (toString e)))
    let after ← tryCatch (do discard c.queryType; pure none) (fun e => pure (some (toString e)))
    c.close
    return (pinned.isSome, after)
  checkEq "wrong pinned certificate fails the handshake and closes" (r.toOption.map (·.1)) (some true)
  check "client is retired after the failed handshake"
    (r.toOption.any fun (_, after) => after.any (·.startsWith "invalid state:")) (toString (r.toOption.map (·.2)))
  let r ← runM do
    let record ← PairRecordSource.usbmuxd.load udid
    let c ← Lockdown.Client.connect (some udid)
    let wrongHost ← tryCatch (do discard (c.startSession { record with hostId := "00000000-0000-0000-0000-000000000000" }); pure none)
      (fun e => pure (some (toString e)))
    let after ← c.queryType
    c.close
    return (wrongHost, after)
  checkEq "unknown host is refused and the client stays usable" r.toOption
    (some (some "lockdown: InvalidHostID", "com.apple.mobile.lockdown"))
  if r.toOption.isNone then IO.eprintln s!"   {errOf r}"
  let r ← runM (Usbmux.withListener {} fun l => l.withSubscription fun s => do
    -- The device's attach comes in the snapshot, among any other devices'.
    let mut found := false
    for _ in [0:16] do
      match ← LeavitateTests.Listener.next s with
      | some e =>
        if e.endsWith s!" {udid.value}" && e.startsWith "attached " then
          found := true
          break
      | none => break
    return found)
  checkEq "listener reports the device attached" r.toOption (some true)
  if r.toOption.isNone then IO.eprintln s!"   {errOf r}"
  let r ← runM (Usbmux.connect (some udid) ⟨1⟩)
  checkEq "closed port is refused" (errOf r) (some "usbmuxd: Leavitate.UsbmuxResult.connectionRefused")
  -- The binary's output is the device's data: check its shape, never print it.
  let o ← LeavitateTests.Cli.runBinary ["list"]
  check "binary lists the device" (o.exitCode == 0 && o.stderr.isEmpty &&
    (o.stdout.splitOn s!"<string>{udid.value}</string>").length == 2) o.stderr
  let (line, code, stderr) ← LeavitateTests.Cli.listenThenSignal ["--udid", udid.value] "INT"
  check "binary listen prints the device, then stops on SIGINT" (line.startsWith "attached\t" &&
    line.endsWith s!"\t{udid.value}\n" && code == 0 && stderr.isEmpty) stderr
  let o ← LeavitateTests.Cli.runBinary ["info", "--udid", udid.value, "--key", "ProductVersion"]
  check "binary reads a property in a TLS session" (o.exitCode == 0 && o.stderr.isEmpty &&
    (o.stdout.splitOn "<string>").length == 2 && o.stdout.endsWith "</plist>\n") o.stderr
  let o ← LeavitateTests.Cli.runBinary
    ["info", "--udid", udid.value, "--domain", "com.apple.disk_usage", "--key", "TotalDiskCapacity"]
  check "binary reads a session-only property" (o.exitCode == 0 &&
    (o.stdout.splitOn "<integer>").length == 2) o.stderr
  let o ← LeavitateTests.Cli.runBinary ["info", "--udid", udid.value, "--key", "NoSuchKeyAtAll"]
  checkEq "binary reports a missing key" (o.exitCode, o.stdout.isEmpty, o.stderr)
    (1, true, "leavitate: lockdown: MissingValue\n")
  -- Whole domains carry dates, data and nested values: the printed XML must read back.
  let readsBack (o : IO.Process.Output) (key : String) : Bool :=
    o.exitCode == 0 && o.stderr.isEmpty &&
      (decode o.stdout.toUTF8).toOption.any fun p => (p.getAs? (α := Plist) key).toOption.isSome
  let o ← LeavitateTests.Cli.runBinary ["info", "--udid", udid.value]
  check "binary prints the global domain as a plist that reads back"
    (readsBack o "ProductVersion") o.stderr
  let o ← LeavitateTests.Cli.runBinary ["info", "--udid", udid.value, "--domain", "com.apple.disk_usage"]
  check "binary prints a session-only domain as a plist that reads back"
    (readsBack o "TotalDiskCapacity") o.stderr

end LeavitateTests.Device
