module

import LeavitateTests.Harness
import LeavitateTests.Wire
import LeavitateTests.Usbmux
import LeavitateTests.Listener
import LeavitateTests.Lockdown
import LeavitateTests.Cli
import LeavitateTests.Device

/-- Run the test suite; exit non-zero if any check fails. -/
public def main (_args : List String) : IO UInt32 := do
  let ((), counts) ← (do
    LeavitateTests.Wire.all
    LeavitateTests.Usbmux.all
    LeavitateTests.Listener.all
    LeavitateTests.Lockdown.all
    LeavitateTests.Cli.all
    LeavitateTests.Device.all).run {}
  Domino.shutdown
  IO.println s!"leavitate tests: {counts.passed} passed, {counts.failed.size} failed"
  return if counts.failed.isEmpty then 0 else 1
