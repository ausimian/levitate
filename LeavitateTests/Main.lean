module

import LeavitateTests.Harness
import LeavitateTests.Wire

/-- Run the test suite; exit non-zero if any check fails. -/
public def main (_args : List String) : IO UInt32 := do
  let ((), counts) ← LeavitateTests.Wire.all.run {}
  IO.println s!"leavitate tests: {counts.passed} passed, {counts.failed.size} failed"
  return if counts.failed.isEmpty then 0 else 1
