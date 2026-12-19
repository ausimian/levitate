module

import Leavitate.Lockdown

/-- Run the test suite. -/
public def main (_args : List String) : IO UInt32 := do
  IO.println "leavitate tests: 0 passed, 0 failed"
  return 0
