module

import Leavitate.Lockdown

/-- Entry point of the `leavitate` command-line tool. -/
public def main (_args : List String) : IO UInt32 := do
  IO.eprintln "usage: leavitate list | info [--udid U] [--domain D] [--key K]"
  IO.eprintln "leavitate: not implemented yet"
  return 2
