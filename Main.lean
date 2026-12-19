module

import Leavitate.Cli

/-- Entry point of the `leavitate` command-line tool. -/
public def main (args : List String) : IO UInt32 := do
  let outcome ← try Leavitate.Cli.execute args finally Domino.shutdown
  IO.print outcome.stdout
  IO.eprint outcome.stderr
  return outcome.exitCode
