module

/-!
# Test harness

Named checks that count passes and failures.
-/

public section

namespace LeavitateTests

/-- Pass and failure counts. -/
structure Counts where
  /-- Checks that passed. -/
  passed : Nat := 0
  /-- Names of checks that failed. -/
  failed : Array String := #[]

/-- A test run. -/
abbrev TestM := StateT Counts IO

/-- Record a check. -/
def check (name : String) (ok : Bool) (detail : String := "") : TestM Unit := do
  if ok then modify fun c => { c with passed := c.passed + 1 }
  else
    IO.eprintln s!"FAIL {name}{if detail.isEmpty then "" else s!": {detail}"}"
    modify fun c => { c with failed := c.failed.push name }

/-- Check that two values are equal. -/
def checkEq [BEq α] [Repr α] (name : String) (actual expected : α) : TestM Unit :=
  check name (actual == expected) s!"expected {repr expected}, got {repr actual}"

end LeavitateTests
