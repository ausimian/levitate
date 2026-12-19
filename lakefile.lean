import Lake
open Lake DSL

package leavitate where
  version := v!"0.1.0"
  leanOptions := #[⟨`linter.missingDocs, true⟩]

-- Path dependencies while all four projects are changing together; pinned git dependencies on
-- github.com/ausimian before publishing.
require plister from "../plister"
require domino from "../domino/main"
require culvert from "../culvert/main"

/-- Pure protocol codecs: usbmux and lockdown framing and messages. No IO; home of the proofs. -/
@[default_target]
lean_lib LeavitateWire where
  roots := #[`Leavitate.Wire]
  globs := #[.andSubmodules `Leavitate.Wire]
  -- Under the module system, the interpreter runs imported definitions only as native code.
  precompileModules := true

/-- The usbmuxd client, and connections to device ports tunnelled through it. -/
@[default_target]
lean_lib LeavitateUsbmux where
  roots := #[`Leavitate.Usbmux]
  globs := #[.andSubmodules `Leavitate.Usbmux]
  -- Not precompiled: with it, elaborating `Leavitate.Lockdown` failed to load this library
  -- (`symbol not found` for a culvert function). The suspected cause is that Lake loads this
  -- package's precompiled libraries before its dependencies'. Executables link everything
  -- statically regardless; only `#eval` of this library from another module is affected.

/-- The lockdown client: properties and sessions over a connection. -/
@[default_target]
lean_lib LeavitateLockdown where
  roots := #[`Leavitate.Lockdown]
  globs := #[.andSubmodules `Leavitate.Lockdown]
  -- Not precompiled, for the reason given for `LeavitateUsbmux`.

/-- The command-line tool's parsing and commands, kept apart from `Main` to be tested. -/
@[default_target]
lean_lib LeavitateCli where
  roots := #[`Leavitate.Cli]
  -- Not precompiled, for the reason given for `LeavitateUsbmux`.

/-- The `leavitate` command-line tool. -/
@[default_target]
lean_exe leavitate where
  root := `Main

lean_lib LeavitateTests where
  globs := #[.submodules `LeavitateTests]

/-- The test suite, run by `lake test`. -/
@[test_driver]
lean_exe «leavitate-tests» where
  root := `LeavitateTests.Main
  -- The CLI tests run the built `leavitate` binary.
  needs := #[leavitate]
