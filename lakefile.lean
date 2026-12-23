import Lake
open Lake DSL

package levitate where
  version := v!"0.1.0"
  leanOptions := #[⟨`linter.missingDocs, true⟩]

require plister from git "https://github.com/ausimian/plister.git" @ "3275a3ec10ac1d2e9e97f1355c9f9cbc7651a827"
require domino from git "https://github.com/ausimian/domino.git" @ "cb228a4c0e562a6891db3491434bf3041a62bcff"
require culvert from git "https://github.com/ausimian/culvert.git" @ "83a7873f7a4d4707c6bd79b78e4eaeb936e5ec33"

/-- Pure protocol codecs: framing and messages for usbmux, lockdown, CDTunnel, HTTP/2, XPC and RSD.
No IO; home of the proofs. -/
@[default_target]
lean_lib LevitateWire where
  roots := #[`Levitate.Wire]
  globs := #[.andSubmodules `Levitate.Wire]
  -- Under the module system, the interpreter runs imported definitions only as native code.
  precompileModules := true

/-- Sockets, the usbmuxd client, and connections to device ports tunnelled through it. -/
@[default_target]
lean_lib LevitateUsbmux where
  roots := #[`Levitate.Socket, `Levitate.Usbmux]
  globs := #[.one `Levitate.Socket, .andSubmodules `Levitate.Usbmux]
  -- Not precompiled: with it, elaborating `Levitate.Lockdown` failed to load this library
  -- (`symbol not found` for a culvert function). The suspected cause is that Lake loads this
  -- package's precompiled libraries before its dependencies'. Executables link everything
  -- statically regardless; only `#eval` of this library from another module is affected.

/-- The lockdown client: properties and sessions over a connection. -/
@[default_target]
lean_lib LevitateLockdown where
  roots := #[`Levitate.Lockdown]
  globs := #[.andSubmodules `Levitate.Lockdown]
  -- Not precompiled, for the reason given for `LevitateUsbmux`.

/-- An HTTP/1.1 server with protocol upgrade (WebSocket) support. It depends on no other levitate
library, so it can move to a repository of its own: keep it that way. -/
@[default_target]
lean_lib LevitateHttp where
  roots := #[`Updraft]
  globs := #[.one `Updraft, .one `Updraft.Upgrade, .andSubmodules `Updraft.Server]

/-- The WebSocket protocol: frames, the handshake's key, and the session machine. Pure, with no I/O,
and independent of the HTTP server. -/
@[default_target]
lean_lib LevitateWebSocket where
  roots := #[`Updraft.WebSocket]
  globs := #[.andSubmodules `Updraft.WebSocket]

/-- WebSocket over the HTTP server: the opening handshake, and sessions over upgraded connections.
It joins `LevitateHttp` and `LevitateWebSocket`, which do not depend on each other. -/
@[default_target]
lean_lib LevitateWebSocketServer where
  roots := #[`Updraft.WebSocketServer]
  globs := #[.andSubmodules `Updraft.WebSocketServer]

/-- The command-line tool's parsing and commands, kept apart from `Main` to be tested. -/
@[default_target]
lean_lib LevitateCli where
  roots := #[`Levitate.Cli]
  -- Not precompiled, for the reason given for `LevitateUsbmux`.

/-- The `levitate` command-line tool. -/
@[default_target]
lean_exe levitate where
  root := `Main

/-- A WebSocket echo server, for interoperability tests with other clients. -/
lean_exe «websocket-echo» where
  root := `Interop.EchoServer

lean_lib LevitateTests where
  globs := #[.submodules `LevitateTests]

/-- The test suite, run by `lake test`. -/
@[test_driver]
lean_exe «levitate-tests» where
  root := `LevitateTests.Main
  -- The CLI tests run the built `levitate` binary.
  needs := #[levitate]
