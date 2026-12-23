module

import LevitateTests.Harness
import LevitateTests.Wire
import LevitateTests.Usbmux
import LevitateTests.Socket
import LevitateTests.Listener
import LevitateTests.Lockdown
import LevitateTests.Cli
import LevitateTests.Device
import LevitateTests.Http
import LevitateTests.WebSocket
import LevitateTests.WebSocketServer

/-- Run the test suite; exit non-zero if any check fails. -/
public def main (_args : List String) : IO UInt32 := do
  let ((), counts) ← (do
    LevitateTests.Wire.all
    LevitateTests.Usbmux.all
    LevitateTests.Socket.all
    LevitateTests.Listener.all
    LevitateTests.Lockdown.all
    LevitateTests.Cli.all
    LevitateTests.Device.all
    LevitateTests.Http.all
    LevitateTests.WebSocket.all
    LevitateTests.WebSocketServer.all).run {}
  Domino.shutdown
  IO.println s!"levitate tests: {counts.passed} passed, {counts.failed.size} failed"
  return if counts.failed.isEmpty then 0 else 1
