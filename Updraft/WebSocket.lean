module

public import Updraft.WebSocket.Frame

/-!
# WebSocket

The WebSocket protocol (RFC 6455), pure and with no I/O. It does not depend on the HTTP server:
code that speaks it reads and writes any transport, such as an `UpgradedStream`.
-/
