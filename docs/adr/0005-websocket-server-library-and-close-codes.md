# The WebSocket server is a library of its own; received close codes are checked

The opening handshake reads `Std.Http` requests and the session runs over
`Updraft.UpgradedStream`, but `LevitateWebSocket` is pure and
`LevitateHttp` must not depend on it (or on anything else) so that it can
move to a repository of its own. So the handshake and the session driver
live in a third library, `LevitateWebSocketServer`
(`Updraft.WebSocketServer`), which depends on both. Everything that can be
pure stays in `LevitateWebSocket`, with the proofs: SHA-1, base64 (with a
round-trip proof), the accept value, and the session machine that decides
what each received frame means. The driver only reads, writes, and waits.

A received close frame's code is checked by `isReceivableCloseCode`, which
is narrower than `isSendableCloseCode`: it accepts the codes the RFC and
the IANA registry assign for endpoints to send (1000-1003, 1007-1014) and
the ranges for libraries and applications (3000-4999), and answers any
other with a `1002` close. The unassigned 1016-2999 would need an extension
to define them, and no extension is agreed on. A close reason that is not
UTF-8 is answered with `1007`. `Session.close` refuses to send a code that
the peer would refuse.
