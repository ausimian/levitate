# levitate

A Lean 4 library and command-line tool for talking to iOS devices over usbmuxd and lockdown:
listing attached devices, starting an authenticated session with a pair record, and reading
device properties.

## Layout

- `Levitate.Wire`: pure codecs for usbmux, lockdown, CDTunnel, HTTP/2, XPC and RSD, with proofs
  about framing.
- `Levitate.Socket`: a byte stream that services read and write without knowing what carries it,
  as a record of operations: see [ADR 0006](docs/adr/0006-a-socket-is-a-record.md).
- `Levitate.Usbmux`: the usbmuxd client, connections tunnelled through it, and listeners for
  devices being attached and detached.
- `Levitate.Lockdown`: the lockdown client.
- `levitate`: the command-line tool.
- `Updraft` (library `LevitateHttp`): an HTTP/1.1 server that serves requests and protocol
  upgrades such as WebSocket on one port. It depends on nothing else in levitate, so it can move
  to a repository of its own.
- `Updraft.WebSocket` (library `LevitateWebSocket`): the WebSocket protocol (RFC 6455), pure and
  independent of the HTTP server: the frame codec, SHA-1 and base64 for the opening handshake, and
  the session machine that reassembles messages and runs the closing handshake. Proofs show that
  frames and base64 round-trip and that decoding frames does not depend on how the byte stream is
  chunked; SHA-1 is checked against the standard vectors.
- `Updraft.WebSocketServer` (library `LevitateWebSocketServer`): WebSocket over the HTTP server, the
  opening handshake and sessions over upgraded connections. It joins the two libraries above, which
  do not depend on each other: see [ADR 0005](docs/adr/0005-websocket-server-library-and-close-codes.md).

See [GLOSSARY.md](GLOSSARY.md) for the domain language and [docs/adr](docs/adr) for decisions.

## Command-line tool

```
levitate list [--socket PATH]
levitate info [--udid UDID] [--domain DOMAIN] [--key KEY] [--socket PATH]
levitate listen [--udid UDID] [--socket PATH]
levitate help
```

`list` prints the devices attached by USB. `info` starts a session with the device's pair record
and prints a property: `KEY` in `DOMAIN`, all of `DOMAIN`, or the global domain when neither is
given. Without `--udid`, the only device attached by USB is used. `--socket` names usbmuxd's
socket, `/var/run/usbmuxd` by default.

Results are XML plists on standard output, and errors go to standard error. The exit code is 0 on
success, 1 when the command fails and 2 when the arguments are wrong.

`listen` prints a line as each device is attached or detached by USB, starting with the devices
already attached, until it receives SIGINT or SIGTERM:

```
attached	3	00008101-000000000000001E
detached	3	00008101-000000000000001E
```

The fields are separated by tabs: the event, the attachment ID and the UDID. With `--udid`, only
that device's events are printed, and `listen` waits quietly until it is attached. It exits with 0
on a signal and 1 if usbmuxd closes the connection.

## Listening from Lean

```lean
Usbmux.withListener {} fun l => l.withSubscription fun s => do
  while true do
    match ← s.recv with
    | some (.attached e) => IO.println s!"attached {e.udid}"
    | some (.detached e) => IO.println s!"detached {e.udid}"
    | none => break
```

A subscription starts with an attach event for each device attached now, then receives live
events until `unsubscribe`, or until the listener is closed or usbmuxd ends its stream; `wait`
then gives the reason. Subscribers pull events from their own channel instead of registering
callbacks, so nothing can form a reference cycle with the listener: see
[ADR 0004](docs/adr/0004-subscriptions-are-pull-channels.md).

## Serving HTTP and upgrades

`Updraft.Server.serve` runs the stdlib's `Std.Http.Server.Handler`s unchanged. To upgrade a
connection, a handler returns a `101 Switching Protocols` response carrying an `UpgradeCallback`;
once the `101` head is written, the callback gets the connection as an `UpgradedStream`, a
`Transport` that first yields any bytes the client sent after the request. A generic upgrade, for
a protocol `myproto` the client offers:

```lean
open Std Std.Http

/-- Whether `req` asks to switch to `myproto` (RFC 9110 §7.8). -/
def asksForMyProto (req : Request Body.Stream) : Bool :=
  let headers := req.line.headers
  -- Every line must parse, as it would once combined into one comma-separated field.
  let connections := ((headers.getAll? (.ofString! "connection")).getD #[]).mapM Header.Connection.parse
  connections.any (·.any (·.containsToken "upgrade")) &&
    headers.get? (.ofString! "upgrade") == some (.ofString! "myproto")

let handler := Std.Http.Server.Handler.ofFn fun req => do
  if asksForMyProto req then
    let res ← Response.new
      |>.upgrade (fun stream => speakMyProto stream)
      |>.header! "Upgrade" "myproto" |>.header! "Connection" "Upgrade"
      |>.empty
    return { res with body := Body.Any.ofBody res.body }
  else
    let res ← Response.ok |>.text "hello"
    return { res with body := Body.Any.ofBody res.body }
let server ← Updraft.Server.serve addr handler
```

The callback runs in the connection's cancellation context and holds its connection slot until
it returns. Server shutdown cancels that context but does not interrupt the callback, which must
watch it (for example with `ContextAsync.doneSelector`) and return. The server refuses an upgrade
of an HTTP/1.0 request or of a request with a body with `500`, without calling the callback. The
handler checks the negotiation itself: that the request asked for an upgrade, and offered the
protocol the handler switches to (RFC 9110 §7.8).

The server is a fork of the stdlib's connection loop and accept loop (Lean v4.37.1), changed only
where marked `FORK:`, since the stdlib server answers every 1xx final response with `500` and
always closes the socket when the HTTP exchange ends.

## Serving WebSocket

`Updraft.WebSocketServer.accept` answers a WebSocket upgrade request. It checks the opening
handshake and refuses an invalid one with `400`, or `426` for a version other than 13, closing the
connection without calling the session function. Otherwise it answers with `101`, and the function runs over the
session once the server has written it:

```lean
let handler := Std.Http.Server.Handler.ofFn fun req =>
  Updraft.WebSocketServer.accept req fun session => do
    while true do
      let some msg ← session.receive | break
      session.send msg
```

`receive` returns the next whole message, answers pings, and runs the closing handshake. It returns
`none` once the session has ended: the client closed it, broke the protocol (closed with `1002`,
`1007` for text that is not UTF-8, or `1009` for a message over the limit), or the server is
shutting down (closed with `1001`). When the session function returns, the session is closed with
`1000`, or with `1011` if it throws. A handler can agree on a subprotocol the client offers with
`Options.selectProtocol`. No extension, such as `permessage-deflate`, is agreed on.

A frame that takes longer than `SessionConfig.writeTimeout` to write, 30 seconds by default, ends the
session without a closing handshake: `send` throws and `receive` returns `none`. So a client that
stops reading cannot hold a session, or the server's shutdown, indefinitely.

## Tests

`lake test` runs the suite against fake servers. With a trusted device attached by USB,
`LEVITATE_DEVICE_UDID=auto lake test` also runs it against the device; set the variable to a UDID
to choose one of several. The device tests check the shape of what they read and print none of
it.

The interoperability tests run Python's [`websockets`](https://websockets.readthedocs.io) client
against the echo server in `Interop/EchoServer.lean`:

```
lake build websocket-echo
python3 -m venv .venv && .venv/bin/pip install 'websockets==15.0.1'
.venv/bin/python -m unittest -v Interop/test_websocket.py
```

`Interop/autobahn/run.sh` runs the [Autobahn testsuite](https://github.com/crossbario/autobahn-testsuite)'s
fuzzing client against it in Docker, covering framing, fragmentation, UTF-8 and close codes. CI runs
both.

`Bench/websocket` measures the echo server's throughput, latency, CPU time and memory for a range of
client counts: see [its README](Bench/websocket/README.md).

## Requirements

- Lean `v4.37.1`.
- OpenSSL 3.5 or later, found through `pkg-config` (needed by culvert).

Lake fetches [plister](https://github.com/ausimian/plister),
[domino](https://github.com/ausimian/domino) and [culvert](https://github.com/ausimian/culvert),
pinned to commits in `lakefile.lean`.
