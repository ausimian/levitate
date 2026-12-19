# levitate

A Lean 4 library and command-line tool for talking to iOS devices over usbmuxd and lockdown:
listing attached devices, starting an authenticated session with a pair record, and reading
device properties.

## Layout

- `Levitate.Wire`: pure usbmux and lockdown codecs, with proofs about framing.
- `Levitate.Usbmux`: the usbmuxd client, connections tunnelled through it, and listeners for
  devices being attached and detached.
- `Levitate.Lockdown`: the lockdown client.
- `levitate`: the command-line tool.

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

## Tests

`lake test` runs the suite against fake servers. With a trusted device attached by USB,
`LEVITATE_DEVICE_UDID=auto lake test` also runs it against the device; set the variable to a UDID
to choose one of several. The device tests check the shape of what they read and print none of
it.

## Requirements

- Lean `v4.37.1`.
- OpenSSL 3.5 or later, found through `pkg-config` (needed by culvert).

Lake fetches [plister](https://github.com/ausimian/plister),
[domino](https://github.com/ausimian/domino) and [culvert](https://github.com/ausimian/culvert),
pinned to commits in `lakefile.lean`.
