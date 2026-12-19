# leavitate

A Lean 4 library and command-line tool for talking to iOS devices over usbmuxd and lockdown:
listing attached devices, starting an authenticated session with a pair record, and reading
device properties.

## Layout

- `Leavitate.Wire`: pure usbmux and lockdown codecs, with proofs about framing.
- `Leavitate.Usbmux`: the usbmuxd client and connections tunnelled through it.
- `Leavitate.Lockdown`: the lockdown client.
- `leavitate`: the command-line tool.

See [GLOSSARY.md](GLOSSARY.md) for the domain language and [docs/adr](docs/adr) for decisions.

## Command-line tool

```
leavitate list [--socket PATH]
leavitate info [--udid UDID] [--domain DOMAIN] [--key KEY] [--socket PATH]
leavitate help
```

`list` prints the devices attached by USB. `info` starts a session with the device's pair record
and prints a property: `KEY` in `DOMAIN`, all of `DOMAIN`, or the global domain when neither is
given. Without `--udid`, the only device attached by USB is used. `--socket` names usbmuxd's
socket, `/var/run/usbmuxd` by default.

Results are XML plists on standard output, and errors go to standard error. The exit code is 0 on
success, 1 when the command fails and 2 when the arguments are wrong.

## Tests

`lake test` runs the suite against fake servers. With a trusted device attached by USB,
`LEAVITATE_DEVICE_UDID=auto lake test` also runs it against the device; set the variable to a UDID
to choose one of several. The device tests check the shape of what they read and print none of
it.

## Requirements

- Lean `v4.37.1`.
- OpenSSL 3.5 or later, found through `pkg-config` (needed by culvert).
- [plister](https://github.com/ausimian/plister), [domino](https://github.com/ausimian/domino)
  and [culvert](https://github.com/ausimian/culvert) checked out next to this repository.
