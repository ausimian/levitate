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

## Requirements

- Lean `v4.37.1`.
- OpenSSL 3.5 or later, found through `pkg-config` (needed by culvert).
- [plister](https://github.com/ausimian/plister), [domino](https://github.com/ausimian/domino)
  and [culvert](https://github.com/ausimian/culvert) checked out next to this repository.
