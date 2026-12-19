# Pure `Wire` library; proofs cover framing, not plist contents

All protocol encoding and decoding (usbmux headers, lockdown length-prefixed
frames, typed requests and responses) lives in a `Leavitate.Wire` library
with no IO, separate from the effectful `Usbmux` and `Lockdown` libraries
that sit on domino and culvert. This keeps the proofs fast to check and free
of FFI. The theorems treat a frame's payload as opaque bytes: round-trips,
independence from how the byte stream is chunked, bounds, and the usbmux
port byte-swap. Mapping messages to and from plists is covered by property
tests and fixtures, not proofs, because plister itself proves no whole-plist
round-trip and duplicating that work here would be the wrong layer.
