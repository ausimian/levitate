module

public import Plister
public import Leavitate.Wire.Bytes
public import Leavitate.Wire.Frame

/-!
# Leavitate.Wire

Pure codecs for the usbmux and lockdown protocols: frame encoding and decoding, and the typed
requests and responses carried in those frames. Nothing here performs IO, so this is where the
proofs about framing live.
-/
