module

public import Plister
public import Leavitate.Wire.Bytes
public import Leavitate.Wire.Frame
public import Leavitate.Wire.Ids
public import Leavitate.Wire.Error
public import Leavitate.Wire.Plist
public import Leavitate.Wire.Usbmux.Framing
public import Leavitate.Wire.Usbmux.Message
public import Leavitate.Wire.Usbmux.Tracker
public import Leavitate.Wire.Lockdown.Framing
public import Leavitate.Wire.Lockdown.Message

/-!
# Leavitate.Wire

Pure codecs for the usbmux and lockdown protocols: frame encoding and decoding, and the typed
requests and responses carried in those frames. Nothing here performs IO, so this is where the
proofs about framing live.
-/
