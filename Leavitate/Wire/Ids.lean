module

public import Leavitate.Wire.Bytes

/-!
# Identifiers

Distinct types for the identifiers that would otherwise all be strings or numbers.
-/

public section

namespace Leavitate

/-- The stable, globally unique identifier of a device. -/
structure UDID where
  /-- The identifier as usbmuxd and lockdown write it. -/
  value : String
  deriving DecidableEq, Hashable, Repr, Inhabited

instance : ToString UDID := ⟨UDID.value⟩

/-- The handle usbmuxd assigns to a device while it is attached. It is not the device's identity
and changes on every re-attach. -/
structure AttachmentId where
  /-- usbmuxd's `DeviceID`. -/
  value : Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A TCP-style port on a device. -/
structure Port where
  /-- The port number. -/
  number : UInt16
  deriving DecidableEq, Repr, Inhabited

namespace Port

/-- The port lockdown listens on. -/
def lockdown : Port := ⟨62078⟩

/-- The port number as usbmuxd's `Connect` expects it: with its two bytes swapped. -/
def toWire (p : Port) : UInt16 := Wire.Bytes.swap16 p.number

/-- The port a byte-swapped `Connect` port number names. -/
def ofWire (n : UInt16) : Port := ⟨Wire.Bytes.swap16 n⟩

/-- Converting to usbmuxd's byte order and back gives the same port. -/
theorem ofWire_toWire (p : Port) : ofWire (toWire p) = p := by
  simp [ofWire, toWire, Wire.Bytes.swap16_swap16]

end Port

end Leavitate
