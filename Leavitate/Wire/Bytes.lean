module

public import Std.Tactic.BVDecide

/-!
# Fixed-width integers as bytes

Little- and big-endian 32-bit integers and the 16-bit byte swap usbmuxd applies to port numbers.
-/

public section

namespace Leavitate.Wire.Bytes

/-- The four bytes of `x`, least significant first. -/
def le32 (x : UInt32) : Array UInt8 :=
  #[x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]

/-- The four bytes of `x`, most significant first. -/
def be32 (x : UInt32) : Array UInt8 :=
  #[(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

/-- The integer whose bytes, least significant first, are `b0 b1 b2 b3`. -/
def ofLE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)

/-- The integer whose bytes, most significant first, are `b0 b1 b2 b3`. -/
def ofBE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  ofLE b3 b2 b1 b0

/-- Reading back the little-endian bytes of `x` gives `x`. -/
theorem ofLE_le32 (x : UInt32) :
    ofLE x.toUInt8 (x >>> 8).toUInt8 (x >>> 16).toUInt8 (x >>> 24).toUInt8 = x := by
  simp only [ofLE]
  bv_decide

/-- Reading back the big-endian bytes of `x` gives `x`. -/
theorem ofBE_be32 (x : UInt32) :
    ofBE (x >>> 24).toUInt8 (x >>> 16).toUInt8 (x >>> 8).toUInt8 x.toUInt8 = x := by
  simp only [ofBE]
  exact ofLE_le32 x

/-- Swap the two bytes of a 16-bit value. -/
def swap16 (x : UInt16) : UInt16 :=
  (x <<< 8) ||| (x >>> 8)

/-- Swapping twice gives back the original value. -/
theorem swap16_swap16 (x : UInt16) : swap16 (swap16 x) = x := by
  simp only [swap16]
  bv_decide

end Leavitate.Wire.Bytes
