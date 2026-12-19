module

/-!
# Fixed-width integers as bytes

Reading 32-bit integers from little- and big-endian bytes, and the 16-bit byte swap usbmuxd
applies to port numbers. The proofs are checked by the kernel alone: no `bv_decide`, and so no
trust in compiled code.
-/

public section

namespace Leavitate.Wire.Bytes

/-- The integer whose bytes, least significant first, are `b0 b1 b2 b3`. -/
def ofLE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216).toUInt32

/-- The integer whose bytes, most significant first, are `b0 b1 b2 b3`. -/
def ofBE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  ofLE b3 b2 b1 b0

/-- Reading back the little-endian bytes of `x` gives `x`. -/
theorem ofLE_le32 (x : UInt32) :
    ofLE x.toUInt8 (x >>> 8).toUInt8 (x >>> 16).toUInt8 (x >>> 24).toUInt8 = x := by
  apply UInt32.toNat.inj
  have hx := x.toNat_lt
  simp [ofLE, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-- Reading back the big-endian bytes of `x` gives `x`. -/
theorem ofBE_be32 (x : UInt32) :
    ofBE (x >>> 24).toUInt8 (x >>> 16).toUInt8 (x >>> 8).toUInt8 x.toUInt8 = x :=
  ofLE_le32 x

/-- Swap the two bytes of a 16-bit value. -/
def swap16 (x : UInt16) : UInt16 :=
  (x % 256) * 256 + x / 256

/-- `swap16` on the underlying natural number. -/
theorem toNat_swap16 (x : UInt16) :
    (swap16 x).toNat = x.toNat % 256 * 256 + x.toNat / 256 := by
  have hx := x.toNat_lt
  simp only [swap16, UInt16.toNat_add, UInt16.toNat_mul, UInt16.toNat_div, UInt16.toNat_mod,
    UInt16.reduceToNat]
  omega

/-- Swapping twice gives back the original value. -/
theorem swap16_swap16 (x : UInt16) : swap16 (swap16 x) = x := by
  apply UInt16.toNat.inj
  have hx := x.toNat_lt
  rw [toNat_swap16, toNat_swap16]
  omega

end Leavitate.Wire.Bytes
