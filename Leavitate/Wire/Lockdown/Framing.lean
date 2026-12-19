module

public import Leavitate.Wire.Bytes
public import Leavitate.Wire.Frame

/-!
# Lockdown framing

Lockdown messages are plists, each preceded by its length as a big-endian 32-bit integer.
-/

public section

namespace Leavitate.Wire.Lockdown

open Leavitate.Wire.Bytes

/-- The longest lockdown payload leavitate accepts: 8 MiB. -/
def maxPayload : Nat := 8 * 1024 * 1024

/-- The header for a payload of `n` bytes. -/
def header (_ : Unit) (n : Nat) : ByteArray :=
  let t := n.toUInt32
  ⟨#[(t >>> 24).toUInt8, (t >>> 16).toUInt8, (t >>> 8).toUInt8, t.toUInt8]⟩

/-- Read a 4-byte header into the payload length. -/
def parseHeader (b : ByteArray) : Except FrameError (Unit × Nat) :=
  match b.data.toList with
  | [b0, b1, b2, b3] =>
    let n := (ofBE b0 b1 b2 b3).toNat
    if maxPayload < n then .error (.tooLarge n maxPayload) else .ok ((), n)
  | _ => .error (.lengthTooSmall b.size)

/-- Lockdown framing. -/
def framing : Framing Unit where
  headerSize := 4
  maxPayload := maxPayload
  header := header
  parseHeader := parseHeader
  headerSize_pos := by decide
  size_header _ _ := rfl
  parseHeader_header u n hn := by
    have hlt : n < 2 ^ 32 := by simp only [maxPayload] at hn; omega
    have ht : n.toUInt32.toNat = n := by
      simp only [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    simp only [parseHeader, header, List.toList_toArray, ofBE_be32, ht]
    simp only [show ¬(maxPayload < n) by omega, ↓reduceIte]
  le_of_parseHeader b u n hp := by
    simp only [parseHeader] at hp
    split at hp
    · split at hp
      · cases hp
      · cases hp; omega
    · cases hp

end Leavitate.Wire.Lockdown
