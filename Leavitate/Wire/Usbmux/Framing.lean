module

public import Leavitate.Wire.Bytes
public import Leavitate.Wire.Frame

/-!
# usbmuxd framing

Every usbmuxd message starts with a 16-byte header of four little-endian 32-bit integers: the
total length including the header, the protocol version, the message type and a tag that pairs a
reply with its request. Leavitate speaks only version 1 with plist messages.
-/

public section

namespace Leavitate.Wire.Usbmux

open Leavitate.Wire.Bytes

/-- The fields of a usbmuxd header other than the length. -/
structure Header where
  /-- The protocol version. -/
  version : UInt32
  /-- The message type. -/
  messageType : UInt32
  /-- Pairs a reply with the request it answers. -/
  tag : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- The usbmuxd protocol version leavitate speaks. -/
def protocolVersion : UInt32 := 1

/-- The message type of a plist message. -/
def plistMessage : UInt32 := 8

/-- The longest usbmuxd payload leavitate accepts: 1 MiB. -/
def maxPayload : Nat := 1024 * 1024

/-- The header for a payload of `n` bytes. -/
def header (h : Header) (n : Nat) : ByteArray :=
  let t := (n + 16).toUInt32
  ⟨#[t.toUInt8, (t >>> 8).toUInt8, (t >>> 16).toUInt8, (t >>> 24).toUInt8,
    h.version.toUInt8, (h.version >>> 8).toUInt8, (h.version >>> 16).toUInt8,
    (h.version >>> 24).toUInt8,
    h.messageType.toUInt8, (h.messageType >>> 8).toUInt8, (h.messageType >>> 16).toUInt8,
    (h.messageType >>> 24).toUInt8,
    h.tag.toUInt8, (h.tag >>> 8).toUInt8, (h.tag >>> 16).toUInt8, (h.tag >>> 24).toUInt8]⟩

/-- Read a 16-byte header into its fields and payload length. -/
def parseHeader (b : ByteArray) : Except FrameError (Header × Nat) :=
  match b.data.toList with
  | [t0, t1, t2, t3, v0, v1, v2, v3, m0, m1, m2, m3, g0, g1, g2, g3] =>
    let total := (ofLE t0 t1 t2 t3).toNat
    if total < 16 then .error (.lengthTooSmall total)
    else if maxPayload < total - 16 then .error (.tooLarge (total - 16) maxPayload)
    else .ok ({ version := ofLE v0 v1 v2 v3, messageType := ofLE m0 m1 m2 m3,
                tag := ofLE g0 g1 g2 g3 }, total - 16)
  | _ => .error (.lengthTooSmall b.size)

/-- usbmuxd framing. -/
def framing : Framing Header where
  headerSize := 16
  maxPayload := maxPayload
  header := header
  parseHeader := parseHeader
  headerSize_pos := by decide
  size_header _ _ := rfl
  parseHeader_header h n hn := by
    have hlt : n + 16 < 2 ^ 32 := by simp only [maxPayload] at hn; omega
    have ht : (n + 16).toUInt32.toNat = n + 16 := by
      simp only [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    simp only [parseHeader, header, List.toList_toArray, ofLE_le32, ht]
    simp only [show ¬(n + 16 < 16) by omega, ↓reduceIte, Nat.add_sub_cancel,
      show ¬(maxPayload < n) by omega]
  le_of_parseHeader b h n hp := by
    simp only [parseHeader] at hp
    split at hp
    · split at hp
      · cases hp
      · split at hp
        · cases hp
        · cases hp; omega
    · cases hp

end Leavitate.Wire.Usbmux
