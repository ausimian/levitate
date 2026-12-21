module

/-!
# WebSocket frames

The WebSocket base framing protocol (RFC 6455 §5.2): encoding frames, and decoding them from the
bytes received so far. Pure, with no I/O, and independent of how the connection was upgraded.

Frames are the unit here. Reassembling fragmented messages, checking that text is UTF-8, and
answering pings and closes belong to whoever speaks the protocol.

The theorems at the end are what a reader of a byte stream relies on:

* `decode_encode`: a frame `encode` produced decodes to itself, whatever bytes follow it, when it
  is `Valid` for the decoder.
* `decode_append_frame`, `decode_append_error`: more bytes never change a frame or an error
  `decode` has found.
* `decodeAt_eq_decode`: decoding from an offset into the bytes reads what decoding the bytes from
  there on would, so a reader need not copy what remains after each frame.
* `decode_prefix`: every strict prefix of a frame asks for more bytes, so a reader that waits for
  more input never stops early or fails on a frame that is still arriving.
* `applyMask_applyMask`, `Opcode.ofCode?_code`, `parseClosePayload_closePayload`: masking undoes
  itself, and opcodes and close payloads read back.
-/

public section

namespace Updraft.WebSocket

/-- The kind of a frame (RFC 6455 §5.2). The other opcodes are reserved, and decoding rejects them. -/
inductive Opcode where
  /-- Continues a fragmented message. -/
  | continuation
  /-- A text message, or its first fragment. -/
  | text
  /-- A binary message, or its first fragment. -/
  | binary
  /-- Closes the connection (RFC 6455 §5.5.1). -/
  | close
  /-- Asks the peer for a pong (RFC 6455 §5.5.2). -/
  | ping
  /-- Answers a ping, or serves as a heartbeat (RFC 6455 §5.5.3). -/
  | pong
deriving Repr, BEq, DecidableEq, Inhabited

namespace Opcode

/-- The opcode's 4-bit code. -/
def code : Opcode → UInt8
  | .continuation => 0x0
  | .text => 0x1
  | .binary => 0x2
  | .close => 0x8
  | .ping => 0x9
  | .pong => 0xA

/-- The opcode with a code, or `none` for a reserved code. -/
def ofCode? : UInt8 → Option Opcode
  | 0x0 => some .continuation
  | 0x1 => some .text
  | 0x2 => some .binary
  | 0x8 => some .close
  | 0x9 => some .ping
  | 0xA => some .pong
  | _ => none

/-- Whether the opcode is a control frame's: close, ping or pong (RFC 6455 §5.5). -/
def isControl (opcode : Opcode) : Bool :=
  opcode.code ≥ 0x8

end Opcode

/-- A frame, with its payload unmasked. -/
structure Frame where
  /-- The frame is the last fragment of its message. -/
  fin : Bool := true
  /-- The RSV1, RSV2 and RSV3 bits, in the low three bits: zero unless an extension defines them. -/
  rsv : UInt8 := 0
  /-- The kind of frame. -/
  opcode : Opcode
  /-- The application data, unmasked. -/
  payload : ByteArray := .empty
deriving Inhabited

instance : BEq Frame where
  beq a b := a.fin == b.fin && a.rsv == b.rsv && a.opcode == b.opcode && a.payload.data == b.payload.data

instance : Repr Frame where
  reprPrec f _ :=
    s!"\{ fin := {f.fin}, rsv := {f.rsv}, opcode := {repr f.opcode}, payload := {f.payload.data} }"

/-- Why received bytes are not a valid frame. RFC 6455 §5.1 and §7.1.7: the endpoint fails the
connection, after sending a close frame with status `1002` (`tooLarge`: `1009`). -/
inductive Error where
  /-- The opcode is reserved. -/
  | reservedOpcode (code : UInt8)
  /-- An RSV bit is set that no negotiated extension allows. -/
  | reservedBits (rsv : UInt8)
  /-- A frame from a client is not masked (RFC 6455 §5.1). -/
  | unmasked
  /-- A frame from a server is masked (RFC 6455 §5.1). -/
  | masked
  /-- A control frame is fragmented (RFC 6455 §5.5). -/
  | fragmentedControl
  /-- A control frame's payload is longer than 125 bytes (RFC 6455 §5.5). -/
  | controlTooLong (length : Nat)
  /-- The payload length is not in its shortest form (RFC 6455 §5.2). -/
  | nonMinimalLength (length : Nat)
  /-- The 64-bit payload length has its most significant bit set (RFC 6455 §5.2). -/
  | lengthTooLong
  /-- The payload is longer than the decoder accepts. -/
  | tooLarge (length : Nat)
deriving Repr, BEq, DecidableEq, Inhabited

instance : ToString Error where
  toString
    | .reservedOpcode code => s!"reserved opcode {code}"
    | .reservedBits rsv => s!"reserved bits {rsv} set"
    | .unmasked => "a client frame is not masked"
    | .masked => "a server frame is masked"
    | .fragmentedControl => "a control frame is fragmented"
    | .controlTooLong n => s!"a control frame's payload has {n} bytes, more than 125"
    | .nonMinimalLength n => s!"the payload length {n} is not in its shortest form"
    | .lengthTooLong => "the payload length has its most significant bit set"
    | .tooLarge n => s!"the payload has {n} bytes, more than allowed"

/-- Which end of the connection decodes: a server receives masked frames, a client unmasked ones. -/
inductive Role where
  /-- The server: frames it receives must be masked. -/
  | server
  /-- The client: frames it receives must not be masked. -/
  | client
deriving Repr, BEq, DecidableEq, Inhabited

/-- How frames are decoded. -/
structure DecodeConfig where
  /-- The end that receives the frames. -/
  role : Role := .server
  /-- The largest payload accepted, in bytes. -/
  maxPayload : Nat := 16 * 1024 * 1024
  /-- The RSV bits extensions allow, in the low three bits. -/
  allowedRsv : UInt8 := 0

/-- The low `width` bytes of `n`, most significant first. -/
def beBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | w + 1, n => (n / 256 ^ w).toUInt8 :: beBytes w n

/-- Reads a `width`-byte big-endian number off the front of `bytes`, after `acc`. -/
def takeBE : Nat → List UInt8 → Nat → Option (Nat × List UInt8)
  | 0, bytes, acc => some (acc, bytes)
  | _ + 1, [], _ => none
  | w + 1, b :: bytes, acc => takeBE w bytes (acc * 256 + b.toNat)

/-- Every opcode reads back from its code. -/
theorem Opcode.ofCode?_code (o : Opcode) : Opcode.ofCode? o.code = some o := by
  cases o <;> rfl

/-- Byte `i % 4` of the masking key, most significant first. -/
def maskByte (key : UInt32) (i : Nat) : UInt8 :=
  (key >>> (8 * (3 - i % 4)).toUInt32).toUInt8

/-- XORs `payload` with the 4-byte masking key, starting at key byte 0 (RFC 6455 §5.3). -/
def applyMask (key : UInt32) (payload : ByteArray) : ByteArray :=
  ⟨payload.data.mapIdx fun i b => b ^^^ maskByte key i⟩

theorem ByteArray.size_set {b : ByteArray} {i : Nat} {h : i < b.size} {v : UInt8} :
    (b.set i v h).size = b.size := by
  show (b.set i v h).data.size = b.data.size
  rw [ByteArray.data_set, Array.size_set]

/-- `applyMask` from byte `i` on, written into `bytes` in place. -/
def applyMaskFrom (key : UInt32) (i : Nat) (bytes : ByteArray) : ByteArray :=
  if h : i < bytes.size then
    applyMaskFrom key (i + 1) (bytes.set i (bytes[i] ^^^ maskByte key i) h)
  else
    bytes
termination_by bytes.size - i
decreasing_by rw [ByteArray.size_set]; omega

/-- `applyMask`, computed in place when `payload` is not shared. -/
def applyMaskInPlace (key : UInt32) (payload : ByteArray) : ByteArray :=
  applyMaskFrom key 0 payload


/-- The payload as sent: masked with `mask` if there is one. -/
def maskPayload : Option UInt32 → ByteArray → ByteArray
  | some key, payload => applyMask key payload
  | none, payload => payload

/-- The fields of a frame header (RFC 6455 §5.2). -/
structure Header where
  /-- The frame is the last fragment of its message. -/
  fin : Bool
  /-- The RSV bits, in the low three bits. -/
  rsv : UInt8
  /-- The kind of frame. -/
  opcode : Opcode
  /-- The masking key, if the payload is masked. -/
  mask : Option UInt32
  /-- The payload length, in bytes. -/
  length : Nat
  /-- The header's own length, in bytes. -/
  size : Nat
deriving Repr, DecidableEq

/-- The first byte of a header: FIN, RSV1-3 and the opcode. -/
def headerByte0 (fin : Bool) (rsv : UInt8) (opcode : Opcode) : UInt8 :=
  (if fin then (0x80 : UInt8) else 0) ||| ((rsv &&& 0x7) <<< 4) ||| opcode.code

/-- The second byte of a header: MASK and the 7-bit length field. -/
def headerByte1 (masked : Bool) (len7 : UInt8) : UInt8 :=
  (if masked then (0x80 : UInt8) else 0) ||| len7

/-- The 7-bit length field for a payload of `len` bytes, and the extended length after it. -/
def lengthField (len : Nat) : UInt8 × List UInt8 :=
  if len < 126 then (len.toUInt8, [])
  else if len < 0x10000 then (126, beBytes 2 len)
  else (127, beBytes 8 len)

/-- The header of `frame`, masked with `mask` if there is one. -/
def headerBytes (frame : Frame) (mask : Option UInt32) : List UInt8 :=
  headerByte0 frame.fin frame.rsv frame.opcode ::
    headerByte1 mask.isSome (lengthField frame.payload.size).1 ::
    ((lengthField frame.payload.size).2 ++ (mask.map (beBytes 4 ·.toNat)).getD [])

/-- Encodes `frame`, masked with `mask` if given. A client masks every frame with a fresh random key
(RFC 6455 §5.3); a server masks none. -/
def encode (frame : Frame) (mask : Option UInt32 := none) : ByteArray :=
  ⟨(headerBytes frame mask).toArray⟩ ++ maskPayload mask frame.payload

/-- The number of extended length bytes that follow the 7-bit length field `len7`. -/
def lengthWidth (len7 : Nat) : Nat :=
  if len7 = 126 then 2 else if len7 = 127 then 8 else 0

/-- Reads the payload length whose 7-bit field is `len7` off the front of `rest`. -/
def readLength (len7 : Nat) (rest : List UInt8) : Option (Nat × List UInt8) :=
  if lengthWidth len7 = 0 then some (len7, rest) else takeBE (lengthWidth len7) rest 0

/-- Why the first two bytes of a header are invalid, if they are. -/
def headerError (config : DecodeConfig) (fin : Bool) (rsv : UInt8) (opcode : Opcode)
    (masked : Bool) : Option Error :=
  if rsv &&& ~~~config.allowedRsv != 0 then some (.reservedBits rsv)
  else if config.role = .server ∧ masked = false then some .unmasked
  else if config.role = .client ∧ masked = true then some .masked
  else if opcode.isControl && !fin then some .fragmentedControl
  else none

/-- Why a payload length of `len`, read from `width` extended bytes, is invalid, if it is. -/
def lengthError (config : DecodeConfig) (opcode : Opcode) (width len : Nat) : Option Error :=
  if width = 8 ∧ 2 ^ 63 ≤ len then some .lengthTooLong
  else if (width = 2 ∧ len < 126) ∨ (width = 8 ∧ len < 0x10000) then some (.nonMinimalLength len)
  else if opcode.isControl ∧ 125 < len then some (.controlTooLong len)
  else if config.maxPayload < len then some (.tooLarge len)
  else none

/-- Reads a header off the front of `bytes`: `none` if `bytes` ends first. -/
def parseHeader (config : DecodeConfig) : List UInt8 → Except Error (Option Header)
  | b0 :: b1 :: rest =>
    match Opcode.ofCode? (b0 &&& 0xF) with
    | none => .error (.reservedOpcode (b0 &&& 0xF))
    | some opcode =>
      match headerError config (b0 &&& 0x80 != 0) ((b0 >>> 4) &&& 0x7) opcode (b1 &&& 0x80 != 0) with
      | some e => .error e
      | none =>
        match readLength (b1 &&& 0x7F).toNat rest with
        | none => .ok none
        | some (len, rest) =>
          match lengthError config opcode (lengthWidth (b1 &&& 0x7F).toNat) len with
          | some e => .error e
          | none =>
            let header (mask : Option UInt32) (keyBytes : Nat) : Header :=
              { fin := b0 &&& 0x80 != 0, rsv := (b0 >>> 4) &&& 0x7, opcode, mask, length := len,
                size := 2 + lengthWidth (b1 &&& 0x7F).toNat + keyBytes }
            if b1 &&& 0x80 != 0 then
              match takeBE 4 rest 0 with
              | none => .ok none
              | some (key, _) => .ok (some (header (some key.toUInt32) 4))
            else .ok (some (header none 0))
  | _ => .ok none

/-- The longest header: two bytes, eight of extended length and four of masking key. -/
def maxHeaderSize : Nat := 14

/-- Decodes the frame at the start of `bytes`. Returns the frame and the number of bytes it took,
`none` if `bytes` ends before the frame does, or why the bytes are not a valid frame. Errors in the
header are reported as soon as its bytes arrive, before the payload. -/
def decode (config : DecodeConfig) (bytes : ByteArray) : Except Error (Option (Frame × Nat)) :=
  match parseHeader config (bytes.extract 0 maxHeaderSize).data.toList with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some h) =>
    if bytes.size < h.size + h.length then .ok none
    else
      let payload := maskPayload h.mask (bytes.extract h.size (h.size + h.length))
      .ok (some ({ fin := h.fin, rsv := h.rsv, opcode := h.opcode, payload }, h.size + h.length))

/-- Decodes the frame that starts `start` bytes into `bytes`, as `decode` does the bytes from there
on (`decodeAt_eq_decode`), but without copying them first. The number of bytes the frame took
counts from `start`. -/
def decodeAt (config : DecodeConfig) (bytes : ByteArray) (start : Nat) :
    Except Error (Option (Frame × Nat)) :=
  match parseHeader config (bytes.extract start (start + maxHeaderSize)).data.toList with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some h) =>
    if bytes.size < start + h.size + h.length then .ok none
    else
      let payload :=
        maskPayload h.mask (bytes.extract (start + h.size) (start + h.size + h.length))
      .ok (some ({ fin := h.fin, rsv := h.rsv, opcode := h.opcode, payload }, h.size + h.length))

/-- The payload of a close frame with a status code and a reason (RFC 6455 §5.5.1). The reason
must keep the payload within 125 bytes. -/
def closePayload (code : UInt16) (reason : String := "") : ByteArray :=
  ⟨(beBytes 2 code.toNat).toArray⟩ ++ reason.toUTF8

/-- Whether a close frame may carry `code` (RFC 6455 §7.4). Codes below 1000 and from 5000 are
not defined, 1004 is reserved, and 1005, 1006 and 1015 are for reporting locally, never for
sending. -/
def isSendableCloseCode (code : UInt16) : Bool :=
  1000 ≤ code ∧ code < 5000 ∧ code != 1004 ∧ code != 1005 ∧ code != 1006 ∧ code != 1015

/-- The status code and reason in a close frame's payload: `none` for an empty payload, which
carries neither. A payload of one byte, a code no close frame may carry, or a reason that is not
UTF-8 is invalid. -/
def parseClosePayload (payload : ByteArray) : Except String (Option (UInt16 × String)) :=
  match takeBE 2 (payload.extract 0 2).data.toList 0 with
  | none => if payload.isEmpty then .ok none else .error "a close payload of one byte"
  | some (code, _) =>
    if !isSendableCloseCode code.toUInt16 then
      .error s!"the close code {code}, which no close frame may carry"
    else
      match String.fromUTF8? (payload.extract 2 payload.size) with
      | some reason => .ok (some (code.toUInt16, reason))
      | none => .error "a close reason that is not UTF-8"

/-! ## Proofs -/

theorem length_beBytes (w n : Nat) : (beBytes w n).length = w := by
  induction w <;> simp [beBytes, *]

theorem takeBE_beBytes (w n acc : Nat) (rest : List UInt8) :
    takeBE w (beBytes w n ++ rest) acc = some (acc * 256 ^ w + n % 256 ^ w, rest) := by
  induction w generalizing acc with
  | zero => simp [takeBE, beBytes, Nat.mod_one]
  | succ w ih =>
    simp only [beBytes, List.cons_append, takeBE, ih, Nat.toUInt8_eq, UInt8.toNat_ofNat',
      Nat.reducePow]
    congr 2
    have hm : n % 256 ^ (w + 1) = n % 256 ^ w + 256 ^ w * (n / 256 ^ w % 256) := by
      rw [Nat.pow_succ, Nat.mod_mul]
    rw [hm, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256 (256 ^ w),
      Nat.mul_comm (n / 256 ^ w % 256)]
    omega

theorem takeBE_eq_none (w : Nat) (l : List UInt8) (acc : Nat) :
    takeBE w l acc = none ↔ l.length < w := by
  induction w generalizing l acc with
  | zero => simp [takeBE]
  | succ w ih =>
    cases l with
    | nil => simp [takeBE]
    | cons b l => simp [takeBE, ih]

theorem takeBE_append {w : Nat} {l : List UInt8} {acc v : Nat} {r : List UInt8}
    (h : takeBE w l acc = some (v, r)) (m : List UInt8) :
    takeBE w (l ++ m) acc = some (v, r ++ m) := by
  induction w generalizing l acc with
  | zero => simp_all [takeBE]
  | succ w ih =>
    cases l with
    | nil => simp [takeBE] at h
    | cons b l => simp only [takeBE, List.cons_append] at h ⊢; exact ih h

theorem takeBE_take {w : Nat} {l : List UInt8} {acc v : Nat} {r : List UInt8}
    (h : takeBE w l acc = some (v, r)) (k : Nat) (hk : w ≤ k) :
    takeBE w (l.take k) acc = some (v, r.take (k - w)) := by
  induction w generalizing l acc k with
  | zero => simp_all [takeBE]
  | succ w ih =>
    cases l with
    | nil => simp [takeBE] at h
    | cons b l =>
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [takeBE, List.take_succ_cons] at h ⊢
      rw [ih h k (by omega)]; congr 3; omega

theorem length_of_takeBE {w : Nat} {l : List UInt8} {acc v : Nat} {r : List UInt8}
    (h : takeBE w l acc = some (v, r)) : r.length + w = l.length := by
  induction w generalizing l acc with
  | zero => simp_all [takeBE]
  | succ w ih =>
    cases l with
    | nil => simp [takeBE] at h
    | cons b l => simp only [takeBE] at h; have := ih h; simp; omega



@[simp] theorem size_applyMask (key : UInt32) (payload : ByteArray) :
    (applyMask key payload).size = payload.size :=
  Array.size_mapIdx

/-- Masking twice with the same key gives back the payload. -/
theorem applyMask_applyMask (key : UInt32) (payload : ByteArray) :
    applyMask key (applyMask key payload) = payload := by
  apply ByteArray.ext
  apply Array.ext
  · simp only [applyMask, Array.size_mapIdx]
  · intro i h1 h2
    simp only [applyMask, Array.getElem_mapIdx]
    rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

theorem maskPayload_maskPayload (mask : Option UInt32) (payload : ByteArray) :
    maskPayload mask (maskPayload mask payload) = payload := by
  cases mask <;> simp [maskPayload, applyMask_applyMask]

@[simp] theorem size_maskPayload (mask : Option UInt32) (payload : ByteArray) :
    (maskPayload mask payload).size = payload.size := by
  cases mask <;> simp [maskPayload]

/-- The fields of the first byte read back. -/
theorem headerByte0_fields_aux : ∀ r, r < 8 → ∀ fin : Bool,
    ∀ op ∈ [Opcode.continuation, .text, .binary, .close, .ping, .pong],
    Opcode.ofCode? (headerByte0 fin r.toUInt8 op &&& 0xF) = some op ∧
    (headerByte0 fin r.toUInt8 op &&& 0x80 != 0) = fin ∧
    (headerByte0 fin r.toUInt8 op >>> 4) &&& 0x7 = r.toUInt8 := by
  decide

/-- The fields of the first byte read back. -/
theorem headerByte0_fields (fin : Bool) (rsv : UInt8) (h : rsv < 8) (opcode : Opcode) :
    Opcode.ofCode? (headerByte0 fin rsv opcode &&& 0xF) = some opcode ∧
    (headerByte0 fin rsv opcode &&& 0x80 != 0) = fin ∧
    (headerByte0 fin rsv opcode >>> 4) &&& 0x7 = rsv := by
  have hr : rsv.toNat.toUInt8 = rsv := by simp
  have hlt : rsv.toNat < 8 := UInt8.lt_iff_toNat_lt.mp h
  have hop : opcode ∈ [Opcode.continuation, .text, .binary, .close, .ping, .pong] := by
    cases opcode <;> simp
  have := headerByte0_fields_aux rsv.toNat hlt fin opcode hop
  rwa [hr] at this

/-- The fields of the second byte read back. -/
theorem headerByte1_fields_aux : ∀ n, n < 128 → ∀ masked : Bool,
    (headerByte1 masked n.toUInt8 &&& 0x7F).toNat = n ∧
    (headerByte1 masked n.toUInt8 &&& 0x80 != 0) = masked := by
  decide

/-- The fields of the second byte read back. -/
theorem headerByte1_fields (masked : Bool) (len7 : UInt8) (h : len7.toNat < 128) :
    (headerByte1 masked len7 &&& 0x7F).toNat = len7.toNat ∧
    (headerByte1 masked len7 &&& 0x80 != 0) = masked := by
  have hr : len7.toNat.toUInt8 = len7 := by simp
  have := headerByte1_fields_aux len7.toNat h masked
  rwa [hr] at this

/-- The length field of a payload of `len` bytes reads back as `len`, and is minimal. -/
theorem lengthField_spec (len : Nat) (h : len < 2 ^ 63) (rest : List UInt8) :
    (lengthField len).1.toNat < 128 ∧
    readLength (lengthField len).1.toNat ((lengthField len).2 ++ rest) = some (len, rest) ∧
    lengthWidth (lengthField len).1.toNat = (lengthField len).2.length ∧
    ¬(lengthWidth (lengthField len).1.toNat = 8 ∧ 2 ^ 63 ≤ len) ∧
    ¬((lengthWidth (lengthField len).1.toNat = 2 ∧ len < 126) ∨
      (lengthWidth (lengthField len).1.toNat = 8 ∧ len < 0x10000)) := by
  unfold lengthField
  split
  · rename_i h1
    have ht : len.toUInt8.toNat = len := by
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
    have hw : lengthWidth len = 0 := by unfold lengthWidth; split <;> (try split) <;> omega
    dsimp only
    simp only [ht, hw, readLength, List.length_nil, List.nil_append, ↓reduceIte]
    exact ⟨by omega, trivial, trivial, by omega, by omega⟩
  · split
    · have hw : lengthWidth 126 = 2 := rfl
      simp only [UInt8.reduceToNat, hw, readLength, takeBE_beBytes, length_beBytes]
      refine ⟨by decide, ?_, trivial, ?_, ?_⟩
      · simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Option.some.injEq,
          Prod.mk.injEq, and_true]
        omega
      · omega
      · omega
    · have hw : lengthWidth 127 = 8 := rfl
      simp only [UInt8.reduceToNat, hw, readLength, takeBE_beBytes, length_beBytes]
      refine ⟨by decide, ?_, trivial, ?_, ?_⟩
      · simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Option.some.injEq,
          Prod.mk.injEq, and_true]
        omega
      · omega
      · omega

/-- What `decode` with `config` accepts, sent with `mask`: masking that suits the receiver's role,
RSV bits within three and allowed, a control frame that is final and at most 125 bytes, and a
payload within the limits. -/
structure Valid (config : DecodeConfig) (frame : Frame) (mask : Option UInt32) : Prop where
  /-- A client masks its frames and a server does not. -/
  role : mask.isSome = true ↔ config.role = .server
  /-- The RSV bits are the low three bits. -/
  rsv_lt : frame.rsv < 8
  /-- The RSV bits are allowed. -/
  rsv_allowed : frame.rsv &&& ~~~config.allowedRsv = 0
  /-- A control frame is final and short. -/
  control : frame.opcode.isControl → frame.fin = true ∧ frame.payload.size ≤ 125
  /-- The payload is within the decoder's limit. -/
  le_maxPayload : frame.payload.size ≤ config.maxPayload
  /-- The payload is within the 63-bit length field. -/
  lt_pow : frame.payload.size < 2 ^ 63

theorem headerError_valid {config : DecodeConfig} {frame : Frame} {mask : Option UInt32}
    (hv : Valid config frame mask) :
    headerError config frame.fin frame.rsv frame.opcode mask.isSome = none := by
  have hc := hv.control
  have hr := hv.role
  unfold headerError
  rw [hv.rsv_allowed]
  cases hrole : config.role <;> cases hm : mask.isSome <;> simp_all <;>
    cases hcon : frame.opcode.isControl <;> simp_all

theorem lengthError_valid {config : DecodeConfig} {frame : Frame} {mask : Option UInt32}
    (hv : Valid config frame mask) {width : Nat}
    (hlong : ¬(width = 8 ∧ 2 ^ 63 ≤ frame.payload.size))
    (hmin : ¬((width = 2 ∧ frame.payload.size < 126) ∨ (width = 8 ∧ frame.payload.size < 0x10000))) :
    lengthError config frame.opcode width frame.payload.size = none := by
  have hc := hv.control
  have := hv.le_maxPayload
  unfold lengthError
  simp only [hlong, hmin, ↓reduceIte]
  cases hcon : frame.opcode.isControl <;> simp_all
  all_goals (split <;> (try split) <;> first | rfl | omega)

/-- An encoded header reads back as its fields, whatever follows it. -/
theorem parseHeader_headerBytes {config : DecodeConfig} {frame : Frame} {mask : Option UInt32}
    (hv : Valid config frame mask) (ys : List UInt8) :
    parseHeader config (headerBytes frame mask ++ ys) =
      .ok (some {
        fin := frame.fin, rsv := frame.rsv, opcode := frame.opcode, mask,
        length := frame.payload.size, size := (headerBytes frame mask).length }) := by
  obtain ⟨h7, hread, hwidth, hlong, hmin⟩ := lengthField_spec frame.payload.size hv.lt_pow
    ((mask.map (beBytes 4 ·.toNat)).getD [] ++ ys)
  obtain ⟨h0op, h0fin, h0rsv⟩ := headerByte0_fields frame.fin frame.rsv hv.rsv_lt frame.opcode
  obtain ⟨h1len, h1mask⟩ := headerByte1_fields mask.isSome _ h7
  simp only [headerBytes, List.cons_append, List.append_assoc, parseHeader, h0op, h0fin, h0rsv,
    h1len, h1mask, headerError_valid hv, hread, lengthError_valid hv hlong hmin]
  cases mask with
  | none => simp [hwidth]; omega
  | some key =>
    simp only [Option.isSome_some, ↓reduceIte, Option.map_some, Option.getD_some, takeBE_beBytes,
      Nat.zero_mul, Nat.zero_add, Nat.toUInt32_eq]
    simp [hwidth, length_beBytes, UInt32.ofNat_toNat]
    omega

theorem length_lengthField_le (len : Nat) : (lengthField len).2.length ≤ 8 := by
  unfold lengthField
  split
  · simp
  · split <;> simp [length_beBytes]

theorem length_headerBytes (frame : Frame) (mask : Option UInt32) :
    (headerBytes frame mask).length =
      2 + (lengthField frame.payload.size).2.length + (if mask.isSome then 4 else 0) := by
  cases mask <;> simp [headerBytes, length_beBytes] <;> omega

theorem length_headerBytes_le (frame : Frame) (mask : Option UInt32) :
    (headerBytes frame mask).length ≤ maxHeaderSize := by
  have := length_lengthField_le frame.payload.size
  rw [length_headerBytes]
  unfold maxHeaderSize
  split <;> omega

/-- The bytes `decode` reads a header from. -/
theorem headerList_eq (bytes : ByteArray) :
    (bytes.extract 0 maxHeaderSize).data.toList = bytes.data.toList.take maxHeaderSize := by
  simp [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

theorem size_ofList (l : List UInt8) : (⟨l.toArray⟩ : ByteArray).size = l.length :=
  List.size_toArray

@[simp] theorem size_encode (frame : Frame) (mask : Option UInt32) :
    (encode frame mask).size = (headerBytes frame mask).length + frame.payload.size := by
  simp [encode, ByteArray.size_append, size_ofList]

/-- Bytes `a ++ b ++ c` from the end of `a` to the end of `b` are `b`. -/
theorem extract_middle (a b c : ByteArray) :
    (a ++ b ++ c).extract a.size (a.size + b.size) = b := by
  rw [ByteArray.extract_append, ByteArray.size_append, Nat.sub_self,
    Nat.sub_eq_zero_of_le (Nat.le_add_right _ _), ByteArray.extract_same, ByteArray.append_empty]
  exact ByteArray.extract_append_eq_right rfl rfl

/-- A frame `encode` produced decodes to itself, whatever bytes follow it. -/
theorem decode_encode {config : DecodeConfig} {frame : Frame} {mask : Option UInt32}
    (hv : Valid config frame mask) (rest : ByteArray) :
    decode config (encode frame mask ++ rest) = .ok (some (frame, (encode frame mask).size)) := by
  have hl := length_headerBytes_le frame mask
  have hlist : ((encode frame mask ++ rest).extract 0 maxHeaderSize).data.toList =
      headerBytes frame mask ++ ((maskPayload mask frame.payload).data.toList ++
        rest.data.toList).take (maxHeaderSize - (headerBytes frame mask).length) := by
    rw [headerList_eq]
    simp only [encode, ByteArray.data_append, Array.toList_append, List.append_assoc,
      List.take_append, List.take_of_length_le hl]
  unfold decode
  rw [hlist, parseHeader_headerBytes hv]
  have hsize : ¬(encode frame mask ++ rest).size <
      (headerBytes frame mask).length + frame.payload.size := by
    simp only [ByteArray.size_append, size_encode]; omega
  simp only [hsize, ↓reduceIte]
  have hext : (encode frame mask ++ rest).extract (headerBytes frame mask).length
      ((headerBytes frame mask).length + frame.payload.size) = maskPayload mask frame.payload := by
    have := extract_middle ⟨(headerBytes frame mask).toArray⟩ (maskPayload mask frame.payload) rest
    simpa [size_ofList, encode] using this
  rw [hext, maskPayload_maskPayload, size_encode]

theorem readLength_append {len7 : Nat} {rest r : List UInt8} {len : Nat}
    (h : readLength len7 rest = some (len, r)) (m : List UInt8) :
    readLength len7 (rest ++ m) = some (len, r ++ m) := by
  unfold readLength at *
  split at h
  · rename_i hw; simp only [hw, ↓reduceIte]; simp_all
  · rename_i hw; simp only [hw, ↓reduceIte]; exact takeBE_append h m

/-- Once `parseHeader` has read a header or found an error, more bytes do not change it. -/
theorem parseHeader_append {config : DecodeConfig} {l : List UInt8}
    {r : Except Error (Option Header)} (h : parseHeader config l = r) (hr : r ≠ .ok none)
    (m : List UInt8) : parseHeader config (l ++ m) = r := by
  match l with
  | [] | [_] => simp [parseHeader] at h; exact absurd h.symm hr
  | b0 :: b1 :: rest =>
    simp only [List.cons_append, parseHeader] at h ⊢
    rcases hop : Opcode.ofCode? (b0 &&& 15) with _ | op <;> simp only [hop] at h ⊢
    · exact h
    rcases he : headerError config (b0 &&& 128 != 0) (b0 >>> 4 &&& 7) op (b1 &&& 128 != 0)
      with _ | e <;> simp only [he] at h ⊢
    · rcases hrl : readLength (b1 &&& 127).toNat rest with _ | ⟨len, r'⟩
      · simp only [hrl] at h; exact absurd h.symm hr
      simp only [hrl] at h
      simp only [readLength_append hrl m]
      rcases hle : lengthError config op (lengthWidth (b1 &&& 127).toNat) len with _ | e <;>
        simp only [hle] at h ⊢
      · split
        · rename_i hb
          simp only [hb, ↓reduceIte] at h
          rcases hk : takeBE 4 r' 0 with _ | ⟨key, r''⟩
          · simp only [hk] at h; exact absurd h.symm hr
          simp only [hk] at h
          simp only [takeBE_append hk m]
          exact h
        · rename_i hb
          simp only [hb] at h
          exact h
      · exact h
    · exact h

theorem takeBE_take_lt {w j : Nat} {l : List UInt8} {acc : Nat} (hj : j < w) :
    takeBE w (l.take j) acc = none := by
  rw [takeBE_eq_none]; simp; omega

theorem readLength_take {len7 : Nat} {rest r : List UInt8} {len : Nat}
    (h : readLength len7 rest = some (len, r)) (j : Nat) :
    readLength len7 (rest.take j) =
      if j < lengthWidth len7 then none else some (len, r.take (j - lengthWidth len7)) := by
  unfold readLength at *
  split at h
  · rename_i hw; simp_all
  · rename_i hw
    simp only [hw, ↓reduceIte]
    split
    · exact takeBE_take_lt (by assumption)
    · exact takeBE_take h j (by omega)

theorem length_of_readLength {len7 : Nat} {rest r : List UInt8} {len : Nat}
    (h : readLength len7 rest = some (len, r)) : r.length + lengthWidth len7 = rest.length := by
  unfold readLength at h
  split at h
  · simp_all
  · exact length_of_takeBE h

/-- A header read from `l` takes at most `l`'s bytes. -/
theorem size_le_of_parseHeader {config : DecodeConfig} {l : List UInt8} {hd : Header}
    (hp : parseHeader config l = .ok (some hd)) : hd.size ≤ l.length := by
  match l with
  | [] | [_] => simp [parseHeader] at hp
  | b0 :: b1 :: rest =>
    simp only [parseHeader] at hp
    rcases hop : Opcode.ofCode? (b0 &&& 15) with _ | op <;> simp only [hop, reduceCtorEq] at hp
    rcases he : headerError config (b0 &&& 128 != 0) (b0 >>> 4 &&& 7) op (b1 &&& 128 != 0)
      with _ | e <;> simp only [he, reduceCtorEq] at hp
    rcases hrl : readLength (b1 &&& 127).toNat rest with _ | ⟨len, r'⟩ <;> simp only [hrl, reduceCtorEq, Except.ok.injEq] at hp
    have hl1 := length_of_readLength hrl
    rcases hle : lengthError config op (lengthWidth (b1 &&& 127).toNat) len with _ | e <;>
      simp only [hle, reduceCtorEq] at hp
    split at hp
    · rcases hk : takeBE 4 r' 0 with _ | ⟨key, r''⟩ <;> simp only [hk, reduceCtorEq, Except.ok.injEq] at hp
      have hl2 := length_of_takeBE hk
      cases hp; dsimp only; simp only [List.length_cons]; omega
    · cases hp; dsimp only; simp only [List.length_cons]; omega

/-- A header read from `l` reads the same from any prefix that holds it, and as needing more
bytes from any shorter one. -/
theorem parseHeader_take {config : DecodeConfig} {l : List UInt8} {hd : Header}
    (hp : parseHeader config l = .ok (some hd)) (k : Nat) :
    parseHeader config (l.take k) = if k < hd.size then .ok none else .ok (some hd) := by
  match l, k with
  | [], _ | [_], _ => simp [parseHeader] at hp
  | b0 :: b1 :: rest, 0 | b0 :: b1 :: rest, 1 =>
    have := size_le_of_parseHeader hp
    -- every header has at least its two first bytes
    simp only [parseHeader] at hp
    rcases hop : Opcode.ofCode? (b0 &&& 15) with _ | op <;> simp only [hop, reduceCtorEq] at hp
    rcases he : headerError config (b0 &&& 128 != 0) (b0 >>> 4 &&& 7) op (b1 &&& 128 != 0)
      with _ | e <;> simp only [he, reduceCtorEq] at hp
    rcases hrl : readLength (b1 &&& 127).toNat rest with _ | ⟨len, r'⟩ <;> simp only [hrl, reduceCtorEq, Except.ok.injEq] at hp
    rcases hle : lengthError config op (lengthWidth (b1 &&& 127).toNat) len with _ | e <;>
      simp only [hle, reduceCtorEq] at hp
    split at hp
    · rcases hk : takeBE 4 r' 0 with _ | ⟨key, r''⟩ <;> simp only [hk, reduceCtorEq, Except.ok.injEq] at hp
      cases hp; simp [parseHeader] <;> omega
    · cases hp; simp [parseHeader] <;> omega
  | b0 :: b1 :: rest, j + 2 =>
    simp only [parseHeader] at hp
    simp only [List.take_succ_cons, parseHeader]
    rcases hop : Opcode.ofCode? (b0 &&& 15) with _ | op <;> simp only [hop, reduceCtorEq] at hp ⊢
    rcases he : headerError config (b0 &&& 128 != 0) (b0 >>> 4 &&& 7) op (b1 &&& 128 != 0)
      with _ | e <;> simp only [he, reduceCtorEq] at hp ⊢
    rcases hrl : readLength (b1 &&& 127).toNat rest with _ | ⟨len, r'⟩ <;>
      simp only [hrl, reduceCtorEq, Except.ok.injEq] at hp
    rw [readLength_take hrl j]
    rcases hle : lengthError config op (lengthWidth (b1 &&& 127).toNat) len with _ | e <;>
      simp only [hle, reduceCtorEq] at hp
    by_cases hj : j < lengthWidth (b1 &&& 127).toNat
    · simp only [hj, ↓reduceIte]
      split at hp
      · rcases hk : takeBE 4 r' 0 with _ | ⟨key, r''⟩ <;>
          simp only [hk, reduceCtorEq, Except.ok.injEq] at hp
        cases hp; dsimp only; split <;> first | rfl | omega
      · cases hp; dsimp only; split <;> first | rfl | omega
    · simp only [hj, ↓reduceIte, hle]
      split at hp
      · rename_i hb
        rcases hk : takeBE 4 r' 0 with _ | ⟨key, r''⟩ <;>
          simp only [hk, reduceCtorEq, Except.ok.injEq] at hp
        cases hp
        simp only [hb, ↓reduceIte]
        by_cases hj2 : j - lengthWidth (b1 &&& 127).toNat < 4
        · simp only [takeBE_take_lt hj2]; split <;> first | rfl | omega
        · simp only [takeBE_take hk _ (Nat.le_of_not_lt hj2)]; split <;> first | rfl | omega
      · rename_i hb
        cases hp
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        split <;> first | rfl | omega

theorem toList_extract_zero (bytes : ByteArray) (k : Nat) :
    (bytes.extract 0 k).data.toList = bytes.data.toList.take k := by
  simp [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

/-- Bytes of `a ++ b` that lie within `a` are `a`'s. -/
theorem extract_append_of_le {a b : ByteArray} {i j : Nat} (h : j ≤ a.size) :
    (a ++ b).extract i j = a.extract i j := by
  rw [ByteArray.extract_append, Nat.sub_eq_zero_of_le h]
  have : b.extract (i - a.size) 0 = .empty := by
    apply ByteArray.ext; simp [ByteArray.data_extract]
  rw [this, ByteArray.append_empty]

/-- Once `decode` has a frame, more bytes do not change it. -/
theorem decode_append_frame {config : DecodeConfig} {bytes : ByteArray} {frame : Frame} {n : Nat}
    (h : decode config bytes = .ok (some (frame, n))) (more : ByteArray) :
    decode config (bytes ++ more) = .ok (some (frame, n)) := by
  unfold decode at h ⊢
  rw [headerList_eq] at h ⊢
  rcases hp : parseHeader config (bytes.data.toList.take maxHeaderSize) with e | _ | hd <;>
    simp only [hp, reduceCtorEq, Except.ok.injEq] at h
  have hp' : parseHeader config ((bytes ++ more).data.toList.take maxHeaderSize) = .ok (some hd) := by
    simp only [ByteArray.data_append, Array.toList_append, List.take_append]
    exact parseHeader_append hp (by simp) _
  rw [hp']
  split at h
  · cases h
  · rename_i hs
    have hs' : ¬(bytes ++ more).size < hd.size + hd.length := by
      simp only [ByteArray.size_append]; omega
    simp only [hs', ↓reduceIte, extract_append_of_le (Nat.le_of_not_lt hs)]
    exact h

/-- Once `decode` has found an error, more bytes do not change it. -/
theorem decode_append_error {config : DecodeConfig} {bytes : ByteArray} {e : Error}
    (h : decode config bytes = .error e) (more : ByteArray) :
    decode config (bytes ++ more) = .error e := by
  unfold decode at h ⊢
  rw [headerList_eq] at h ⊢
  rcases hp : parseHeader config (bytes.data.toList.take maxHeaderSize) with e' | _ | hd <;>
    simp only [hp] at h
  · have hp' : parseHeader config ((bytes ++ more).data.toList.take maxHeaderSize) = .error e' := by
      simp only [ByteArray.data_append, Array.toList_append, List.take_append]
      exact parseHeader_append hp (by simp) _
    rw [hp']; exact h
  · cases h
  · split at h <;> cases h

/-- Every strict prefix of a frame `decode` reads asks for more bytes. -/
theorem decode_prefix {config : DecodeConfig} {bytes : ByteArray} {frame : Frame} {n : Nat}
    (h : decode config bytes = .ok (some (frame, n))) {k : Nat} (hk : k < n) :
    decode config (bytes.extract 0 k) = .ok none := by
  unfold decode at h ⊢
  rw [headerList_eq] at h ⊢
  rcases hp : parseHeader config (bytes.data.toList.take maxHeaderSize) with e | _ | hd <;>
    simp only [hp, reduceCtorEq, Except.ok.injEq] at h
  have hp' := parseHeader_take hp k
  rw [List.take_take, Nat.min_comm, ← List.take_take] at hp'
  rw [toList_extract_zero, hp']
  split at h
  · cases h
  · rename_i hs
    simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    by_cases hks : k < hd.size
    · simp only [hks, ↓reduceIte]
    · simp only [hks, ↓reduceIte, ByteArray.size_extract]
      split <;> first | rfl | omega

/-- `decodeAt` reads what `decode` reads from the bytes after `start`. -/
theorem decodeAt_eq_decode (config : DecodeConfig) (bytes : ByteArray) {start : Nat}
    (h : start ≤ bytes.size) :
    decodeAt config bytes start = decode config (bytes.extract start bytes.size) := by
  have hhead : (bytes.extract start bytes.size).extract 0 maxHeaderSize =
      bytes.extract start (start + maxHeaderSize) := by
    rw [ByteArray.extract_extract]
    ext1
    simp only [Nat.add_zero, ByteArray.data_extract]
    rw [Array.extract_eq_extract_right]
    simp
    omega
  unfold decodeAt decode
  rw [hhead]
  split
  · rfl
  · rfl
  · rename_i hd _
    have hs : (bytes.extract start bytes.size).size = bytes.size - start := by simp
    rw [hs]
    by_cases hlt : bytes.size < start + hd.size + hd.length
    · simp only [hlt, ↓reduceIte, show bytes.size - start < hd.size + hd.length by omega]
    · simp only [hlt, show ¬bytes.size - start < hd.size + hd.length by omega, ↓reduceIte]
      simp only [ByteArray.extract_extract, Nat.add_assoc,
        Nat.min_eq_left (show start + (hd.size + hd.length) ≤ bytes.size by omega)]

theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  simp [String.fromUTF8?, String.toUTF8, String.fromUTF8, s.isValidUTF8]

/-- A close payload with a code a close frame may carry reads back as its code and reason. -/
theorem parseClosePayload_closePayload {code : UInt16} (h : isSendableCloseCode code = true)
    (reason : String) :
    parseClosePayload (closePayload code reason) = .ok (some (code, reason)) := by
  have hs : (⟨(beBytes 2 code.toNat).toArray⟩ : ByteArray).size = 2 := by
    rw [size_ofList, length_beBytes]
  have hhead : (closePayload code reason).extract 0 2 = ⟨(beBytes 2 code.toNat).toArray⟩ :=
    ByteArray.extract_append_eq_left hs.symm
  have htail : (closePayload code reason).extract 2 (closePayload code reason).size =
      reason.toUTF8 :=
    ByteArray.extract_append_eq_right hs.symm (by simp [closePayload, ByteArray.size_append, hs])
  have hcode : (code.toNat % 2 ^ 16).toUInt16 = code := by
    simp only [Nat.reducePow, UInt16.toNat_mod_size, Nat.toUInt16_eq, UInt16.ofNat_toNat]
  unfold parseClosePayload
  rw [hhead]
  have hl : (⟨(beBytes 2 code.toNat).toArray⟩ : ByteArray).data.toList =
      beBytes 2 code.toNat ++ [] := by
    simp
  rw [hl, takeBE_beBytes]
  simp only [Nat.zero_mul, Nat.zero_add, hcode, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    htail, fromUTF8?_toUTF8]

theorem data_applyMaskFrom (key : UInt32) (i : Nat) (bytes : ByteArray) :
    (applyMaskFrom key i bytes).data =
      bytes.data.mapIdx fun j b => if i ≤ j then b ^^^ maskByte key j else b := by
  fun_induction applyMaskFrom key i bytes with
  | case1 i bytes h ih =>
    rw [ih]
    apply Array.ext
    · simp [ByteArray.data_set]
    · intro j h1 h2
      simp only [Array.getElem_mapIdx, ByteArray.data_set, Array.getElem_set,
        ByteArray.getElem_eq_getElem_data]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Nat.le_refl]
        split <;> first | rfl | omega
      · split <;> split <;> first | rfl | omega
  | case2 i bytes h =>
    apply Array.ext
    · simp
    · intro j h1 h2
      simp only [Array.getElem_mapIdx]
      have : ¬ i ≤ j := by
        have : j < bytes.data.size := by simpa using h2
        exact fun hle => h (by show i < bytes.data.size; omega)
      simp only [this, ↓reduceIte]

/-- Compiled code masks in place: `applyMask`'s definition copies the payload to an `Array UInt8`
of boxed bytes and back. -/
@[csimp] theorem applyMask_eq_applyMaskInPlace : @applyMask = @applyMaskInPlace := by
  funext key payload
  apply ByteArray.ext
  simp [applyMask, applyMaskInPlace, data_applyMaskFrom]

end Updraft.WebSocket
