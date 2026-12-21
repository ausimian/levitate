module

/-!
# SHA-1

The SHA-1 hash of FIPS 180-4 §6.1 (RFC 3174), which the WebSocket opening handshake uses to derive
its accept value from the client's key (RFC 6455 §4.2.2). Pure, with no I/O.

SHA-1 is broken for collision resistance. The handshake uses it only to show that the server read
the request, not for security, so it is fit for that and for nothing else here. The tests check it
against the FIPS 180 and RFC 3174 vectors.
-/

public section

namespace Updraft.WebSocket.Sha1

/-- Rotates `x` left by `n` bits, for `n` from 1 to 31. -/
@[inline] def rotl (x : UInt32) (n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

/-- The big-endian 32-bit word at `i` in `bytes`. -/
@[inline] def wordAt (bytes : ByteArray) (i : Nat) : UInt32 :=
  (bytes.get! i).toUInt32 <<< 24 ||| (bytes.get! (i + 1)).toUInt32 <<< 16 |||
    (bytes.get! (i + 2)).toUInt32 <<< 8 ||| (bytes.get! (i + 3)).toUInt32

/-- The `width` low bytes of `n`, most significant first. -/
def beBytes (width n : Nat) : ByteArray :=
  ⟨(List.range width).reverse.map (fun i => (n / 256 ^ i).toUInt8) |>.toArray⟩

/--
The message padded to a whole number of 64-byte blocks: a `1` bit, zeros, and the message's length
in bits as 64 bits, so that the length is a multiple of 64 bytes (FIPS 180-4 §5.1.1).
-/
def pad (message : ByteArray) : ByteArray :=
  let zeros := (119 - message.size % 64) % 64
  message ++ ⟨#[0x80]⟩ ++ ⟨Array.replicate zeros 0⟩ ++ beBytes 8 (message.size * 8)

/-- The hash state: five 32-bit words. -/
abbrev State := UInt32 × UInt32 × UInt32 × UInt32 × UInt32

/-- The initial hash value (FIPS 180-4 §5.3.1). -/
def initial : State := (0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0)

/-- Processes the 64-byte block at `offset` (FIPS 180-4 §6.1.2). -/
def block (state : State) (bytes : ByteArray) (offset : Nat) : State := Id.run do
  let mut w : Array UInt32 := Array.emptyWithCapacity 80
  for t in [0:16] do
    w := w.push (wordAt bytes (offset + 4 * t))
  for t in [16:80] do
    w := w.push (rotl (w[t - 3]! ^^^ w[t - 8]! ^^^ w[t - 14]! ^^^ w[t - 16]!) 1)
  let (h0, h1, h2, h3, h4) := state
  let mut a := h0
  let mut b := h1
  let mut c := h2
  let mut d := h3
  let mut e := h4
  for t in [0:80] do
    let (f, k) :=
      if t < 20 then ((b &&& c) ||| (~~~b &&& d), (0x5A827999 : UInt32))
      else if t < 40 then (b ^^^ c ^^^ d, 0x6ED9EBA1)
      else if t < 60 then ((b &&& c) ||| (b &&& d) ||| (c &&& d), 0x8F1BBCDC)
      else (b ^^^ c ^^^ d, 0xCA62C1D6)
    let temp := rotl a 5 + f + e + k + w[t]!
    e := d
    d := c
    c := rotl b 30
    b := a
    a := temp
  return (h0 + a, h1 + b, h2 + c, h3 + d, h4 + e)

/-- The 20-byte SHA-1 digest of `message`. -/
def hash (message : ByteArray) : ByteArray := Id.run do
  let padded := pad message
  let mut state := initial
  for i in [0:padded.size / 64] do
    state := block state padded (64 * i)
  let (h0, h1, h2, h3, h4) := state
  return [h0, h1, h2, h3, h4].foldl (fun acc h => acc ++ beBytes 4 h.toNat) .empty

end Updraft.WebSocket.Sha1
