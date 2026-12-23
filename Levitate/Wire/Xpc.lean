module

public import Levitate.Wire.Bytes
public import Levitate.Wire.Frame

/-!
# XPC messages

RemoteXPC carries XPC messages over HTTP/2 DATA frames. A message is a 24-byte wrapper header (a
magic, flags, the body's length and a message identifier) then an optional body: an object
header (a magic and a version) and one XPC value. Every integer is little-endian.

A value is a 32-bit type then its contents, padded to four bytes: strings and dictionary keys end
with a NUL, and arrays and dictionaries give their byte length and count before their elements.
-/

public section

namespace Levitate.Wire.Xpc

open Levitate.Wire.Bytes

/-! ## Little-endian integers -/

/-- The bytes of `x`, least significant first. -/
def le64 (x : UInt64) : List UInt8 :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8,
   (x >>> 32).toUInt8, (x >>> 40).toUInt8, (x >>> 48).toUInt8, (x >>> 56).toUInt8]

/-- The integer whose bytes, least significant first, are given. -/
def ofLE64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  (b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 + b4.toNat * 2 ^ 32 +
    b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56).toUInt64

/-- Reading back the little-endian bytes of `x` gives `x`. -/
theorem ofLE64_le64 (x : UInt64) :
    ofLE64 x.toUInt8 (x >>> 8).toUInt8 (x >>> 16).toUInt8 (x >>> 24).toUInt8
      (x >>> 32).toUInt8 (x >>> 40).toUInt8 (x >>> 48).toUInt8 (x >>> 56).toUInt8 = x := by
  apply UInt64.toNat.inj
  have hx := x.toNat_lt
  simp [ofLE64, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-- The bytes of `x`, least significant first. -/
def le32 (x : UInt32) : List UInt8 :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]

/-! ## The wrapper -/

/-- The wrapper's magic. -/
def wrapperMagic : UInt32 := 0x29b00b92

/-- The longest body levitate accepts: 16 MiB. -/
def maxBody : Nat := 16 * 1024 * 1024

/-- What a wrapper header carries besides the body's length. -/
structure Header where
  /-- The message's flags. -/
  flags : UInt32
  /-- The message's identifier. -/
  messageId : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- The wrapper header for a body of `n` bytes. -/
def header (h : Header) (n : Nat) : ByteArray :=
  ⟨(le32 wrapperMagic ++ le32 h.flags ++ le64 n.toUInt64 ++ le64 h.messageId).toArray⟩

/-- Read a 24-byte wrapper header. -/
def parseHeader (b : ByteArray) : Except FrameError (Header × Nat) :=
  match b.data.toList with
  | [m0, m1, m2, m3, f0, f1, f2, f3, s0, s1, s2, s3, s4, s5, s6, s7,
     i0, i1, i2, i3, i4, i5, i6, i7] =>
    if ofLE m0 m1 m2 m3 = wrapperMagic then
      let n := (ofLE64 s0 s1 s2 s3 s4 s5 s6 s7).toNat
      if maxBody < n then .error (.tooLarge n maxBody)
      else .ok ({ flags := ofLE f0 f1 f2 f3, messageId := ofLE64 i0 i1 i2 i3 i4 i5 i6 i7 }, n)
    else .error .badMagic
  | _ => .error (.lengthTooSmall b.size)

/-- XPC wrapper framing. -/
def framing : Framing Header where
  headerSize := 24
  maxPayload := maxBody
  header := header
  parseHeader := parseHeader
  headerSize_pos := by decide
  size_header _ _ := rfl
  parseHeader_header h n hn := by
    have hlt : n < 2 ^ 64 := by simp only [maxBody] at hn; omega
    have hn64 : n.toUInt64.toNat = n := by
      simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    simp only [parseHeader, header, le32, le64, List.cons_append, List.nil_append,
      List.toList_toArray, ofLE_le32, ofLE64_le64, hn64, ↓reduceIte]
    simp only [show ¬(maxBody < n) by omega, ↓reduceIte]
  le_of_parseHeader b h n hp := by
    simp only [parseHeader] at hp
    split at hp
    · split at hp
      · split at hp
        · cases hp
        · cases hp; omega
      · cases hp
    · cases hp

/-- Message flags. Every message carries this one. -/
def flagAlwaysSet : UInt32 := 0x1
/-- The message carries data. -/
def flagData : UInt32 := 0x100
/-- Opens a file-transfer channel; RemoteXPC's handshake sends it on the root channel. -/
def flagFileOpen : UInt32 := 0x200
/-- The sender wants a reply. -/
def flagWantingReply : UInt32 := 0x10000
/-- The message is a reply. -/
def flagReply : UInt32 := 0x20000
/-- Starts the reply channel in RemoteXPC's handshake. -/
def flagInitHandshake : UInt32 := 0x400000

/-! ## Values -/

/-- An XPC value. -/
inductive Value where
  /-- No value. -/
  | null
  /-- A boolean. -/
  | bool (b : Bool)
  /-- A signed 64-bit integer. -/
  | int64 (n : Int64)
  /-- An unsigned 64-bit integer. -/
  | uint64 (n : UInt64)
  /-- A double. -/
  | double (f : Float)
  /-- A date, in nanoseconds since 1970-01-01 UTC. -/
  | date (ns : Int64)
  /-- Bytes. -/
  | data (b : ByteArray)
  /-- A string without NUL characters. -/
  | string (s : String)
  /-- A 16-byte UUID. -/
  | uuid (b : ByteArray)
  /-- An array. -/
  | array (xs : Array Value)
  /-- A dictionary, in the order its entries were sent. -/
  | dict (entries : Array (String × Value))
  /-- A file transfer: its message identifier and a description of it. -/
  | fileTransfer (messageId : UInt64) (inner : Value)
  deriving Inhabited

/-- Value types. -/
def typeNull : UInt32 := 0x1000
/-- A boolean. -/
def typeBool : UInt32 := 0x2000
/-- A signed integer. -/
def typeInt64 : UInt32 := 0x3000
/-- An unsigned integer. -/
def typeUInt64 : UInt32 := 0x4000
/-- A double. -/
def typeDouble : UInt32 := 0x5000
/-- A date. -/
def typeDate : UInt32 := 0x7000
/-- Bytes. -/
def typeData : UInt32 := 0x8000
/-- A string. -/
def typeString : UInt32 := 0x9000
/-- A UUID. -/
def typeUuid : UInt32 := 0xa000
/-- An array. -/
def typeArray : UInt32 := 0xe000
/-- A dictionary. -/
def typeDict : UInt32 := 0xf000
/-- A file transfer. -/
def typeFileTransfer : UInt32 := 0x1a000

/-- The object header's magic. -/
def objectMagic : UInt32 := 0x42133742
/-- The object format's version. -/
def objectVersion : UInt32 := 5

/-- The deepest nesting levitate reads or writes. -/
def maxDepth : Nat := 64

namespace Value

/-- A value at `key` in a dictionary. -/
def get? (v : Value) (key : String) : Option Value :=
  match v with
  | .dict entries => (entries.find? (·.1 == key)).map (·.2)
  | _ => none

/-- How many zero bytes pad `n` bytes to a multiple of four. -/
def padding (n : Nat) : Nat := (4 - n % 4) % 4

/-- `out` then the bytes of `x`, least significant first. -/
private def push32 (out : ByteArray) (x : UInt32) : ByteArray :=
  (((out.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8

/-- `out` then the bytes of `x`, least significant first. -/
private def push64 (out : ByteArray) (x : UInt64) : ByteArray :=
  push32 (push32 out x.toUInt32) (x >>> 32).toUInt32

/-- `out` then `n` zero bytes. -/
private def pushZeros (out : ByteArray) : Nat → ByteArray
  | 0 => out
  | n + 1 => pushZeros (out.push 0) n

/-- `out` with the four bytes at `pos` replaced by those of `x`, least significant first. -/
private def set32 (out : ByteArray) (pos : Nat) (x : UInt32) : ByteArray :=
  (((out.set! pos x.toUInt8).set! (pos + 1) (x >>> 8).toUInt8).set! (pos + 2)
    (x >>> 16).toUInt8).set! (pos + 3) (x >>> 24).toUInt8

/-- `out` then a NUL-terminated string, padded. -/
private def pushCString (out : ByteArray) (s : String) : Except String ByteArray := do
  if s.any (· == '\x00') then throw s!"XPC string with a NUL: {s.quote}"
  return pushZeros ((out ++ s.toUTF8).push 0) (padding (s.utf8ByteSize + 1))

/-- `out` then the bytes of a value. Appending to one buffer keeps encoding linear in the size of
the value: a large `data` value is copied once, not built a byte at a time. An array or a
dictionary gives its byte length before its elements, so the length is written as zero and set
once the elements are in place. -/
def encodeInto (out : ByteArray) : Nat → Value → Except String ByteArray
  | 0, _ => throw "XPC value nested too deeply"
  | _ + 1, .null => return push32 out typeNull
  | _ + 1, .bool b => return push32 (push32 out typeBool) (if b then 1 else 0)
  | _ + 1, .int64 n => return push64 (push32 out typeInt64) n.toUInt64
  | _ + 1, .uint64 n => return push64 (push32 out typeUInt64) n
  | _ + 1, .double f => return push64 (push32 out typeDouble) f.toBits
  | _ + 1, .date ns => return push64 (push32 out typeDate) ns.toUInt64
  | _ + 1, .data b =>
    return pushZeros (push32 (push32 out typeData) b.size.toUInt32 ++ b) (padding b.size)
  | _ + 1, .string s =>
    pushCString (push32 (push32 out typeString) (s.utf8ByteSize + 1).toUInt32) s
  | _ + 1, .uuid b => do
    unless b.size == 16 do throw s!"XPC UUID of {b.size} bytes"
    return push32 out typeUuid ++ b
  | d + 1, .array xs => do
    let lengthAt := out.size + 4
    let mut out := push32 (push32 (push32 out typeArray) 0) xs.size.toUInt32
    let start := out.size
    for x in xs do
      out ← encodeInto out d x
    -- An array's length counts its elements only.
    return set32 out lengthAt (out.size - start).toUInt32
  | d + 1, .dict entries => do
    let lengthAt := out.size + 4
    let mut out := push32 (push32 (push32 out typeDict) 0) entries.size.toUInt32
    let start := out.size
    for (k, v) in entries do
      out ← encodeInto (← pushCString out k) d v
    -- A dictionary's length counts its entries and the four bytes of their count.
    return set32 out lengthAt (out.size - start + 4).toUInt32
  | d + 1, .fileTransfer id inner =>
    encodeInto (push64 (push32 out typeFileTransfer) id) d inner

/-- The bytes of a value nested at most `depth` deep. -/
def encode (depth : Nat) (v : Value) : Except String ByteArray :=
  encodeInto .empty depth v

/-- A reader over a byte array: the position of the next byte. -/
abbrev Reader := StateT Nat (Except String)

/-- Take `n` bytes. -/
private def take (b : ByteArray) (n : Nat) : Reader ByteArray := do
  let pos ← get
  if b.size < pos + n then throw "XPC value ends early"
  set (pos + n)
  return b.extract pos (pos + n)

/-- Take a 32-bit integer. -/
private def u32 (b : ByteArray) : Reader UInt32 := do
  let x ← take b 4
  return ofLE x[0]! x[1]! x[2]! x[3]!

/-- Take a 64-bit integer. -/
private def u64 (b : ByteArray) : Reader UInt64 := do
  let x ← take b 8
  return ofLE64 x[0]! x[1]! x[2]! x[3]! x[4]! x[5]! x[6]! x[7]!

/-- Skip the padding after `n` bytes. -/
private def pad (b : ByteArray) (n : Nat) : Reader Unit :=
  discard (take b (padding n))

/-- Take a NUL-terminated, padded string. -/
private def cStr (b : ByteArray) : Reader String := do
  let start ← get
  let mut i := start
  while i < b.size && b[i]! != 0 do i := i + 1
  if i ≥ b.size then throw "XPC string without a NUL"
  let some s := String.fromUTF8? (b.extract start i) | throw "XPC string is not UTF-8"
  set (i + 1)
  pad b (i + 1 - start)
  return s

/-- Read a value. -/
def decode (b : ByteArray) : Nat → Reader Value
  | 0 => throw "XPC value nested too deeply"
  | d + 1 => do
    let ty ← u32 b
    if ty == typeNull then return .null
    else if ty == typeBool then
      let x ← take b 4
      return .bool (x[0]! != 0)
    else if ty == typeInt64 then return .int64 (← u64 b).toInt64
    else if ty == typeUInt64 then return .uint64 (← u64 b)
    else if ty == typeDouble then return .double (Float.ofBits (← u64 b))
    else if ty == typeDate then return .date (← u64 b).toInt64
    else if ty == typeData then
      let n := (← u32 b).toNat
      let x ← take b n
      pad b n
      return .data x
    else if ty == typeString then
      let n := (← u32 b).toNat
      if n == 0 then throw "XPC string of length 0"
      let x ← take b n
      pad b n
      unless x[n - 1]! == 0 do throw "XPC string without its NUL"
      let some s := String.fromUTF8? (x.extract 0 (n - 1)) | throw "XPC string is not UTF-8"
      return .string s
    else if ty == typeUuid then return .uuid (← take b 16)
    else if ty == typeArray then
      discard (u32 b)
      let count := (← u32 b).toNat
      let mut xs := #[]
      for _ in [0:count] do xs := xs.push (← decode b d)
      return .array xs
    else if ty == typeDict then
      discard (u32 b)
      let count := (← u32 b).toNat
      let mut entries := #[]
      for _ in [0:count] do
        let k ← cStr b
        entries := entries.push (k, ← decode b d)
      return .dict entries
    else if ty == typeFileTransfer then
      let id ← u64 b
      return .fileTransfer id (← decode b d)
    else throw s!"XPC value of unknown type 0x{String.ofList (Nat.toDigits 16 ty.toNat)}"

/-- A readable rendering, for logs. -/
partial def render (v : Value) (indent : String := "") : String :=
  let next := indent ++ "  "
  match v with
  | .null => "null"
  | .bool b => toString b
  | .int64 n => toString n
  | .uint64 n => toString n
  | .double f => toString f
  | .date ns => s!"date {ns}"
  | .data b => s!"<{b.size} bytes>"
  | .string s => s.quote
  | .uuid b => "uuid " ++ String.join (b.data.toList.map fun x =>
      let h := String.ofList (Nat.toDigits 16 x.toNat)
      if h.length == 1 then "0" ++ h else h)
  | .array xs =>
    if xs.isEmpty then "[]" else
    "[\n" ++ String.intercalate ",\n" (xs.toList.map fun x => next ++ render x next) ++
      "\n" ++ indent ++ "]"
  | .dict entries =>
    if entries.isEmpty then "{}" else
    "{\n" ++ String.intercalate ",\n" (entries.toList.map fun (k, x) =>
      next ++ k.quote ++ ": " ++ render x next) ++ "\n" ++ indent ++ "}"
  | .fileTransfer id inner => s!"file transfer {id} {render inner indent}"

end Value

/-! ## Messages -/

/-- An XPC message. -/
structure Message where
  /-- The message's flags. -/
  flags : UInt32
  /-- The message's identifier. -/
  messageId : UInt64
  /-- The message's value, if it has one. -/
  body : Option Value

/-- The bytes of a message. -/
def Message.encode (m : Message) : Except String ByteArray := do
  let body ← match m.body with
    | none => pure .empty
    | some v => v.encodeInto (Value.push32 (Value.push32 .empty objectMagic) objectVersion) maxDepth
  (framing.encode { flags := m.flags, messageId := m.messageId } body).mapError
    fun e => s!"XPC message: {repr e}"

/-- Read a message from a wrapper frame. -/
def Message.decode (h : Header) (payload : ByteArray) : Except String Message := do
  if payload.isEmpty then return { flags := h.flags, messageId := h.messageId, body := none }
  let (header, value) ← ((do
      let magic ← Value.u32 payload
      let version ← Value.u32 payload
      let v ← Value.decode payload maxDepth
      return ((magic, version), v)) : Value.Reader _).run' 0
  unless header.1 == objectMagic do throw "XPC object with a bad magic"
  unless header.2 == objectVersion do throw s!"XPC object of version {header.2}"
  return { flags := h.flags, messageId := h.messageId, body := some value }

end Levitate.Wire.Xpc
