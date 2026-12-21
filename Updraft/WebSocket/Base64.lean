module

/-!
# Base64

The base64 encoding of RFC 4648 §4, with padding: the WebSocket opening handshake carries its key
and accept values in it (RFC 6455 §4.2.1, §4.2.2). Pure, with no I/O.

Bytes are encoded three at a time, as four symbols of six bits each. A last group of one or two
bytes is encoded as two or three symbols, padded with `=` to four.

Decoding is strict, so that a value has one encoding: it accepts only whole groups of four
symbols from the alphabet, padding only in the last group, and no set bits in a padded group past
the bytes it carries.

`decode?_encode` proves that decoding gives back what was encoded.
-/

public section

namespace Updraft.WebSocket.Base64

/-- The symbol for a six-bit value, below 64. -/
def symbol (v : Nat) : Char :=
  if v < 26 then Char.ofNat ('A'.toNat + v)
  else if v < 52 then Char.ofNat ('a'.toNat + (v - 26))
  else if v < 62 then Char.ofNat ('0'.toNat + (v - 52))
  else if v == 62 then '+'
  else '/'

/-- The six-bit value of a symbol, or `none` for a character outside the alphabet. -/
def value? (c : Char) : Option Nat :=
  if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 'A'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 'a'.toNat + 26)
  else if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat + 52)
  else if c == '+' then some 62
  else if c == '/' then some 63
  else none

/-- Encodes bytes as symbols, three bytes to four symbols. -/
def encodeList : List UInt8 → List Char
  | a :: b :: c :: rest =>
    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
    symbol (n / 262144) :: symbol (n / 4096 % 64) :: symbol (n / 64 % 64) :: symbol (n % 64) ::
      encodeList rest
  | [a, b] =>
    let n := (a.toNat * 256 + b.toNat) * 4
    [symbol (n / 4096), symbol (n / 64 % 64), symbol (n % 64), '=']
  | [a] =>
    let n := a.toNat * 16
    [symbol (n / 64), symbol (n % 64), '=', '=']
  | [] => []

/-- The bytes of a group of four symbols with no padding. -/
def decodeGroup (c0 c1 c2 c3 : Char) : Option (List UInt8) := do
  let n := (← value? c0) * 262144 + (← value? c1) * 4096 + (← value? c2) * 64 + (← value? c3)
  return [(n / 65536).toUInt8, (n / 256 % 256).toUInt8, (n % 256).toUInt8]

/-- The two bytes of a group of three symbols and padding, or `none` if a padding bit is set. -/
def decodeGroup2 (c0 c1 c2 : Char) : Option (List UInt8) := do
  let n := (← value? c0) * 4096 + (← value? c1) * 64 + (← value? c2)
  if n % 4 != 0 then none
  return [(n / 4 / 256).toUInt8, (n / 4 % 256).toUInt8]

/-- The byte of a group of two symbols and padding, or `none` if a padding bit is set. -/
def decodeGroup1 (c0 c1 : Char) : Option (List UInt8) := do
  let n := (← value? c0) * 64 + (← value? c1)
  if n % 16 != 0 then none
  return [(n / 16).toUInt8]

/-- Decodes symbols to bytes, or `none` if they are not a strict encoding. -/
def decodeList : List Char → Option (List UInt8)
  | [] => some []
  | c0 :: c1 :: c2 :: c3 :: rest =>
    if rest.isEmpty && c3 == '=' then
      if c2 == '=' then decodeGroup1 c0 c1 else decodeGroup2 c0 c1 c2
    else do
      let group ← decodeGroup c0 c1 c2 c3
      let tail ← decodeList rest
      return group ++ tail
  | _ => none

/-- The base64 encoding of `bytes`. -/
def encode (bytes : ByteArray) : String :=
  String.ofList (encodeList bytes.data.toList)

/-- The bytes `s` encodes, or `none` if it is not a strict base64 encoding. -/
def decode? (s : String) : Option ByteArray :=
  (decodeList s.toList).map fun bytes => ⟨bytes.toArray⟩

/-! ## Proofs -/

/-- Every six-bit value's symbol reads back. -/
theorem value?_symbol_aux : ∀ v, v < 64 → value? (symbol v) = some v := by
  decide

/-- Every six-bit value's symbol reads back. -/
theorem value?_symbol {v : Nat} (h : v < 64) : value? (symbol v) = some v :=
  value?_symbol_aux v h

/-- No symbol is padding. -/
theorem symbol_ne_pad {v : Nat} (h : v < 64) : symbol v ≠ '=' := by
  intro heq
  have := value?_symbol h
  rw [heq] at this
  simp [value?] at this

/-- A group of three bytes decodes to itself. -/
theorem decodeGroup_encode (a b c : UInt8) :
    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
    decodeGroup (symbol (n / 262144)) (symbol (n / 4096 % 64)) (symbol (n / 64 % 64))
      (symbol (n % 64)) = some [a, b, c] := by
  intro n
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have h0 : n / 262144 < 64 := by omega
  simp only [decodeGroup, value?_symbol h0, value?_symbol (Nat.mod_lt _ (by decide : 64 > 0)),
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
  have e : (n / 262144) * 262144 + (n / 4096 % 64) * 4096 + (n / 64 % 64) * 64 + n % 64 = n := by
    omega
  rw [e]
  have e1 : n / 65536 = a.toNat := by omega
  have e2 : n / 256 % 256 = b.toNat := by omega
  have e3 : n % 256 = c.toNat := by omega
  simp [e1, e2, e3]

/-- A last group of two bytes decodes to itself. -/
theorem decodeGroup2_encode (a b : UInt8) :
    let n := (a.toNat * 256 + b.toNat) * 4
    decodeGroup2 (symbol (n / 4096)) (symbol (n / 64 % 64)) (symbol (n % 64)) = some [a, b] := by
  intro n
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have h0 : n / 4096 < 64 := by omega
  simp only [decodeGroup2, value?_symbol h0, value?_symbol (Nat.mod_lt _ (by decide : 64 > 0)),
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  have e : (n / 4096) * 4096 + (n / 64 % 64) * 64 + n % 64 = n := by omega
  rw [e]
  have em : n % 4 = 0 := by omega
  have e1 : n / 4 / 256 = a.toNat := by omega
  have e2 : n / 4 % 256 = b.toNat := by omega
  simp [em, e1, e2]

/-- A last group of one byte decodes to itself. -/
theorem decodeGroup1_encode (a : UInt8) :
    let n := a.toNat * 16
    decodeGroup1 (symbol (n / 64)) (symbol (n % 64)) = some [a] := by
  intro n
  have ha := a.toNat_lt
  have h0 : n / 64 < 64 := by omega
  simp only [decodeGroup1, value?_symbol h0, value?_symbol (Nat.mod_lt _ (by decide : 64 > 0)),
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  have e : (n / 64) * 64 + n % 64 = n := by omega
  rw [e]
  have em : n % 16 = 0 := by omega
  have e1 : n / 16 = a.toNat := by omega
  simp [em, e1]

/-- Decoding the symbols of some bytes gives back the bytes. -/
theorem decodeList_encodeList (bytes : List UInt8) :
    decodeList (encodeList bytes) = some bytes := by
  match bytes with
  | a :: b :: c :: rest =>
    have ih := decodeList_encodeList rest
    have hlt : (a.toNat * 65536 + b.toNat * 256 + c.toNat) % 64 < 64 := Nat.mod_lt _ (by decide)
    have hne : (symbol ((a.toNat * 65536 + b.toNat * 256 + c.toNat) % 64) == '=') = false := by
      simp [symbol_ne_pad hlt]
    simp only [encodeList, decodeList, hne, Bool.and_false, Bool.false_eq_true, ite_false,
      decodeGroup_encode, ih, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rfl
  | [a, b] =>
    simp only [encodeList, decodeList, List.isEmpty_nil, beq_self_eq_true, Bool.and_self,
      ite_true]
    have hlt : (a.toNat * 256 + b.toNat) * 4 % 64 < 64 := Nat.mod_lt _ (by decide)
    simp only [beq_iff_eq, symbol_ne_pad hlt, ite_false, decodeGroup2_encode]
  | [a] =>
    simp only [encodeList, decodeList, List.isEmpty_nil, beq_self_eq_true, Bool.and_self,
      ite_true, decodeGroup1_encode]
  | [] => rfl

/-- Decoding the encoding of some bytes gives back the bytes. -/
theorem decode?_encode (bytes : ByteArray) : decode? (encode bytes) = some bytes := by
  simp only [decode?, encode, String.toList_ofList, decodeList_encodeList, Option.map_some]

end Updraft.WebSocket.Base64
