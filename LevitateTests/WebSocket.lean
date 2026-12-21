module

public import Updraft.WebSocket
public import LevitateTests.Harness

/-!
# WebSocket frame tests

The examples of RFC 6455 §5.7, truncated input, the framing errors, and round trips.
-/

public section

namespace LevitateTests.WebSocket

open Updraft.WebSocket

/-- Results compare by their values or errors. -/
instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

/-- Bytes from a list. -/
def bytes (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

/-- `"Hello"`. -/
def hello : ByteArray := "Hello".toUTF8

/-- The masking key of the RFC's examples. -/
def rfcKey : UInt32 := 0x37fa213d

/-- The decoded frame and its size, or the error, as something comparable. -/
def decoded (config : DecodeConfig) (b : ByteArray) : Except Error (Option (Frame × Nat)) :=
  decode config b

/-- How a server decodes. -/
def server : DecodeConfig := {}

/-- How a client decodes. -/
def client : DecodeConfig := { role := .client }

/-- The RFC 6455 §5.7 examples, both ways. -/
def rfcExamples : TestM Unit := do
  let unmaskedText := bytes [0x81, 0x05, 0x48, 0x65, 0x6c, 0x6c, 0x6f]
  let maskedText := bytes [0x81, 0x85, 0x37, 0xfa, 0x21, 0x3d, 0x7f, 0x9f, 0x4d, 0x51, 0x58]
  checkEq "an unmasked text frame encodes as in the RFC"
    (encode { opcode := .text, payload := hello }).data unmaskedText.data
  checkEq "a masked text frame encodes as in the RFC"
    (encode { opcode := .text, payload := hello } (some rfcKey)).data maskedText.data
  checkEq "a client decodes the unmasked text frame" (decoded client unmaskedText)
    (.ok (some ({ opcode := .text, payload := hello }, 7)))
  checkEq "a server decodes the masked text frame" (decoded server maskedText)
    (.ok (some ({ opcode := .text, payload := hello }, 11)))
  let first := bytes [0x01, 0x03, 0x48, 0x65, 0x6c]
  let second := bytes [0x80, 0x02, 0x6c, 0x6f]
  checkEq "the first fragment encodes as in the RFC"
    (encode { fin := false, opcode := .text, payload := "Hel".toUTF8 }).data first.data
  checkEq "the last fragment encodes as in the RFC"
    (encode { opcode := .continuation, payload := "lo".toUTF8 }).data second.data
  checkEq "the first fragment decodes before the second" (decode client (first ++ second))
    (.ok (some ({ fin := false, opcode := .text, payload := "Hel".toUTF8 }, 5)))
  checkEq "fragments decode one after another" (decode client ((first ++ second).extract 5 9))
    (.ok (some ({ opcode := .continuation, payload := "lo".toUTF8 }, 4)))
  checkEq "an unmasked ping encodes as in the RFC"
    (encode { opcode := .ping, payload := hello }).data
    #[0x89, 0x05, 0x48, 0x65, 0x6c, 0x6c, 0x6f]
  checkEq "a masked pong encodes as in the RFC"
    (encode { opcode := .pong, payload := hello } (some rfcKey)).data
    #[0x8a, 0x85, 0x37, 0xfa, 0x21, 0x3d, 0x7f, 0x9f, 0x4d, 0x51, 0x58]
  let p256 := ByteArray.mk (Array.replicate 256 7)
  checkEq "a 256-byte payload has a 16-bit length"
    ((encode { opcode := .binary, payload := p256 }).extract 0 4).data #[0x82, 0x7E, 0x01, 0x00]
  let p64k := ByteArray.mk (Array.replicate 65536 7)
  checkEq "a 64 KiB payload has a 64-bit length"
    ((encode { opcode := .binary, payload := p64k }).extract 0 10).data
    #[0x82, 0x7F, 0, 0, 0, 0, 0, 1, 0, 0]

/-- Every proper prefix of a frame asks for more bytes. -/
def truncated : TestM Unit := do
  for (name, frame) in [("short", { opcode := .text, payload := hello : Frame }),
      ("16-bit", { opcode := .binary, payload := ByteArray.mk (Array.replicate 300 1) }),
      ("64-bit", { opcode := .binary, payload := ByteArray.mk (Array.replicate 70000 1) })] do
    let wire := encode frame (some rfcKey)
    let prefixes := [0, 1, 2, 3, 5, 9, 13, wire.size - 1].filter (· < wire.size)
    check s!"every prefix of a {name} frame asks for more"
      (prefixes.all fun n => decode server (wire.extract 0 n) matches .ok none)
    checkEq s!"a {name} frame round-trips" (decode server wire) (.ok (some (frame, wire.size)))

/-- The framing errors. -/
def errors : TestM Unit := do
  checkEq "a reserved opcode is rejected" (decoded client (bytes [0x83, 0x00]))
    (.error (.reservedOpcode 3))
  checkEq "an RSV bit without an extension is rejected" (decoded client (bytes [0xC1, 0x00]))
    (.error (.reservedBits 4))
  check "an RSV bit an extension allows is accepted"
    (decode { client with allowedRsv := 4 } (bytes [0xC1, 0x00]) matches .ok (some _))
  checkEq "a server rejects an unmasked frame" (decoded server (bytes [0x81, 0x00]))
    (.error .unmasked)
  checkEq "a client rejects a masked frame" (decoded client (bytes [0x81, 0x80, 0, 0, 0, 0]))
    (.error .masked)
  checkEq "a fragmented control frame is rejected" (decoded client (bytes [0x09, 0x00]))
    (.error .fragmentedControl)
  checkEq "a control frame over 125 bytes is rejected"
    (decoded client (bytes [0x89, 0x7E, 0x00, 0x7E])) (.error (.controlTooLong 126))
  checkEq "a 16-bit length under 126 is rejected"
    (decoded client (bytes [0x82, 0x7E, 0x00, 0x05])) (.error (.nonMinimalLength 5))
  checkEq "a 64-bit length under 65536 is rejected"
    (decoded client (bytes [0x82, 0x7F, 0, 0, 0, 0, 0, 0, 0x01, 0x00])) (.error (.nonMinimalLength 256))
  checkEq "a 64-bit length with its top bit set is rejected"
    (decoded client (bytes [0x82, 0x7F, 0x80, 0, 0, 0, 0, 0, 0, 0])) (.error .lengthTooLong)
  checkEq "a payload over the limit is rejected before it arrives"
    (decode { client with maxPayload := 100 } (bytes [0x82, 0x7E, 0x01, 0x00]))
    (.error (.tooLarge 256))

/-- Close payloads. -/
def closes : TestM Unit := do
  checkEq "a close payload carries its code and reason" (closePayload 1000 "bye").data
    #[0x03, 0xE8, 0x62, 0x79, 0x65]
  checkEq "a close payload parses" (parseClosePayload (closePayload 1001 "away"))
    (.ok (some (1001, "away")))
  checkEq "an empty close payload has no code" (parseClosePayload .empty) (.ok none)
  check "a one-byte close payload is invalid" (parseClosePayload (bytes [3]) matches .error _)
  check "close codes for local reporting or outside the defined ranges are invalid"
    ([999, 1004, 1005, 1006, 1015, 5000].all fun code =>
      parseClosePayload (closePayload code) matches .error _)
  checkEq "masking twice gives back the payload" (applyMask rfcKey (applyMask rfcKey hello)).data
    hello.data

/-- Run every WebSocket test. -/
def all : TestM Unit := do
  rfcExamples
  truncated
  errors
  closes

end LevitateTests.WebSocket
