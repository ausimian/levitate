module

public import Updraft.WebSocket
public import LevitateTests.Harness

/-!
# WebSocket protocol tests

Frames: the examples of RFC 6455 §5.7, truncated input, the framing errors, and round trips. SHA-1
and base64 against their standard vectors, and the handshake's accept value. The session machine:
reassembly, control frames, and the closing handshake.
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

/-- The lowercase hex digits of `bytes`. -/
def hex (bytes : ByteArray) : String :=
  String.join <| bytes.toList.map fun b =>
    let digits := Nat.toDigits 16 b.toNat
    String.ofList (if digits.length < 2 then '0' :: digits else digits)

/-- SHA-1 against the vectors of FIPS 180-2 Appendix A and RFC 3174 §7.3. -/
def sha1 : TestM Unit := do
  let vectors := [
    ("abc", "a9993e364706816aba3e25717850c26c9cd0d89d"),
    ("", "da39a3ee5e6b4b0d3255bfef95601890afd80709"),
    ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
      "84983e441c3bd26ebaae4aa1f95129e5e54670f1"),
    (String.join (List.replicate 10 "0123456701234567012345670123456701234567012345670123456701234567"),
      "dea356a2cddd90c7a7ecedc5ebb563934f460452")]
  for (message, digest) in vectors do
    checkEq s!"SHA-1 of a {message.length}-byte message" (hex (Sha1.hash message.toUTF8)) digest
  checkEq "SHA-1 of a million a's" (hex (Sha1.hash (ByteArray.mk (Array.replicate 1000000 97))))
    "34aa973cd4c4daa4f61eeb2bdbad27316534016f"
  -- Messages whose padding ends a block exactly, or needs a block of its own.
  for size in [55, 56, 63, 64, 65] do
    checkEq s!"SHA-1 pads a {size}-byte message to whole blocks"
      ((Sha1.pad (ByteArray.mk (Array.replicate size 0))).size % 64) 0

/-- Base64 against the vectors of RFC 4648 §10, and the encodings strict decoding refuses. -/
def base64 : TestM Unit := do
  let vectors := [("", ""), ("f", "Zg=="), ("fo", "Zm8="), ("foo", "Zm9v"), ("foob", "Zm9vYg=="),
    ("fooba", "Zm9vYmE="), ("foobar", "Zm9vYmFy")]
  for (plain, encoded) in vectors do
    checkEq s!"base64 encodes {plain.quote}" (Base64.encode plain.toUTF8) encoded
    checkEq s!"base64 decodes {encoded.quote}" ((Base64.decode? encoded).map (·.data))
      (some plain.toUTF8.data)
  let all := ByteArray.mk ((List.range 256).map (·.toUInt8)).toArray
  checkEq "base64 round-trips every byte value" ((Base64.decode? (Base64.encode all)).map (·.data))
    (some all.data)
  for bad in ["Zg", "Zg=", "Zh==", "Zm9=", "Zg==Zg==", "Z===", "====", "Zm9v!", "Zm 9v", "Zm9v\n"] do
    check s!"base64 refuses {bad.quote}" (Base64.decode? bad).isNone

/-- The handshake's key and accept values: the RFC 6455 §1.3 example. -/
def accept : TestM Unit := do
  checkEq "the accept value of the RFC's key" (acceptKey "dGhlIHNhbXBsZSBub25jZQ==")
    "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="
  check "the RFC's key is valid" (isValidKey "dGhlIHNhbXBsZSBub25jZQ==")
  check "a key of 15 bytes is invalid" !(isValidKey (Base64.encode (ByteArray.mk (Array.replicate 15 1))))
  check "a key of 17 bytes is invalid" !(isValidKey (Base64.encode (ByteArray.mk (Array.replicate 17 1))))
  check "a key that is not base64 is invalid" !(isValidKey "not a key at all!!!!!!==")

/-- A client's frame, masked. -/
def clientFrame (frame : Frame) : ByteArray := encode frame (some rfcKey)

/-- What a step says, as something comparable. -/
def stepName : Machine.Step → String
  | .more => "more"
  | .message (.text t) => s!"text {t}"
  | .message (.binary b) =>
    if b.size ≤ 64 then s!"binary {b.data}" else s!"binary of {b.size} bytes, hash {hash b}"
  | .send f => s!"send {repr f.opcode} {f.payload.data}"
  | .skip => "skip"
  | .closed code reason reply =>
    s!"closed {code} {reason.quote} {reply.map fun f => (repr f.opcode, f.payload.data)}"
  | .failed code _ reply => s!"failed {code} {reply.map fun f => (repr f.opcode, f.payload.data)}"

/-- Feeds `bytes` to the machine, then steps until it asks for more, naming every step. -/
partial def run (m : Machine) (bytes : ByteArray) : Machine × Array String :=
  go (m.feed bytes) #[]
where
  go (m : Machine) (acc : Array String) : Machine × Array String :=
    match m.step with
    | (m', .more) => (m', acc)
    | (m', .skip) => go m' acc
    | (m', step) => go m' (acc.push (stepName step))

/-- The steps for some client frames sent to a new machine. -/
def steps (frames : List Frame) (config : Machine.Config := {}) : Array String :=
  (run (Machine.new config) (frames.foldl (fun acc f => acc ++ clientFrame f) .empty)).2

/-- What a failure with `code` looks like. -/
def failedWith (code : UInt16) (reason : String) : String :=
  stepName (.failed code reason (some (closeFrame code reason)))

/-- Reassembly, control frames and the errors that close the session. -/
def machine : TestM Unit := do
  checkEq "a text message arrives" (steps [{ opcode := .text, payload := hello }]) #["text Hello"]
  checkEq "a binary message arrives" (steps [{ opcode := .binary, payload := bytes [1, 2] }])
    #["binary #[1, 2]"]
  checkEq "fragments are reassembled, with a ping answered between them"
    (steps [{ fin := false, opcode := .text, payload := "Hel".toUTF8 },
      { opcode := .ping, payload := "p".toUTF8 },
      { fin := false, opcode := .continuation, payload := "l".toUTF8 },
      { opcode := .pong },
      { opcode := .continuation, payload := "o".toUTF8 }])
    #["send Updraft.WebSocket.Opcode.pong #[112]", "text Hello"]
  let e := "é".toUTF8
  checkEq "a character split across fragments is UTF-8"
    (steps [{ fin := false, opcode := .text, payload := e.extract 0 1 },
      { opcode := .continuation, payload := e.extract 1 2 }]) #["text é"]
  let wire := clientFrame { opcode := .text, payload := hello } ++ clientFrame { opcode := .ping }
  let byteAtATime := (List.range wire.size).foldl (fun (m, acc) i =>
      let (m, more) := run m (wire.extract i (i + 1))
      (m, acc ++ more)) (Machine.new, #[])
  checkEq "frames fed a byte at a time arrive whole" byteAtATime.2
    #["text Hello", "send Updraft.WebSocket.Opcode.pong #[]"]
  -- Each read ends partway through a frame, after whole frames the machine reads first.
  let texts := ["one", "two", "three", "four", "five"]
  let wire := texts.foldl (fun acc t => acc ++ clientFrame { opcode := .text, payload := t.toUTF8 })
    .empty
  let reads := [0, 9, 25, 26, 40, wire.size]
  let (_, split) := (reads.zip reads.tail).foldl (fun (m, acc) (i, j) =>
      let (m, more) := run m (wire.extract i j)
      (m, acc ++ more)) (Machine.new, #[])
  checkEq "frames split across reads arrive whole and in order" split
    (texts.map (s!"text {·}")).toArray
  -- Bytes that differ from one 4 KiB block to the next, so that blocks out of order show.
  let payload : ByteArray := ⟨(Array.range (1024 * 1024)).map fun i => (i + i / 4096).toUInt8⟩
  let chunks := (List.range (payload.size / 64)).map fun i => payload.extract (64 * i) (64 * i + 64)
  let frames := chunks.zipIdx.map fun (chunk, i) =>
    { fin := i + 1 == chunks.length, opcode := if i == 0 then .binary else .continuation,
      payload := chunk : Frame }
  checkEq "a message of many fragments is reassembled in order" (steps frames)
    #[stepName (.message (.binary payload))]
  let wire :=
    clientFrame { opcode := .binary, payload } ++ clientFrame { opcode := .text, payload := hello }
  let (_, inReads) := (List.range (wire.size / 64 + 1)).foldl (fun (m, acc) i =>
      let (m, more) := run m (wire.extract (64 * i) (64 * i + 64))
      (m, acc ++ more)) (Machine.new, #[])
  checkEq "a frame that arrives over many reads is read whole" inReads
    #[stepName (.message (.binary payload)), "text Hello"]
  let large := clientFrame { opcode := .binary, payload }
  let next := clientFrame { opcode := .text, payload := hello }
  let (m, _) := run Machine.new (large ++ next.extract 0 1)
  check "a frame read is not kept while the next arrives" (m.buffer.size < 64)
  checkEq "and the next arrives whole" (run m (next.extract 1 next.size)).2 #["text Hello"]
  let fragment := clientFrame { fin := false, opcode := .binary, payload := hello }
  let empty := clientFrame { fin := false, opcode := .continuation }
  let (m, _) := run Machine.new ((List.replicate 1000 empty).foldl (· ++ ·) fragment)
  checkEq "empty fragments are not kept"
    (m.fragments.map fun f => f.payloads.chunks.length + f.payloads.recent.length) (some 1)
  let big := payload.extract 0 65536
  let wire := clientFrame { opcode := .binary, payload := big }
  let (m, _) := (List.range (wire.size - 1)).foldl (fun (m, _) i => run m (wire.extract i (i + 1)))
    (Machine.new, #[])
  checkEq "a frame read a byte at a time is held in few arrays"
    (decide (m.pending.chunks.length ≤ wire.size / Machine.Chunks.chunkSize),
      decide (m.pending.recentSize < Machine.Chunks.chunkSize)) (true, true)
  checkEq "and arrives whole" (run m (wire.extract (wire.size - 1) wire.size)).2
    #[stepName (.message (.binary big))]
  let frames : List Frame := [{ fin := false, opcode := .text, payload := "Hel".toUTF8 },
    { opcode := .ping, payload := "p".toUTF8 }, { opcode := .continuation, payload := "lo".toUTF8 },
    { opcode := .binary, payload := big }] ++
    (List.range 100).map fun i => { opcode := .text, payload := s!"t{i}".toUTF8 }
  let wire := frames.foldl (fun acc f => acc ++ clientFrame f) .empty
  let whole := (run Machine.new wire).2
  check "a mixed stream is read" (whole.size == 103)
  for size in [1, 7, 64, 5000] do
    let pieces := (List.range (wire.size / size + 1)).map fun i =>
      wire.extract (size * i) (size * i + size)
    checkEq s!"fed in {size}-byte pieces, then stepped, it reads the same"
      (run (pieces.foldl Machine.feed Machine.new) .empty).2 whole
    let (m, once) := pieces.foldl (fun (m, acc) piece =>
        match (m.feed piece).step with
        | (m, .more) | (m, .skip) => (m, acc)
        | (m, step) => (m, acc.push (stepName step))) (Machine.new, #[])
    checkEq s!"fed in {size}-byte pieces, stepped once after each, it reads the same"
      (once ++ (run m .empty).2) whole
  let reason := "a text message that is not UTF-8"
  checkEq "text that is not UTF-8 closes with 1007"
    (steps [{ opcode := .text, payload := bytes [0xC3, 0x28] }]) #[failedWith 1007 reason]
  checkEq "a continuation with no message closes with 1002"
    (steps [{ opcode := .continuation, payload := hello }])
    #[failedWith 1002 "a continuation frame with no message"]
  checkEq "a new message before the last one ended closes with 1002"
    (steps [{ fin := false, opcode := .text, payload := hello }, { opcode := .text, payload := hello }])
    #[failedWith 1002 "a new message before the last one ended"]
  checkEq "fragments over the size limit close with 1009"
    (steps (config := { maxMessage := 8 }) [{ fin := false, opcode := .binary, payload := hello },
      { opcode := .continuation, payload := hello }])
    #[failedWith 1009 "the message is too large"]
  checkEq "a frame over the size limit closes with 1009"
    (steps (config := { maxMessage := 4 }) [{ opcode := .binary, payload := hello }])
    #[failedWith 1009 "the payload has 5 bytes, more than allowed"]
  checkEq "an unmasked frame closes with 1002"
    (run Machine.new (encode { opcode := .text, payload := hello })).2
    #[failedWith 1002 "a client frame is not masked"]
  checkEq "an RSV bit closes with 1002" (steps [{ rsv := 4, opcode := .text, payload := hello }])
    #[failedWith 1002 "reserved bits 4 set"]
  checkEq "nothing is read after a failure"
    (steps [{ opcode := .continuation }, { opcode := .text, payload := hello }])
    #[failedWith 1002 "a continuation frame with no message"]

/-- Byte arrays gathered as they arrive, and joined once. -/
def chunks : TestM Unit := do
  let arrays := (List.range 10000).map fun i => ByteArray.mk #[(i + i / 4096).toUInt8]
  let c := (arrays.intersperse .empty).foldl Machine.Chunks.push {}
  checkEq "tiny arrays are gathered into chunks, and empty ones dropped"
    (c.chunks.length, c.recent.length, c.size) (2, 10000 - 2 * Machine.Chunks.chunkSize, 10000)
  checkEq "the arrays are joined in order" (c.join hello).data
    (arrays.foldl (· ++ ·) hello).data
  let large := ByteArray.mk (Array.replicate (2 * Machine.Chunks.chunkSize) 7)
  let c := [hello, large, hello].foldl Machine.Chunks.push {}
  checkEq "a large array joins the small ones before it in a chunk"
    (c.chunks.map (·.size), c.recent.length) ([large.size + hello.size], 1)
  checkEq "and joined in order" c.join.data (hello ++ large ++ hello).data

/-- The closing handshake, and the close codes a peer may send. -/
def closing : TestM Unit := do
  checkEq "a close is echoed with its code"
    (steps [{ opcode := .close, payload := closePayload 1000 "done" }, { opcode := .text, payload := hello }])
    #[stepName (.closed (some 1000) "done" (some (closeFrame 1000)))]
  checkEq "an empty close is answered with an empty one" (steps [{ opcode := .close }])
    #[stepName (.closed none "" (some { opcode := .close }))]
  for code in [1000, 1001, 1002, 1003, 1007, 1011, 1014, 3000, 4999] do
    check s!"a peer may send the close code {code}" (isReceivableCloseCode code &&
      (steps [{ opcode := .close, payload := closePayload code }]).all (·.startsWith "closed"))
  for code in [0, 999, 1004, 1005, 1006, 1015, 1016, 2000, 2999, 5000] do
    check s!"the close code {code} closes with 1002" (!isReceivableCloseCode code &&
      (steps [{ opcode := .close, payload := closePayload code }]).all (·.startsWith "failed 1002"))
  checkEq "a close payload of one byte closes with 1002"
    (steps [{ opcode := .close, payload := bytes [3] }]) #[failedWith 1002 "a close payload of one byte"]
  checkEq "a close reason that is not UTF-8 closes with 1007"
    (steps [{ opcode := .close, payload := closePayload 1000 ++ bytes [0xFF] }])
    #[failedWith 1007 "a close reason that is not UTF-8"]
  -- The server closes first: messages and pings are dropped until the peer's close arrives, which
  -- is not answered.
  let (m, frame) := Machine.new.close 1001 "away"
  checkEq "closing sends a close frame" (frame.map (·.payload.data)) (some (closePayload 1001 "away").data)
  checkEq "closing again sends nothing" ((m.close 1000).2.map (·.opcode)) none
  checkEq "after the server's close, only the peer's close is reported"
    (run m (clientFrame { opcode := .text, payload := hello } ++ clientFrame { opcode := .ping } ++
      clientFrame { opcode := .close, payload := closePayload 1001 })).2
    #[stepName (.closed (some 1001) "" none)]
  checkEq "a protocol error after the server's close sends no second close frame"
    (run m (encode { opcode := .text, payload := hello })).2
    #[stepName (.failed 1002 "a client frame is not masked" none)]

/-- Run every WebSocket test. -/
def all : TestM Unit := do
  rfcExamples
  truncated
  errors
  closes
  sha1
  base64
  accept
  machine
  chunks
  closing

end LevitateTests.WebSocket
