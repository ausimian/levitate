module

public import Levitate.Wire.Bytes
public import Levitate.Wire.Frame

/-!
# HTTP/2 frames

RemoteXPC, which RSD and the services behind it speak, carries XPC messages in HTTP/2 DATA
frames on two streams, with no HTTP semantics: no header fields, no requests. Only framing is
needed: the connection preface, SETTINGS and their acknowledgement, WINDOW_UPDATE, PING, and
empty HEADERS to open a stream (RFC 9113).

A frame is a 9-byte header (a 24-bit length, a type, flags and a stream identifier) then its
payload.
-/

public section

namespace Levitate.Wire.Http2

open Levitate.Wire.Bytes

/-- What a frame's header carries besides its length. -/
structure FrameHeader where
  /-- The frame's type, such as 0 for DATA. -/
  type : UInt8
  /-- The type's flags. -/
  flags : UInt8
  /-- The stream, as sent: the top bit is reserved, and `streamId` drops it. -/
  rawStream : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- The stream a frame belongs to, without the reserved bit. -/
def FrameHeader.streamId (h : FrameHeader) : UInt32 := h.rawStream &&& 0x7fffffff

/-- Frame types. -/
def data : UInt8 := 0
/-- HEADERS opens a stream. -/
def headers : UInt8 := 1
/-- RST_STREAM ends a stream with an error. -/
def rstStream : UInt8 := 3
/-- SETTINGS states a side's parameters. -/
def settings : UInt8 := 4
/-- PING asks for an acknowledgement. -/
def ping : UInt8 := 6
/-- GOAWAY ends the connection. -/
def goaway : UInt8 := 7
/-- WINDOW_UPDATE grants flow-control credit. -/
def windowUpdate : UInt8 := 8

/-- The ACK flag of SETTINGS and PING. -/
def flagAck : UInt8 := 0x1
/-- The END_HEADERS flag of HEADERS. -/
def flagEndHeaders : UInt8 := 0x4
/-- The PADDED flag of DATA and HEADERS. -/
def flagPadded : UInt8 := 0x8

/-- The longest payload a 24-bit length can declare. -/
def maxPayload : Nat := 2 ^ 24 - 1

/-- The longest payload a side accepts until its SETTINGS say otherwise. -/
def defaultMaxFrameSize : Nat := 16384

/-- The header for a payload of `n` bytes. -/
def header (h : FrameHeader) (n : Nat) : ByteArray :=
  let s := h.rawStream
  ⟨#[(n / 65536 % 256).toUInt8, (n / 256 % 256).toUInt8, (n % 256).toUInt8, h.type, h.flags,
     (s >>> 24).toUInt8, (s >>> 16).toUInt8, (s >>> 8).toUInt8, s.toUInt8]⟩

/-- Read a 9-byte header, refusing a payload longer than `limit`. -/
def parseHeader (limit : Nat) (b : ByteArray) : Except FrameError (FrameHeader × Nat) :=
  match b.data.toList with
  | [l0, l1, l2, t, f, s0, s1, s2, s3] =>
    let n := l0.toNat * 65536 + l1.toNat * 256 + l2.toNat
    if limit < n then .error (.tooLarge n limit)
    else .ok ({ type := t, flags := f, rawStream := ofBE s0 s1 s2 s3 }, n)
  | _ => .error (.lengthTooSmall b.size)

/-- HTTP/2 framing for a side that accepts payloads of at most `maxFrameSize` bytes, the value of
its SETTINGS_MAX_FRAME_SIZE. A longer frame is an error as soon as its header arrives, before any
of its payload is buffered (RFC 9113, section 4.2). -/
def framingWithin (maxFrameSize : Nat) : Framing FrameHeader where
  headerSize := 9
  maxPayload := min maxFrameSize maxPayload
  header := header
  parseHeader := parseHeader (min maxFrameSize maxPayload)
  headerSize_pos := by decide
  size_header _ _ := rfl
  parseHeader_header h n hn := by
    have hn' : n ≤ maxPayload := Nat.le_trans hn (Nat.min_le_right _ _)
    simp only [maxPayload] at hn'
    simp only [parseHeader, header, List.toList_toArray, ofBE_be32, Nat.toUInt8,
      UInt8.toNat_ofNat']
    have hdec :
        n / 65536 % 256 % 2 ^ 8 * 65536 + n / 256 % 256 % 2 ^ 8 * 256 + n % 256 % 2 ^ 8 = n := by
      omega
    simp only [hdec, Nat.not_lt.mpr hn, ↓reduceIte]
  le_of_parseHeader b h n hp := by
    simp only [parseHeader] at hp
    split at hp
    · split at hp
      · cases hp
      · cases hp; omega
    · cases hp

/-- HTTP/2 framing for what levitate reads. It sends no SETTINGS_MAX_FRAME_SIZE, so the size it
advertises is the default, and a peer that sends a longer frame has broken the protocol. A client
that advertises a larger size must read with `framingWithin` of that size. -/
def framing : Framing FrameHeader := framingWithin defaultMaxFrameSize

/-- The bytes a client sends before its first frame. -/
def preface : ByteArray := "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".toUTF8

/-- A frame, assuming its payload fits; callers keep payloads within the peer's frame size. -/
def frame (type flags : UInt8) (stream : UInt32) (payload : ByteArray) : ByteArray :=
  header { type, flags, rawStream := stream } payload.size ++ payload

/-- A 32-bit value, most significant byte first. -/
def be32 (x : UInt32) : ByteArray :=
  ⟨#[(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]⟩

/-- Read a 32-bit value at `i`, most significant byte first. -/
def readBe32 (b : ByteArray) (i : Nat) : UInt32 :=
  ofBE b[i]! b[i+1]! b[i+2]! b[i+3]!

/-- Setting identifiers. -/
def settingMaxConcurrentStreams : UInt16 := 3
/-- The initial flow-control window of each stream. -/
def settingInitialWindowSize : UInt16 := 4
/-- The largest frame payload the sender accepts. -/
def settingMaxFrameSize : UInt16 := 5

/-- A SETTINGS frame with the given parameters. -/
def settingsFrame (params : List (UInt16 × UInt32)) : ByteArray :=
  frame settings 0 0 (params.foldl (init := .empty) fun acc (id, v) =>
    acc ++ ⟨#[(id >>> 8).toUInt8, id.toUInt8]⟩ ++ be32 v)

/-- The acknowledgement of the peer's SETTINGS. -/
def settingsAck : ByteArray := frame settings flagAck 0 .empty

/-- Read a SETTINGS payload into its parameters. -/
def decodeSettings (payload : ByteArray) : Except String (List (UInt16 × UInt32)) := do
  unless payload.size % 6 == 0 do throw s!"SETTINGS payload of {payload.size} bytes"
  return (List.range (payload.size / 6)).map fun k =>
    let i := 6 * k
    ((payload[i]!.toUInt16 <<< 8) ||| payload[i+1]!.toUInt16, readBe32 payload (i + 2))

/-- A WINDOW_UPDATE granting `increment` bytes of credit on `stream`, 0 for the connection. -/
def windowUpdateFrame (stream increment : UInt32) : ByteArray :=
  frame windowUpdate 0 stream (be32 increment)

/-- An empty HEADERS frame, which opens `stream` without header fields. -/
def headersFrame (stream : UInt32) : ByteArray :=
  frame headers flagEndHeaders stream .empty

/-- DATA frames carrying `payload` on `stream`, each at most `maxFrame` bytes, and never more than
a frame's length can declare. -/
def dataFrames (stream : UInt32) (payload : ByteArray) (maxFrame : Nat) : ByteArray := Id.run do
  let step := min (max maxFrame 1) maxPayload
  let mut out := ByteArray.empty
  let mut pos := 0
  while pos < payload.size do
    out := out ++ frame data 0 stream (payload.extract pos (pos + step))
    pos := pos + step
  return out

/-- A DATA frame's data, without any padding. -/
def dataPayload (h : FrameHeader) (payload : ByteArray) : Except String ByteArray := do
  if h.flags &&& flagPadded == 0 then return payload
  if payload.isEmpty then throw "padded DATA frame without a pad length"
  let pad := payload[0]!.toNat
  unless pad < payload.size do throw "DATA frame's padding exceeds its payload"
  return payload.extract 1 (payload.size - pad)

end Levitate.Wire.Http2
