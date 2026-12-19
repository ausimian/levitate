module

public import Lean.Data.Json
public import Std.Net.Addr
public import Levitate.Wire.Frame
public import Levitate.Wire.Error

/-!
# CDTunnel

CoreDeviceProxy, a service started through lockdown (iOS 17.4 and later), carries a tunnel: raw
IPv6 packets between the host and the device. Before the packets, each side sends one CDTunnel
frame, the magic `CDTunnel` then a big-endian 16-bit length then that many bytes of JSON. The host
asks for an MTU, and the device answers with the tunnel's addresses and the port Remote Service
Discovery (RSD) listens on.

After the handshake the stream carries IPv6 packets back to back, with no framing of their own:
each packet's header gives its length. `splitPackets` takes the whole packets off the front of a
buffer.
-/

public section

namespace Levitate.Wire.CDTunnel

open Lean (Json)

/-- The magic bytes that start a CDTunnel frame. -/
def magic : List UInt8 := "CDTunnel".toUTF8.data.toList

/-- The longest CDTunnel payload: what a 16-bit length can declare. -/
def maxPayload : Nat := 65535

/-- The header for a payload of `n` bytes. -/
def header (_ : Unit) (n : Nat) : ByteArray :=
  ⟨⟨magic ++ [(n / 256).toUInt8, (n % 256).toUInt8]⟩⟩

/-- Read a 10-byte header into the payload length. -/
def parseHeader (b : ByteArray) : Except FrameError (Unit × Nat) :=
  match b.data.toList with
  | [c0, c1, c2, c3, c4, c5, c6, c7, hi, lo] =>
    if [c0, c1, c2, c3, c4, c5, c6, c7] = magic then
      .ok ((), hi.toNat * 256 + lo.toNat)
    else .error .badMagic
  | _ => .error (.lengthTooSmall b.size)

/-- CDTunnel framing. -/
def framing : Framing Unit where
  headerSize := 10
  maxPayload := maxPayload
  header := header
  parseHeader := parseHeader
  headerSize_pos := by decide
  size_header _ _ := rfl
  parseHeader_header u n hn := by
    simp only [maxPayload] at hn
    simp only [parseHeader, header, magic]
    simp only [show "CDTunnel".toUTF8.data.toList = [67, 68, 84, 117, 110, 110, 101, 108] by
      decide]
    simp only [List.cons_append, List.nil_append, ↓reduceIte, Nat.toUInt8, UInt8.toNat_ofNat']
    congr
    omega
  le_of_parseHeader b u n hp := by
    simp only [parseHeader] at hp
    split at hp
    · split at hp
      · cases hp
        rename_i hi lo _ _
        have := hi.toNat_lt
        have := lo.toNat_lt
        simp only [maxPayload]
        omega
      · cases hp
    · cases hp

/-- The default MTU to ask for. Apple's forwarder on the device has been seen to drop packets of
8 KiB and more under load, so stay well below that. -/
def defaultMtu : Nat := 4096

/-- The smallest MTU IPv6 allows. -/
def minMtu : Nat := 1280

/-- The JSON the host sends to start the tunnel. -/
def requestJson (mtu : Nat) : Json :=
  .mkObj [("type", "clientHandshakeRequest"), ("mtu", mtu)]

/-- The frame the host sends to start the tunnel, asking for `mtu`. -/
def encodeRequest (mtu : Nat) : Except Error ByteArray :=
  (framing.encode () (requestJson mtu).compress.toUTF8).mapError (.protocol ∘ .frame)

/-- What the device says about the tunnel it made. -/
structure Parameters where
  /-- The host's address in the tunnel. -/
  clientAddress : Std.Net.IPv6Addr
  /-- The length of the tunnel network's prefix, from the netmask. -/
  prefixLength : Nat
  /-- The tunnel's MTU: the smaller of what was asked for and what the device answered. -/
  mtu : Nat
  /-- The device's address in the tunnel. -/
  serverAddress : Std.Net.IPv6Addr
  /-- The port the device's Remote Service Discovery listens on, at `serverAddress`. -/
  rsdPort : UInt16
  deriving DecidableEq

instance : Repr Parameters where
  reprPrec p _ := .text s!"\{ clientAddress := {p.clientAddress}/{p.prefixLength}, \
    mtu := {p.mtu}, serverAddress := {p.serverAddress}, rsdPort := {p.rsdPort} }"

/-- The number of leading one bits in a netmask, if they are followed only by zeros. -/
def prefixLength? (mask : Std.Net.IPv6Addr) : Option Nat :=
  let bits := mask.segments.toList.flatMap fun s =>
    (List.range 16).reverse.map fun i => (s >>> i.toUInt16) &&& 1 == 1
  let ones := (bits.takeWhile id).length
  if (bits.drop ones).all (!·) then some ones else none

/-- A protocol error about the handshake reply. -/
private def bad (detail : String) : Error :=
  .protocol (.unexpectedReply s!"CDTunnel: {detail}")

/-- Read the device's handshake reply payload. `requestedMtu` caps the MTU it answers; the
result must still be an MTU IPv6 allows. -/
def decodeResponse (payload : ByteArray) (requestedMtu : Nat) : Except Error Parameters := do
  let text ← match String.fromUTF8? payload with
    | some t => pure t
    | none => throw (bad "reply is not UTF-8")
  let j ← (Json.parse text).mapError fun e => bad s!"reply is not JSON: {e}"
  let get {α} [Lean.FromJson α] (j : Json) (k : String) : Except Error α :=
    (j.getObjValAs? α k).mapError fun e => bad e
  let ty : String ← get j "type"
  unless ty == "serverHandshakeResponse" do throw (bad s!"reply of type {ty}")
  let addr (s : String) : Except Error Std.Net.IPv6Addr :=
    match Std.Net.IPv6Addr.ofString s with
    | some a => pure a
    | none => throw (bad s!"not an IPv6 address: {s}")
  let client ← (j.getObjVal? "clientParameters").mapError bad
  let clientAddress ← addr (← get client "address")
  let prefixLength ← match prefixLength? (← addr (← get client "netmask")) with
    | some n => pure n
    | none => throw (bad "netmask is not a prefix")
  let answered : Nat ← get client "mtu"
  let mtu := min answered requestedMtu
  unless minMtu ≤ mtu do throw (bad s!"MTU {mtu} is below IPv6's minimum")
  let serverAddress ← addr (← get j "serverAddress")
  let port : Nat ← get j "serverRSDPort"
  unless 0 < port ∧ port < 65536 do throw (bad s!"RSD port {port} is not a port")
  return { clientAddress, prefixLength, mtu, serverAddress,
           rsdPort := port.toUInt16 }

/-- The size of an IPv6 header, before its payload. -/
def ipv6HeaderSize : Nat := 40

/-- Take the whole IPv6 packets off the front of `buf`, returning them and the bytes after them,
which start a packet still arriving. Fails on a packet that is not IPv6, or one longer than
`maxPacket`, since the stream cannot be resynchronised after either. -/
def splitPackets (buf : ByteArray) (maxPacket : Nat) :
    Except String (Array ByteArray × ByteArray) := Id.run do
  let mut packets := #[]
  let mut pos := 0
  while pos + ipv6HeaderSize ≤ buf.size do
    let version := buf[pos]! >>> 4
    if version != 6 then
      return .error s!"tunnel packet of IP version {version}"
    let size := ipv6HeaderSize + ((buf[pos + 4]!.toNat <<< 8) ||| buf[pos + 5]!.toNat)
    if maxPacket < size then
      return .error s!"tunnel packet of {size} bytes, above {maxPacket}"
    if buf.size < pos + size then break
    packets := packets.push (buf.extract pos (pos + size))
    pos := pos + size
  return .ok (packets, buf.extract pos buf.size)

end Levitate.Wire.CDTunnel
