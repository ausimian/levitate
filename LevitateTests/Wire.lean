module

public import Levitate.Wire
public import LevitateTests.Harness

/-!
# Wire tests

Framing on concrete bytes, and message codecs on hand-written replies. Identifiers in the
fixtures are made up.
-/

public section

namespace LevitateTests.Wire

open Levitate Levitate.Wire Plister

private def bytes (xs : List Nat) : ByteArray := ⟨xs.toArray.map (·.toUInt8)⟩

private def frameOf {Meta : Type} : Except FrameError (Step Meta) → Option (Meta × ByteArray × ByteArray)
  | .ok (.frame m p r) => some (m, p, r)
  | _ => none

private def isNeedMore {Meta : Type} : Except FrameError (Step Meta) → Bool
  | .ok .needMore => true
  | _ => false

private def errorOf {Meta : Type} : Except FrameError (Step Meta) → Option FrameError
  | .error e => some e
  | _ => none

private def errOf : Except Error α → Option String
  | .error e => some (toString e)
  | .ok _ => none

private def xml (s : String) : Plist :=
  match decode s.toUTF8 with
  | .ok p => p
  | .error e => panic! s!"bad fixture: {e}"

private def enc {Meta : Type} (F : Framing Meta) (m : Meta) (payload : ByteArray) : ByteArray :=
  match F.encode m payload with
  | .ok b => b
  | .error e => panic! s!"cannot encode test frame: {repr e}"

private def plistDoc (body : String) : String :=
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<plist version=\"1.0\">" ++ body ++ "</plist>"

/-- Framing on concrete bytes. -/
def framing : TestM Unit := do
  let h : Usbmux.Header := { version := 1, messageType := 8, tag := 7 }
  checkEq "usbmux header bytes" (Usbmux.header h 10).data.toList
    ((bytes [26, 0, 0, 0, 1, 0, 0, 0, 8, 0, 0, 0, 7, 0, 0, 0]).data.toList)
  checkEq "lockdown header bytes" (Lockdown.header () 300).data.toList
    ((bytes [0, 0, 1, 44]).data.toList)
  let payload := "hello".toUTF8
  let frame := enc Usbmux.framing h payload
  checkEq "usbmux round trip" ((frameOf (Usbmux.framing.step (frame ++ bytes [9]))).map
      fun (m, p, r) => (m, p.data.toList, r.data.toList))
    (some (h, payload.data.toList, [9]))
  check "usbmux partial header needs more" (isNeedMore (Usbmux.framing.step (frame.extract 0 15)))
  check "usbmux partial payload needs more" (isNeedMore (Usbmux.framing.step (frame.extract 0 20)))
  checkEq "usbmux length below header"
    (errorOf (Usbmux.framing.step (bytes [15, 0, 0, 0, 1, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0])))
    (some (.lengthTooSmall 15))
  -- 2 MiB + 16 declared, rejected from the header alone.
  checkEq "usbmux oversize"
    (errorOf (Usbmux.framing.step (bytes [16, 0, 32, 0, 1, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0])))
    (some (.tooLarge (2 * 1024 * 1024) Usbmux.maxPayload))
  checkEq "encode refuses oversize payload"
    (match Usbmux.framing.encode h (ByteArray.mk (Array.replicate (Usbmux.maxPayload + 1) 0)) with
     | .error e => some e | .ok _ => none)
    (some (.tooLarge (Usbmux.maxPayload + 1) Usbmux.maxPayload))
  checkEq "lockdown oversize from four bytes"
    (errorOf (Lockdown.framing.step (bytes [0, 0x90, 0, 0])))
    (some (.tooLarge 0x900000 Lockdown.maxPayload))
  -- Two frames split one byte at a time: the first comes back, and nothing after it is lost.
  let second := enc Lockdown.framing () "second".toUTF8
  let stream := enc Lockdown.framing () "first".toUTF8 ++ second
  let chunks := stream.data.toList.map fun b => ByteArray.mk #[b]
  let (res, left) := Id.run ((Lockdown.framing.readFrame Framing.recvList .empty).run chunks)
  match res with
  | .ok (.frame _ p r) =>
    checkEq "readFrame payload" p.data.toList "first".toUTF8.data.toList
    checkEq "readFrame loses nothing" (r ++ Framing.concat left).data.toList second.data.toList
  | _ => check "readFrame returns a frame" false
  let (eof, _) := Id.run ((Lockdown.framing.readFrame Framing.recvList .empty).run
    [stream.extract 0 6])
  check "readFrame eof mid-frame" (match eof with | .ok (.eof b) => b.size == 6 | _ => false)

/-- usbmuxd requests and replies. -/
def usbmux : TestM Unit := do
  let connect := Usbmux.Request.toPlist {} (.connect ⟨5⟩ Port.lockdown)
  checkEq "connect port byte-swapped" (connect.getAs? (α := Nat) "PortNumber").toOption (some 0x7EF2)
  checkEq "connect message type" (connect.getAs? (α := String) "MessageType").toOption (some "Connect")
  match Usbmux.Request.encode {} 3 .listDevices with
  | .error e => check "encode ListDevices" false (toString e)
  | .ok frame =>
    match Usbmux.framing.step frame with
    | .ok (.frame h p _) =>
      checkEq "request header" h { version := 1, messageType := 8, tag := 3 }
      checkEq "request plist" ((Usbmux.decodeReply h p).toOption.bind
        fun q => (q.getAs? (α := String) "MessageType").toOption) (some "ListDevices")
    | _ => check "request frame" false
  let list := xml (plistDoc "<dict><key>DeviceList</key><array>
    <dict><key>DeviceID</key><integer>26</integer><key>MessageType</key><string>Attached</string>
      <key>Properties</key><dict><key>ConnectionType</key><string>USB</string>
      <key>DeviceID</key><integer>26</integer>
      <key>SerialNumber</key><string>00000000-0000000000000001</string></dict></dict>
    <dict><key>DeviceID</key><integer>27</integer><key>MessageType</key><string>Attached</string>
      <key>Properties</key><dict><key>ConnectionType</key><string>Network</string>
      <key>SerialNumber</key><string>00000000-0000000000000002</string></dict></dict>
    <dict><key>DeviceID</key><integer>28</integer>
      <key>Properties</key><dict><key>ConnectionType</key><string>Carrier Pigeon</string>
      <key>SerialNumber</key><string>00000000-0000000000000003</string></dict></dict>
    </array></dict>")
  checkEq "device list" (Usbmux.decodeDeviceList list).toOption (some #[
    { attachmentId := ⟨26⟩, udid := ⟨"00000000-0000000000000001"⟩, connectionType := .usb },
    { attachmentId := ⟨27⟩, udid := ⟨"00000000-0000000000000002"⟩, connectionType := .network },
    { attachmentId := ⟨28⟩, udid := ⟨"00000000-0000000000000003"⟩,
      connectionType := .other "Carrier Pigeon" }])
  let result (n : Nat) := xml (plistDoc s!"<dict><key>MessageType</key><string>Result</string>
    <key>Number</key><integer>{n}</integer></dict>")
  checkEq "connect ok" (Usbmux.decodeConnect (result 0)).toOption (some ())
  checkEq "connect refused" (errOf (Usbmux.decodeConnect (result 3))) (some "usbmuxd: Levitate.UsbmuxResult.connectionRefused")
  checkEq "pair record for unknown device" (errOf (Usbmux.decodePairRecordData (result 2)))
    (some "usbmuxd: Levitate.UsbmuxResult.badDevice")
  checkEq "buid" (Usbmux.decodeBUID (xml (plistDoc
    "<dict><key>BUID</key><string>00000000-0000-0000-0000-000000000000</string></dict>"))).toOption
    (some "00000000-0000-0000-0000-000000000000")
  checkEq "pair record data" ((Usbmux.decodePairRecordData (xml (plistDoc
    "<dict><key>PairRecordData</key><data>AAEC</data></dict>"))).toOption.map (·.data.toList))
    (some [0, 1, 2])
  checkEq "listen ok" (Usbmux.decodeListen (result 0)).toOption (some ())
  checkEq "listen refused" (errOf (Usbmux.decodeListen (result 1)))
    (some "usbmuxd: Levitate.UsbmuxResult.badCommand")
  let event (body : String) := Usbmux.decodeEvent (xml (plistDoc s!"<dict>{body}</dict>"))
  let attached := event "<key>MessageType</key><string>Attached</string>
    <key>DeviceID</key><integer>26</integer><key>Properties</key><dict>
    <key>ConnectionType</key><string>USB</string>
    <key>SerialNumber</key><string>00000000-0000000000000001</string></dict>"
  let e26 : Usbmux.DeviceEntry :=
    { attachmentId := ⟨26⟩, udid := ⟨"00000000-0000000000000001"⟩, connectionType := .usb }
  checkEq "attached event" attached.toOption (some (some (.attached e26)))
  checkEq "detached event" (event "<key>MessageType</key><string>Detached</string>
    <key>DeviceID</key><integer>26</integer>").toOption (some (some (.detached ⟨26⟩)))
  checkEq "paired event is ignored" (event "<key>MessageType</key><string>Paired</string>
    <key>DeviceID</key><integer>26</integer>").toOption (some none)
  check "attached event without properties" ((errOf (event
    "<key>MessageType</key><string>Attached</string><key>DeviceID</key><integer>26</integer>")).any
    (·.startsWith "protocol: unexpected reply: Properties"))
  check "event without a message type"
    ((errOf (event "<key>DeviceID</key><integer>26</integer>")).isSome)

/-- Tracking attached devices. -/
def tracker : TestM Unit := do
  let e (id : Nat) (u : String) : Usbmux.DeviceEntry :=
    { attachmentId := ⟨id⟩, udid := ⟨u⟩, connectionType := .usb }
  let run (raws : List Usbmux.RawEvent) : Usbmux.Tracker × Array Usbmux.DeviceEvent :=
    raws.foldl (init := ({}, #[])) fun (t, out) raw =>
      let (t', ev) := t.apply raw
      (t', match ev with | some ev => out.push ev | none => out)
  let (t, out) := run [.attached (e 1 "a"), .attached (e 2 "b"), .detached ⟨1⟩, .detached ⟨9⟩]
  checkEq "detach filled in, unknown detach dropped" out
    #[.attached (e 1 "a"), .attached (e 2 "b"), .detached (e 1 "a")]
  checkEq "snapshot after detach" t.snapshot #[.attached (e 2 "b")]
  let (t, out) := run [.attached (e 1 "a"), .attached (e 2 "b"), .attached (e 1 "c")]
  checkEq "repeated attach is passed on" out.size 3
  checkEq "repeated attach replaces the entry" t.snapshot #[.attached (e 2 "b"), .attached (e 1 "c")]

/-- Lockdown requests and replies. -/
def lockdown : TestM Unit := do
  let req := Lockdown.Request.getValue (some "com.apple.disk_usage") none
  let p := req.toPlist "test"
  checkEq "getValue fields" ((p.getAs? (α := String) "Domain").toOption,
      (p.getAsOpt? (α := String) "Key").toOption, (p.getAs? (α := String) "Label").toOption)
    (some "com.apple.disk_usage", some none, some "test")
  let reply (body : String) : ByteArray := (plistDoc s!"<dict>{body}</dict>").toUTF8
  checkEq "lockdown error" (errOf (Lockdown.decodeReply req (reply
    "<key>Request</key><string>GetValue</string><key>Error</key><string>GetProhibited</string>")))
    (some "lockdown: GetProhibited")
  check "reply to another request"
    ((errOf (Lockdown.decodeReply req (reply "<key>Request</key><string>QueryType</string>"))).isSome)
  let ss := Lockdown.decodeReply (.startSession "h" "b") (reply
    "<key>Request</key><string>StartSession</string><key>SessionID</key><string>S</string>
     <key>EnableSessionSSL</key><true/>")
  checkEq "start session" (ss.bind Lockdown.decodeStartSession).toOption
    (some { sessionId := "S", enableSSL := true })
  checkEq "startService names the service"
    (((Lockdown.Request.startService "com.apple.afc").toPlist "test").getAs? (α := String) "Service").toOption
    (some "com.apple.afc")
  let started (body : String) := (Lockdown.decodeReply (.startService "s") (reply
    s!"<key>Request</key><string>StartService</string>{body}")).bind Lockdown.decodeStartService
  checkEq "start service" (started "<key>Port</key><integer>49152</integer>").toOption
    (some { port := ⟨49152⟩, enableSSL := false })
  checkEq "start service with TLS"
    (started "<key>Port</key><integer>49152</integer><key>EnableServiceSSL</key><true/>").toOption
    (some { port := ⟨49152⟩, enableSSL := true })
  for port in [0, 65536] do
    checkEq s!"start service on port {port}" (errOf (started s!"<key>Port</key><integer>{port}</integer>"))
      (some s!"protocol: unexpected reply: Port: {port} is not a port")
  check "start service without a port" (errOf (started "")).isSome
  let gv := Lockdown.decodeReply (.getValue none none) (reply
    "<key>Request</key><string>GetValue</string><key>Value</key><dict>
     <key>DeviceName</key><string>Test Phone</string><key>ProductVersion</key><string>18.2</string>
     <key>ProductType</key><integer>3</integer></dict>")
  checkEq "device summary"
    ((gv.bind Lockdown.decodeGetValue).toOption.join.map Lockdown.DeviceSummary.ofPlist)
    (some { deviceName := some "Test Phone", productType := none, productVersion := some "18.2",
            buildVersion := none, uniqueDeviceId := none })
  checkEq "unknown lockdown error" (LockdownError.ofString "NewInIOS99") (.other "NewInIOS99")

/-- An IPv6 packet with a payload of `n` bytes, each `fill`; the header is zero but for the
version and the payload length. -/
private def ipv6Packet (n : Nat) (fill : UInt8 := 0xab) : ByteArray :=
  bytes ([0x60, 0, 0, 0, n / 256, n % 256] ++ List.replicate 34 0) ++
    ⟨(List.replicate n fill).toArray⟩

/-- CDTunnel framing, handshake and packet splitting. -/
def cdTunnel : TestM Unit := do
  let req := (CDTunnel.encodeRequest 4096).toOption.getD .empty
  checkEq "CDTunnel request header" (req.extract 0 10).data.toList
    ("CDTunnel".toUTF8.data.toList ++ [0, (req.size - 10).toUInt8])
  checkEq "CDTunnel request JSON" (String.fromUTF8? (req.extract 10 req.size))
    (some "{\"mtu\":4096,\"type\":\"clientHandshakeRequest\"}")
  checkEq "CDTunnel bad magic" (errorOf (CDTunnel.framing.step ("CDTunnex".toUTF8 ++ bytes [0, 0])))
    (some .badMagic)
  check "CDTunnel partial header" (isNeedMore (CDTunnel.framing.step "CDTun".toUTF8))
  let reply (json : String) (mtu : Nat := 4096) := CDTunnel.decodeResponse json.toUTF8 mtu
  let good := "{\"clientParameters\":{\"address\":\"fd00:1::2\",\"mtu\":16000,
    \"netmask\":\"ffff:ffff:ffff:ffff::\"},\"serverAddress\":\"fd00:1::1\",
    \"type\":\"serverHandshakeResponse\",\"serverRSDPort\":58783}"
  checkEq "CDTunnel reply" ((reply good).toOption.map fun p => toString (repr p))
    (some "{ clientAddress := fd00:1::2/64, mtu := 4096, serverAddress := fd00:1::1, rsdPort := 58783 }")
  checkEq "CDTunnel reply MTU below the request" ((reply good 65535).toOption.map (·.mtu)) (some 16000)
  check "CDTunnel reply with an MTU below IPv6's minimum"
    ((errOf (reply (good.replace "16000" "1279"))).isSome)
  check "CDTunnel request for an MTU below IPv6's minimum" ((errOf (reply good 1279)).isSome)
  checkEq "CDTunnel MTU at IPv6's minimum" ((reply good 1280).toOption.map (·.mtu)) (some 1280)
  check "CDTunnel reply of another type"
    ((errOf (reply (good.replace "serverHandshakeResponse" "other"))).isSome)
  check "CDTunnel reply with a gap in the netmask"
    ((errOf (reply (good.replace "ffff:ffff:ffff:ffff::" "ffff::ffff"))).isSome)
  check "CDTunnel reply with a bad address"
    ((errOf (reply (good.replace "fd00:1::2" "nope"))).isSome)
  check "CDTunnel reply that is not JSON" ((errOf (reply "{")).isSome)
  checkEq "prefix of a full mask" (CDTunnel.prefixLength? (.ofParts 0xffff 0xffff 0xffff 0xffff
    0xffff 0xffff 0xffff 0xffff)) (some 128)
  checkEq "prefix of an empty mask" (CDTunnel.prefixLength? (.ofParts 0 0 0 0 0 0 0 0)) (some 0)
  checkEq "prefix ending mid-segment" (CDTunnel.prefixLength? (.ofParts 0xffff 0xfe00 0 0 0 0 0 0))
    (some 23)
  let lists (r : Except String (Array ByteArray × ByteArray)) :=
    r.toOption.map fun ((ps : Array ByteArray), (rest : ByteArray)) =>
      (ps.map (fun (p : ByteArray) => p.data.toList), rest.data.toList)
  let a := ipv6Packet 20
  let b := ipv6Packet 0
  let c := ipv6Packet 300 0xcd
  let stream := a ++ b ++ c
  checkEq "split whole packets" (lists (CDTunnel.splitPackets stream 4096))
    (lists (.ok (#[a, b, c], .empty)))
  checkEq "split keeps a packet still arriving"
    (lists (CDTunnel.splitPackets (stream.extract 0 (stream.size - 1)) 4096))
    (lists (.ok (#[a, b], c.extract 0 (c.size - 1))))
  checkEq "split keeps a partial header" (lists (CDTunnel.splitPackets (a ++ bytes [0x60, 0]) 4096))
    (lists (.ok (#[a], bytes [0x60, 0])))
  check "split rejects IPv4" ((CDTunnel.splitPackets (bytes (0x45 :: List.replicate 39 0)) 4096) matches .error _)
  check "split rejects an oversized packet" ((CDTunnel.splitPackets c 100) matches .error _)
  -- However the stream is cut into chunks, the same packets come out in order.
  let mut ok := true
  for _ in [0:100] do
    let mut buf := ByteArray.empty
    let mut out := #[]
    let mut pos := 0
    while pos < stream.size do
      let n ← IO.rand 1 64
      buf := buf ++ stream.extract pos (pos + n)
      pos := pos + n
      match CDTunnel.splitPackets buf 4096 with
      | .ok (ps, rest) => out := out ++ ps; buf := rest
      | .error _ => ok := false
    ok := ok && out.map (·.data) == #[a.data, b.data, c.data] && buf.isEmpty
  check "split is independent of chunking" ok

/-- Every frame `step` takes off `buf`, in order, and the bytes left. -/
private partial def frames {Meta : Type} (F : Framing Meta) (buf : ByteArray)
    (acc : Array (Meta × ByteArray) := #[]) : Array (Meta × ByteArray) × ByteArray :=
  match F.step buf with
  | .ok (.frame m p rest) => frames F rest (acc.push (m, p))
  | _ => (acc, buf)

/-- HTTP/2 frames. -/
def http2 : TestM Unit := do
  checkEq "SETTINGS frame" (Http2.settingsFrame [(4, 1048576), (3, 100)]).data.toList
    [0, 0, 12, 4, 0, 0, 0, 0, 0, 0, 4, 0, 16, 0, 0, 0, 3, 0, 0, 0, 100]
  checkEq "SETTINGS ack" Http2.settingsAck.data.toList [0, 0, 0, 4, 1, 0, 0, 0, 0]
  checkEq "WINDOW_UPDATE" (Http2.windowUpdateFrame 0 983041).data.toList
    [0, 0, 4, 8, 0, 0, 0, 0, 0, 0, 0x0f, 0, 1]
  checkEq "empty HEADERS" (Http2.headersFrame 3).data.toList [0, 0, 0, 1, 4, 0, 0, 0, 3]
  checkEq "decode SETTINGS"
    (Http2.decodeSettings (bytes [0, 5, 0, 0, 0x40, 0, 0, 3, 0, 0, 0, 7])).toOption
    (some [(5, 16384), (3, 7)])
  check "SETTINGS of a bad length" ((Http2.decodeSettings (bytes [0, 5, 0])) matches .error _)
  let payload := ByteArray.mk ((List.range 40000).map (·.toUInt8)).toArray
  let (fs, rest) := frames Http2.framing (Http2.dataFrames 1 payload 16384)
  checkEq "DATA split at the frame size" (fs.map fun (h, p) => (h.type, h.streamId, p.size))
    #[(0, 1, 16384), (0, 1, 16384), (0, 1, 7232)]
  let joined := fs.foldl (fun (acc : ByteArray) (x : Http2.FrameHeader × ByteArray) => acc ++ x.2)
    ByteArray.empty
  checkEq "DATA reassembles" (joined.data == payload.data && rest.isEmpty) true
  let reserved := frameOf (Http2.framing.step (bytes [0, 0, 0, 0, 0, 0x80, 0, 0, 5]))
  checkEq "reserved stream bit dropped" (reserved.map fun (h, _) => h.streamId) (some (5 : UInt32))
  checkEq "padded DATA" ((Http2.dataPayload { type := 0, flags := 8, rawStream := 1 }
    (bytes [3, 97, 98, 99, 0, 0, 0])).toOption.map (·.data.toList)) (some [97, 98, 99])
  check "padding beyond the payload"
    ((Http2.dataPayload { type := 0, flags := 8, rawStream := 1 } (bytes [10, 97])) matches .error _)
  -- A frame above the size levitate advertises is refused from its header alone: nothing of
  -- its payload has to arrive first.
  check "frame of the advertised size is awaited"
    (isNeedMore (Http2.framing.step (bytes [0, 0x40, 0, 0, 0, 0, 0, 0, 1])))
  checkEq "frame above the advertised size"
    (errorOf (Http2.framing.step (bytes [0, 0x40, 1, 0, 0, 0, 0, 0, 1])))
    (some (.tooLarge 16385 16384))
  checkEq "frame of the longest declarable size"
    (errorOf (Http2.framing.step (bytes [0xff, 0xff, 0xff, 0, 0, 0, 0, 0, 1])))
    (some (.tooLarge 16777215 16384))
  let full := Http2.frame Http2.data 0 1 (payload.extract 0 16384)
  checkEq "frame of the advertised size is read"
    ((frameOf (Http2.framing.step full)).map fun (_, p, r) => (p.size, r.size)) (some (16384, 0))
  checkEq "encoding above the advertised size"
    (match Http2.framing.encode { type := 0, flags := 0, rawStream := 1 } (payload.extract 0 16385) with
      | .error e => some e
      | .ok _ => none)
    (some (.tooLarge 16385 16384))
  -- A side that advertises a larger size reads up to that size and no further.
  let wide := Http2.framingWithin 32768
  check "larger advertised size is awaited"
    (isNeedMore (wide.step (bytes [0, 0x80, 0, 0, 0, 0, 0, 0, 1])))
  checkEq "frame above a larger advertised size"
    (errorOf (wide.step (bytes [0, 0x80, 1, 0, 0, 0, 0, 0, 1]))) (some (.tooLarge 32769 32768))
  checkEq "advertised size above what a length can declare"
    (Http2.framingWithin (2 ^ 30)).maxPayload Http2.maxPayload

/-- Bytes written in hex. -/
private def hex (s : String) : ByteArray := Id.run do
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let cs := s.toList.toArray
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do
    out := out.push (digit cs[2 * i]! * 16 + digit cs[2 * i + 1]!).toUInt8
  return out

/-- Bytes captured from a reference implementation's encoder, so that these codecs are checked
against one written separately. That encoder writes a dictionary's keys in sorted order, so the
dictionaries here list their keys sorted. -/
def referenceFixtures : TestM Unit := do
  let same (name : String) (actual : Except String ByteArray) (expected : String) : TestM Unit :=
    checkEq name (actual.toOption.map (·.data.toList)) (some (hex expected).data.toList)
  let msg (flags : UInt32) (id : UInt64) (body : Option Xpc.Value) : Xpc.Message :=
    { flags, messageId := id, body }
  same "reference: k/v dict" (msg 0x101 1 (some (.dict #[("k", .string "v")]))).encode
    "920bb0290101000024000000000000000100000000000000423713420500000000f0000014000000010000006b000000009000000200000076000000"
  same "reference: file-open message" (msg 0x201 0 none).encode
    "920bb0290102000000000000000000000000000000000000"
  same "reference: init-handshake message" (msg 0x400001 0 none).encode
    "920bb0290100400000000000000000000000000000000000"
  same "reference: empty dict" (msg 0x1 0 (some (.dict #[]))).encode
    "920bb0290100000014000000000000000000000000000000423713420500000000f000000400000000000000"
  same "reference: client handshake" (msg 0x101 1 (some (.dict #[
      ("MessageType", .string "Handshake"), ("MessagingProtocolVersion", .uint64 7),
      ("Properties", .dict #[("RemoteXPCVersionFlags", .uint64 0x0100000000000006),
        ("SensitivePropertiesVisible", .bool true)]),
      ("Services", .dict #[]), ("UUID", .uuid ⟨(List.replicate 16 (0xab : UInt8)).toArray⟩)]))).encode
    "920bb02901010000f0000000000000000100000000000000423713420500000000f00000e0000000050000004d6573736167655479706500009000000a00000048616e647368616b650000004d6573736167696e6750726f746f636f6c56657273696f6e0000000000400000070000000000000050726f70657274696573000000f000004c0000000200000052656d6f746558504356657273696f6e466c61677300000000400000060000000000000153656e73697469766550726f7065727469657356697369626c650000002000000100000053657276696365730000000000f000000400000000000000555549440000000000a00000abababababababababababababababab"
  same "reference: mixed values" (msg 0x10101 2 (some (.dict #[
      ("a", .array #[.int64 1, .uint64 2, .string "x"]), ("b", .data (bytes [1, 2, 3])),
      ("c", .int64 (-5)), ("d", .double 3.25), ("e", .null), ("f", .bool false)]))).encode
    "920bb029010101008c000000000000000200000000000000423713420500000000f000007c000000060000006100000000e000002400000003000000003000000100000000000000004000000200000000000000009000000200000078000000620000000080000003000000010203006300000000300000fbffffffffffffff64000000005000000000000000000a406500000000100000660000000020000000000000"
  same "reference: SETTINGS" (.ok (Http2.settingsFrame [(4, 1048576), (3, 100)]))
    "00000c040000000000000400100000000300000064"
  same "reference: WINDOW_UPDATE" (.ok (Http2.windowUpdateFrame 0 983041)) "000004080000000000000f0001"
  same "reference: HEADERS" (.ok (Http2.headersFrame 1)) "000000010400000001"
  same "reference: DATA" (.ok (Http2.dataFrames 3 "abc".toUTF8 16384)) "000003000000000003616263"
  -- RSD's handshake request is the dictionary of the client handshake above.
  same "reference: RSD handshake request" (msg 0x101 1 (some (Rsd.handshakeRequest
      ⟨(List.replicate 16 (0xab : UInt8)).toArray⟩))).encode
    "920bb02901010000f0000000000000000100000000000000423713420500000000f00000e0000000050000004d6573736167655479706500009000000a00000048616e647368616b650000004d6573736167696e6750726f746f636f6c56657273696f6e0000000000400000070000000000000050726f70657274696573000000f000004c0000000200000052656d6f746558504356657273696f6e466c61677300000000400000060000000000000153656e73697469766550726f7065727469657356697369626c650000002000000100000053657276696365730000000000f000000400000000000000555549440000000000a00000abababababababababababababababab"

/-- Reading RSD's service directory. -/
def rsd : TestM Unit := do
  checkEq "RSD port from a string" (Rsd.port? (.string "61044")) (some 61044)
  checkEq "RSD port from an integer" (Rsd.port? (.uint64 61044)) (some 61044)
  checkEq "RSD port zero" (Rsd.port? (.string "0")) none
  checkEq "RSD port too large" (Rsd.port? (.uint64 65536)) none
  checkEq "RSD port not a number" (Rsd.port? (.string "61x")) none
  let entry (port : Xpc.Value) (props : Array (String × Xpc.Value)) : Xpc.Value :=
    .dict #[("Port", port), ("Entitlement", .string "ent"), ("Properties", .dict props)]
  let v : Xpc.Value := .dict #[
    ("MessageType", .string "Handshake"),
    ("Properties", .dict #[("UniqueDeviceID", .string "FAKE"), ("OSVersion", .uint64 27)]),
    ("Services", .dict #[
      ("shim", entry (.string "61001") #[]),
      ("xpc", entry (.uint64 61002) #[("UsesRemoteXPC", .bool true)]),
      ("zero", entry (.string "0") #[]),
      ("noport", .dict #[]),
      ("notdict", .string "x")])]
  let d := Rsd.decodeDirectory v
  checkEq "RSD directory: services read in order" (d.toOption.map fun d =>
      d.services.map fun s => (s.name, s.port, s.entitlement, s.usesRemoteXpc))
    (some #[("shim", 61001, some "ent", false), ("xpc", 61002, some "ent", true)])
  checkEq "RSD directory: unreadable entries are skipped by name" (d.toOption.map (·.skipped))
    (some #["zero", "noport", "notdict"])
  checkEq "RSD directory: string properties" (d.toOption.map fun d =>
    (d.property? "UniqueDeviceID", d.property? "OSVersion", (d.find? "xpc").map (·.port)))
    (some (some "FAKE", none, some 61002))
  check "RSD directory: no Services is an error"
    (Rsd.decodeDirectory (.dict #[("MessageType", .string "Handshake")]) matches .error _)

/-- XPC messages and values. -/
def xpc : TestM Unit := do
  let kv : Xpc.Message := { flags := 0x101, messageId := 1, body := some (.dict #[("k", .string "v")]) }
  checkEq "XPC message bytes" ((kv.encode).toOption.map (·.data.toList)) (some [
    0x92, 0x0b, 0xb0, 0x29, 0x01, 0x01, 0, 0, 0x24, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    0x42, 0x37, 0x13, 0x42, 5, 0, 0, 0,
    0, 0xf0, 0, 0, 0x14, 0, 0, 0, 1, 0, 0, 0,
    0x6b, 0, 0, 0, 0, 0x90, 0, 0, 2, 0, 0, 0, 0x76, 0, 0, 0])
  let empty : Xpc.Message := { flags := 0x400001, messageId := 0, body := none }
  checkEq "XPC message without a body" ((empty.encode).toOption.map (·.data.toList)) (some [
    0x92, 0x0b, 0xb0, 0x29, 0x01, 0, 0x40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  let rich : Xpc.Value := .dict #[
    ("null", .null), ("t", .bool true), ("f", .bool false), ("neg", .int64 (-5)),
    ("big", .uint64 0xffffffffffffffff), ("pi", .double 3.25), ("when", .date 1000),
    ("d0", .data .empty), ("d3", .data (bytes [1, 2, 3])), ("d4", .data (bytes [1, 2, 3, 4])),
    ("s", .string "héllo"), ("empty", .string ""), ("id", .uuid (bytes (List.range 16))),
    ("list", .array #[.uint64 1, .string "two", .array #[]]), ("nested", .dict #[("x", .dict #[])]),
    ("ft", .fileTransfer 7 (.dict #[("s", .uint64 3)]))]
  let back := do
    let bytes ← ({ flags := 0x10101, messageId := 9, body := some rich } : Xpc.Message).encode
    let .ok (.frame h payload rest) := Xpc.framing.step bytes | throw "not one frame"
    unless rest.isEmpty do throw "bytes after the frame"
    Xpc.Message.decode h payload
  checkEq "XPC values round-trip" (back.toOption.map fun m => (m.flags, m.messageId,
    m.body.map (·.render))) (some ((0x10101 : UInt32), (9 : UInt64), some rich.render))
  checkEq "XPC lookup" ((rich.get? "s").map (·.render)) (some "\"héllo\"")
  -- `render` shows `data` by its size alone, so compare the bytes themselves, at each amount
  -- of padding and at a size where encoding a byte at a time would be slow.
  checkEq "XPC data bytes" (((Xpc.Value.data (bytes [1, 2, 3])).encode 1).toOption.map
    (·.data.toList)) (some [0, 0x80, 0, 0, 3, 0, 0, 0, 1, 2, 3, 0])
  let framed (v : Xpc.Value) : Except String (Xpc.Value × Nat) := do
    let bytes ← ({ flags := 1, messageId := 0, body := some v } : Xpc.Message).encode
    let .ok (.frame h payload rest) := Xpc.framing.step bytes | throw "not one frame"
    unless rest.isEmpty do throw "bytes after the frame"
    let some back := (← Xpc.Message.decode h payload).body | throw "no body"
    return (back, payload.size)
  for n in [0, 1, 2, 3, 4, 5, 1048577] do
    let b := ByteArray.mk ((Array.range n).map (·.toUInt8))
    let ok := match framed (.dict #[("d", .data b), ("after", .uint64 7)]) with
      | .ok (back, size) =>
        (match back.get? "d", back.get? "after" with
          | some (.data b'), some (.uint64 k) => b'.data == b.data && k == 7
          | _, _ => false) &&
        -- The object header, the dictionary's header, `d`, the data's header and its padded
        -- bytes, `after` and the integer.
        size == 8 + 12 + 4 + 8 + (n + 3) / 4 * 4 + 8 + 12
      | .error _ => false
    check s!"XPC data of {n} bytes round-trips" ok
  -- An array's length counts its elements; a dictionary's counts its entries and their count.
  checkEq "XPC nested lengths" (((Xpc.Value.array #[.dict #[("k", .array #[.null])], .null]).encode
      4).toOption.map (·.data.toList)) (some [
    0, 0xe0, 0, 0, 0x24, 0, 0, 0, 2, 0, 0, 0,
    0, 0xf0, 0, 0, 0x18, 0, 0, 0, 1, 0, 0, 0,
    0x6b, 0, 0, 0, 0, 0xe0, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0x10, 0, 0,
    0, 0x10, 0, 0])
  checkEq "XPC values append to what is already encoded"
    ((Xpc.Value.encodeInto (bytes [9, 9]) 1 (.bool true)).toOption.map (·.data.toList))
    (some [9, 9, 0, 0x20, 0, 0, 1, 0, 0, 0])
  let nulKey : Xpc.Message :=
    { flags := 1, messageId := 0, body := some (.dict #[("a" ++ "\x00" ++ "b", .null)]) }
  check "XPC key with a NUL" (nulKey.encode matches .error _)
  checkEq "XPC bad magic" (errorOf (Xpc.framing.step (bytes (List.replicate 24 0)))) (some .badMagic)
  let tooDeep := (List.range 70).foldl (fun v _ => Xpc.Value.array #[v]) .null
  let deep : Xpc.Message := { flags := 1, messageId := 0, body := some tooDeep }
  check "XPC nesting limit" (deep.encode matches .error _)

/-- A random string mixing ASCII, XML metacharacters and non-ASCII characters. -/
private def randomString : IO String := do
  let alphabet := "abcXYZ019 <>&'\"\t-_.:é漢😀".toList.toArray
  let n ← IO.rand 0 24
  let mut s := ""
  for _ in [0:n] do
    s := s.push alphabet[← IO.rand 0 (alphabet.size - 1)]!
  return s

/-- Lockdown requests with random labels, domains and keys survive framing and XML: the frame
decodes, and the plist carries the same fields. -/
def requestProperties : TestM Unit := do
  let mut ok := true
  for _ in [0:200] do
    let label ← randomString
    let domain ← (do if (← IO.rand 0 1) == 0 then pure none else some <$> randomString)
    let key ← (do if (← IO.rand 0 1) == 0 then pure none else some <$> randomString)
    let req := Lockdown.Request.getValue domain key
    let back : Option Plist := do
      let bytes ← (req.encode label).toOption
      let .ok (.frame () payload rest) := Lockdown.framing.step bytes | none
      guard rest.isEmpty
      (decode payload).toOption
    if back != some (req.toPlist label) then
      ok := false
      IO.eprintln s!"request did not round-trip: {repr req} with label {repr label}"
  check "random lockdown requests round-trip" ok
  let mut ok2 := true
  for _ in [0:200] do
    let udid ← randomString
    let tag ← IO.rand 0 1000
    let req := Usbmux.Request.readPairRecord ⟨udid⟩
    let back : Option (Usbmux.Header × Plist) := do
      let bytes ← (req.encode {} tag.toUInt32).toOption
      let .ok (.frame h payload _) := Usbmux.framing.step bytes | none
      let p ← (Usbmux.decodeReply h payload).toOption
      pure (h, p)
    if back.map (·.1.tag) != some tag.toUInt32 ||
        (back.bind fun (_, p) => (p.getAs? (α := String) "PairRecordID").toOption) != some udid then
      ok2 := false
  check "random usbmux requests round-trip" ok2

/-- All wire tests. -/
def all : TestM Unit := do
  framing
  usbmux
  tracker
  lockdown
  requestProperties
  cdTunnel
  http2
  xpc
  referenceFixtures
  rsd

end LevitateTests.Wire
