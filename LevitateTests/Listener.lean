module

public import Levitate.Usbmux
public import LevitateTests.Harness
public import LevitateTests.Usbmux

/-!
# Listener tests

The listener against a fake usbmuxd that answers `Listen` and then sends the messages a test
script gives it. The test pushes messages into the script as it goes, so it knows which have been
sent when it subscribes.
-/

public section

namespace LevitateTests.Listener

open Std Std.Async Levitate Levitate.Wire Levitate.Wire.Usbmux Plister
open LevitateTests.Usbmux (runM errOf frame result withServer)

/-- Serve one usbmuxd connection: answer `Listen` with `reply`, sent in the same write as the
first scripted message, then send each message `script` gives, and close the connection when the
script is closed. -/
partial def serveListen (reply : Plist) (script : CloseableChannel Plist)
    (client : Domino.Socket.Client) : Async Unit := do
  let stream ← Stream.ofSocket (Socket.ofDomino client)
  let serve : LevitateM Unit := do
    let (h, payload) ← stream.readFrame framing
    discard (liftExcept (decodeReply h payload))
    let first ← await (← script.recv)
    stream.send (frame h.tag reply ++ (first.map (frame 0)).getD .empty)
    if first.isSome then
      let rec loop : LevitateM Unit := do
        if let some p ← await (← script.recv) then
          stream.send (frame 0 p)
          loop
      loop
  discard serve.run
  client.close

/-- An `Attached` message. -/
def attached (id : Nat) (udid : String) (conn : String := "USB") : Plist :=
  .dict #[("MessageType", .string "Attached"), ("DeviceID", .int id), ("Properties", .dict #[
    ("ConnectionType", .string conn), ("SerialNumber", .string udid)])]

/-- A message about a device that carries only its attachment ID, such as `Detached`. -/
def message (kind : String) (id : Nat) : Plist :=
  .dict #[("MessageType", .string kind), ("DeviceID", .int id)]

/-- Push messages into the script. -/
def push (script : CloseableChannel Plist) (ps : List Plist) : BaseIO Unit :=
  for p in ps do discard (script.trySend p)

/-- Close the script, so the fake closes the connection. -/
def endScript (script : CloseableChannel Plist) : BaseIO Unit :=
  discard script.close.toBaseIO

/-- Run `f` against a fake usbmuxd whose script starts with `first`. -/
def withListenFake (first : List Plist) (f : CloseableChannel Plist → Usbmux.Config → LevitateM α)
    (reply : Plist := result 0) : IO (Except Error α) := do
  let script ← CloseableChannel.new
  push script first
  try
    withServer (serveListen reply script) fun path =>
      runM (f script { socketPath := path, timeoutMs := 300 })
  finally endScript script

/-- An event as `kind id udid`, for comparing. -/
def describe : DeviceEvent → String
  | .attached e => s!"attached {e.attachmentId.value} {e.udid}"
  | .detached e => s!"detached {e.attachmentId.value} {e.udid}"

/-- The next event, described, or `none` once the subscription has ended. A hang fails as a
timeout instead of stopping the suite. -/
def next (s : Usbmux.Subscription) : LevitateM (Option String) :=
  withDeadline 2000 "next event" (pure ()) (transport ((·.map describe) <$> s.recv))

/-- The next `n` events. -/
def nextN (s : Usbmux.Subscription) (n : Nat) : LevitateM (List (Option String)) :=
  (List.range n).mapM fun _ => next s

/-- How `wait` ends, within a deadline. -/
def waitResult (l : Usbmux.Listener) : LevitateM (Option String) :=
  withDeadline 2000 "listener end" (pure ())
    (tryCatch (do l.wait; pure none) fun e => pure (some (toString e)))

/-- The listener against the fake. -/
def all : TestM Unit := do
  let r ← withListenFake [attached 7 "a"] fun script cfg => Usbmux.withListener cfg fun l => do
    let s ← l.subscribe
    push script [message "Paired" 7, message "Bogus" 7, attached 8 "b" "Network",
      message "Detached" 7, message "Detached" 99, attached 9 "c"]
    let events ← nextN s 4
    endScript script
    return (events, ← next s, ← waitResult l)
  checkEq "events in order, detach filled in, others skipped" (r.toOption.map (·.1))
    (some [some "attached 7 a", some "attached 8 b", some "detached 7 a", some "attached 9 c"])
  checkEq "subscription ends with usbmuxd's stream" (r.toOption.map (·.2.1)) (some none)
  checkEq "wait reports why the stream ended" (r.toOption.map (·.2.2))
    (some (some "protocol: unexpected end of stream"))
  let r ← withListenFake [attached 7 "a"] fun script cfg => Usbmux.withListener cfg fun l => do
    let s1 ← l.subscribe
    let first ← next s1
    push script [attached 8 "b"]
    let second ← next s1
    let s2 ← l.subscribe
    let snapshot ← nextN s2 2
    s1.unsubscribe
    push script [message "Detached" 7]
    let live ← next s2
    let afterUnsubscribe ← next s1
    s1.unsubscribe
    l.close
    let afterClose ← next s2
    let waited ← waitResult l
    let s3 ← l.subscribe
    return ([first, second], snapshot, live, afterUnsubscribe, afterClose, waited, ← next s3)
  checkEq "first subscriber" (r.toOption.map (·.1)) (some [some "attached 7 a", some "attached 8 b"])
  checkEq "late subscriber gets the attached devices first" (r.toOption.map (·.2.1))
    (some [some "attached 7 a", some "attached 8 b"])
  checkEq "late subscriber gets live events" (r.toOption.map (·.2.2.1)) (some (some "detached 7 a"))
  checkEq "no events after unsubscribe" (r.toOption.map (·.2.2.2.1)) (some none)
  checkEq "close ends subscriptions" (r.toOption.map (·.2.2.2.2.1)) (some none)
  checkEq "wait succeeds after close" (r.toOption.map (·.2.2.2.2.2.1)) (some none)
  checkEq "subscription after the end has ended" (r.toOption.map (·.2.2.2.2.2.2)) (some none)
  if let .error e := r then IO.eprintln s!"   {e}"
  let r ← withListenFake [message "Attached" 7] fun _ cfg => Usbmux.withListener cfg fun l => do
    let s ← l.subscribe
    return (← next s, ← waitResult l)
  checkEq "malformed attach ends the subscription" (r.toOption.map (·.1)) (some none)
  check "malformed attach is a protocol error"
    (r.toOption.any (·.2.any (·.startsWith "protocol: unexpected reply: Properties")))
    (toString (r.toOption.map (·.2)))
  let r ← withListenFake [] (reply := result 1) fun script cfg => do
    endScript script
    discard (Usbmux.listen cfg)
  checkEq "listen refused" (errOf r) (some "usbmuxd: Levitate.UsbmuxResult.badCommand")
  let r ← withListenFake [attached 7 "a"] fun script cfg => do
    let l ← Usbmux.withClient cfg (·.listen)
    try
      let s ← l.subscribe
      let first ← next s
      push script [attached 8 "b"]
      return [first, ← next s]
    finally l.close
  checkEq "closing the client leaves the listener's socket open" r.toOption
    (some [some "attached 7 a", some "attached 8 b"])
  let r ← withListenFake [attached 7 "a"] fun _ cfg => Usbmux.withClient cfg fun c => do
    let l ← c.listen
    try c.listDevices finally l.close
  checkEq "client unusable after listen" (errOf r)
    (some "invalid state: usbmuxd client used after listen")

end LevitateTests.Listener
