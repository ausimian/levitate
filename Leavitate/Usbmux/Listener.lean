module

public import Std.Data.HashMap
public import Std.Sync.Channel
public import Std.Sync.Mutex
public import Leavitate.Usbmux.Client

/-!
# Listening for devices

A `Listener` holds a usbmuxd connection that `Listen` has turned into a stream of attach and
detach messages. A reader task applies each message to a `Tracker` and passes the resulting
device event to every `Subscription`. Subscribers pull events from their own channel. A new
subscriber first receives an attach event for each device attached now, then the live events.

## Reference cycles

Lean frees memory by reference counting and cannot reclaim a cycle, so the shared `Registry` must
never hold a closure, a `Subscription` or a `Listener`. It holds channels, which hold only queued
events. A subscription refers to the registry to remove itself, and the reader refers to it to
publish; nothing refers back. This is why subscribers pull from channels instead of registering
callbacks (ADR 0004). The reader task's handle is kept nowhere: it ends when the socket closes,
and reports how through a promise.
-/

public section

namespace Leavitate.Usbmux

open Std Std.Async Leavitate.Wire Leavitate.Wire.Usbmux

/-- The state the reader and the subscriptions share. It must never hold a closure, a
`Subscription` or a `Listener`: see the module documentation. -/
structure Registry where
  /-- The devices attached now. -/
  tracker : Tracker := {}
  /-- Each live subscription's channel, by subscription ID. -/
  subscribers : HashMap Nat (CloseableChannel DeviceEvent) := {}
  /-- The ID of the next subscription. -/
  nextId : Nat := 0
  /-- Whether the listener has ended, so that no channel will receive another event. -/
  ended : Bool := false

namespace Registry

/-- Close a channel, which may already be closed. -/
def closeChannel (ch : CloseableChannel α) : BaseIO Unit :=
  discard ch.close.toBaseIO

/-- Apply a usbmuxd message and pass the resulting event to every subscriber. -/
def publish (registry : Mutex Registry) (raw : RawEvent) : BaseIO Unit :=
  registry.atomically do
    let r ← get
    let (tracker, event?) := r.tracker.apply raw
    set { r with tracker }
    if let some event := event? then
      -- Unbounded channels: sending never waits, and fails only on a closed channel.
      for (_, ch) in r.subscribers do discard (ch.trySend event)

/-- End every subscription. Later subscriptions start closed. Ending twice does nothing more. -/
def finish (registry : Mutex Registry) : BaseIO Unit :=
  registry.atomically do
    let r ← get
    for (_, ch) in r.subscribers do closeChannel ch
    set { r with subscribers := {}, ended := true }

end Registry

/-- A subscriber's stream of device events. -/
structure Subscription where
  /-- The subscription's ID in the registry. -/
  id : Nat
  /-- The events not yet read. -/
  events : CloseableChannel DeviceEvent
  /-- The registry, to remove this subscription from. -/
  registry : Mutex Registry

namespace Subscription

/-- The next device event, or `none` once the subscription or its listener has ended. -/
def recv (s : Subscription) : Async (Option DeviceEvent) := do
  await (← s.events.recv)

/-- A selector for the next device event, for `Selectable.one`: `none` once the subscription or
its listener has ended. -/
def recvSelector (s : Subscription) : Selector (Option DeviceEvent) :=
  s.events.recvSelector

/-- Stop receiving events. Events already queued can still be read, then `recv` gives `none`.
Unsubscribing again does nothing. -/
def unsubscribe (s : Subscription) : IO Unit := do
  s.registry.atomically (m := BaseIO) (modify fun r => { r with subscribers := r.subscribers.erase s.id })
  Registry.closeChannel s.events

end Subscription

/-- A usbmuxd connection listening for devices being attached and detached. -/
structure Listener where
  /-- The socket to usbmuxd, which now carries only attach and detach messages. -/
  socket : Domino.Socket.Client
  /-- The state shared with the reader and the subscriptions. -/
  registry : Mutex Registry
  /-- Whether `close` was called, so the reader's failure is the expected end. -/
  closing : IO.Ref Bool
  /-- How the reader ended. -/
  outcome : IO.Promise (Except Error Unit)

namespace Listener

/-- Read usbmuxd's messages until the stream ends or fails. -/
private partial def readEvents (stream : Stream) (registry : Mutex Registry) : LeavitateM Unit := do
  let (h, payload) ← stream.readFrame framing
  if let some raw ← liftExcept (decodeEvent (← liftExcept (decodeReply h payload))) then
    Registry.publish registry raw
  readEvents stream registry

/-- Start reading events from a socket on which usbmuxd has accepted `Listen`. `stream` may
already hold the first messages. -/
def start (socket : Domino.Socket.Client) (stream : Stream) : LeavitateM Listener := do
  let registry ← Mutex.new ({} : Registry)
  let closing ← IO.mkRef false
  let outcome ← @IO.Promise.new _ ⟨.ok ()⟩
  transport <| background (t := AsyncTask) do
    let result ← try (readEvents stream registry).run catch e => pure (.error (.transport e))
    -- Before `finish` wakes the subscribers: one that calls `close` on seeing the end must not
    -- turn a failure into success.
    let result := if ← closing.get then .ok () else result
    Registry.finish registry
    try socket.close catch _ => pure ()
    outcome.resolve result
  return { socket, registry, closing, outcome }

/-- Subscribe to device events. The first events are an attach for each device attached now,
in the order they attached. A listener that has ended gives a subscription that has ended. -/
def subscribe (l : Listener) : IO Subscription :=
  l.registry.atomically (m := BaseIO) do
    let events ← CloseableChannel.new
    let r ← get
    let id := r.nextId
    if r.ended then
      Registry.closeChannel events
      set { r with nextId := id + 1 }
    else
      for event in r.tracker.snapshot do discard (events.trySend event)
      set { r with subscribers := r.subscribers.insert id events, nextId := id + 1 }
    return { id, events, registry := l.registry }

/-- Run `f` with a new subscription, unsubscribing afterwards. -/
def withSubscription (l : Listener) (f : Subscription → LeavitateM α) : LeavitateM α := do
  let s ← l.subscribe
  try f s finally s.unsubscribe

/-- Stop listening: every subscription ends, and `wait` succeeds unless usbmuxd's stream had
already failed. -/
def close (l : Listener) : IO Unit := do
  l.closing.set true
  Registry.finish l.registry
  l.socket.close

/-- Wait for the listener to end: successfully after `close`, otherwise with the reason usbmuxd's
stream ended, such as `unexpectedEof` when usbmuxd closed it. -/
def wait (l : Listener) : LeavitateM Unit := do
  match ← await l.outcome.result? with
  | some result => liftExcept result
  | none => throw (.invalidState "the listener's reader stopped without a result")

end Listener

/-- Turn the client's connection into a listener. The listener owns the socket, so the client
cannot be used afterwards. -/
def Client.listen (c : Client) : LeavitateM Listener := do
  liftExcept (decodeListen (← c.request .listen))
  c.retired.set (some "listen")
  Listener.start c.socket c.stream

/-- Listen for devices on a new connection to usbmuxd. -/
def listen (config : Config := {}) : LeavitateM Listener := do
  let c ← Client.open config
  try c.listen
  catch e =>
    c.close
    throw e

/-- Run `f` with a new listener, closing it afterwards. -/
def withListener (config : Config) (f : Listener → LeavitateM α) : LeavitateM α := do
  let l ← listen config
  try f l finally l.close

end Leavitate.Usbmux
