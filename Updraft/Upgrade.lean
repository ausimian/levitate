module

public import Std.Async.ContextAsync
public import Std.Http.Transport

/-!
# Protocol upgrade

A handler asks for a protocol upgrade, such as WebSocket, by returning a `101 Switching Protocols`
response whose extensions carry an `UpgradeCallback`. Once the `101` head is written, the server
stops speaking HTTP on the connection and calls the callback with an `UpgradedStream`: the
connection's socket, with the bytes the client already sent after the request.
-/

public section

namespace Updraft

open Std Std.Async Std.Http

/--
A connection handed over after a `101 Switching Protocols` response. It reads the bytes the client
sent after the upgrade request first, in order, then reads the socket. It is a `Transport`, so code
for the upgraded protocol can work with any transport.

Closing it more than once closes the socket once.
-/
structure UpgradedStream where
  private mk ::
  /-- Receive up to the given number of bytes from the socket, or `none` once it is closed. -/
  private recvSocket : UInt64 → Async (Option ByteArray)
  /-- A selector for `recvSocket`. -/
  private recvSocketSelector : UInt64 → Selector (Option ByteArray)
  /-- Send buffers in order. -/
  private sendAllSocket : Array ByteArray → Async Unit
  /-- Shut down the socket's write side, or return `false` if the socket cannot. -/
  private shutdownSocket : Async Bool
  /-- Close the socket. -/
  private closeSocket : IO Unit
  /-- Bytes read from the socket before the handover and not yet received. -/
  private leftover : IO.Ref ByteArray
  /-- Set once the stream is closed. -/
  private closed : IO.Ref Bool

namespace UpgradedStream

/--
Wraps `socket`, whose next bytes are `leftover`: the bytes read past the upgrade request.
-/
def ofTransport [Transport α] (socket : α) (leftover : ByteArray) : BaseIO UpgradedStream :=
  return {
    recvSocket := Transport.recv socket
    recvSocketSelector := Transport.recvSelector socket
    sendAllSocket := Transport.sendAll socket
    shutdownSocket := Transport.shutdown socket
    closeSocket := Transport.close socket
    leftover := ← IO.mkRef leftover
    closed := ← IO.mkRef false
  }

/--
Splits up to `size` bytes off the front of `bytes`, returning them and the rest, or `none` and
`bytes` unchanged when `bytes` is empty or `size` is `0`.
-/
def splitLeftover (size : UInt64) (bytes : ByteArray) : Option ByteArray × ByteArray :=
  if bytes.isEmpty || size == 0 then
    (none, bytes)
  else
    let n := min size.toNat bytes.size
    (some (bytes.extract 0 n), bytes.extract n bytes.size)

/-- The bytes split off come first, followed by the rest: none is lost or reordered. -/
theorem splitLeftover_append {size : UInt64} {bytes taken rest : ByteArray}
    (h : splitLeftover size bytes = (some taken, rest)) : taken ++ rest = bytes := by
  unfold splitLeftover at h
  split at h
  · cases h
  · simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [ByteArray.extract_append_extract, Nat.zero_min,
      Nat.max_eq_right (Nat.min_le_right _ _), ByteArray.extract_zero_size]

/-- At most `size` bytes are split off. -/
theorem size_le_of_splitLeftover {size : UInt64} {bytes taken rest : ByteArray}
    (h : splitLeftover size bytes = (some taken, rest)) : taken.size ≤ size.toNat := by
  unfold splitLeftover at h
  split at h
  · cases h
  · simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [ByteArray.size_extract]
    omega

/--
Takes up to `size` of the bytes left over from the handover. Returns `none` once none are left, or
for a `size` of `0`, which the socket answers instead, as it would without left-over bytes.
-/
private def takeLeftover (stream : UpgradedStream) (size : UInt64) : BaseIO (Option ByteArray) :=
  stream.leftover.modifyGet (splitLeftover size)

/--
Receives up to `size` bytes: those left over from the handover first, then from the socket. Returns
`none` once the client has closed its side.
-/
def recv (stream : UpgradedStream) (size : UInt64) : Async (Option ByteArray) := do
  if let some bytes ← stream.takeLeftover size then
    return some bytes
  stream.recvSocket size

/--
A selector for `recv`. Bytes left over from the handover are ready at once.
-/
def recvSelector (stream : UpgradedStream) (size : UInt64) : Selector (Option ByteArray) :=
  let socket := stream.recvSocketSelector size
  {
    tryFn := do
      if let some bytes ← stream.takeLeftover size then
        return some (some bytes)
      socket.tryFn
    -- Left-over bytes never arrive later: a selector that waits found none in `tryFn`.
    registerFn := socket.registerFn
    unregisterFn := socket.unregisterFn
  }

/-- Sends `data` in order. -/
def sendAll (stream : UpgradedStream) (data : Array ByteArray) : Async Unit :=
  stream.sendAllSocket data

/--
Shuts down the write side: the client reads the end of the stream after everything already sent.
Returns `false` if the underlying transport cannot.
-/
def shutdown (stream : UpgradedStream) : Async Bool :=
  stream.shutdownSocket

/--
Closes the stream, dropping any bytes left over from the handover: reads after closing go to the
closed socket. Closing it again does nothing.
-/
def close (stream : UpgradedStream) : IO Unit := do
  -- Dropped before the stream is marked closed, so no `close` returns while they are readable.
  stream.leftover.set .empty
  unless ← stream.closed.modifyGet (fun closed => (closed, true)) do
    stream.closeSocket

instance : Transport UpgradedStream where
  recv := recv
  recvSelector := recvSelector
  sendAll := sendAll
  shutdown := shutdown
  close := close

end UpgradedStream

/--
Carried in the extensions of a `101 Switching Protocols` response to ask the server to hand the
connection over. Once the `101` head is written, the server calls `onUpgrade` with the connection,
and closes the stream when it returns.

`onUpgrade` runs in the connection's cancellation context, so the connection still counts against
`Config.maxConnections`, and `Server.waitShutdown` waits for it to return. Server shutdown cancels
the context, but does not interrupt the callback: it must watch the context, for example by
selecting on `ContextAsync.doneSelector` as it reads, and return once it is cancelled.

The server checks only that HTTP allows the upgrade (an HTTP/1.1 request without a body). The
handler checks the negotiation: that the request asks for an upgrade, with `upgrade` in its
`Connection` field, and that the protocol it switches to is one the request's `Upgrade` field
offers (RFC 9110 §7.8).

`Extensions` uses the type's name as the key, so the callback keeps a structure type of its own.
-/
structure UpgradeCallback where
  /-- Speaks the upgraded protocol on the connection. -/
  onUpgrade : UpgradedStream → ContextAsync Unit
deriving TypeName

/--
Makes the response ask for an upgrade: its status becomes `101 Switching Protocols` and its
extensions carry `onUpgrade`. The handler still sets the `Upgrade` field and a `Connection` field
with the `upgrade` option (RFC 9110 §7.8).
-/
def _root_.Std.Http.Response.Builder.upgrade (builder : Response.Builder)
    (onUpgrade : UpgradedStream → ContextAsync Unit) : Response.Builder :=
  builder.status .switchingProtocols |>.extension (UpgradeCallback.mk onUpgrade)

/--
Encodes the head of a `101` response. Unlike a final response, it has no body, so any
`Content-Length` or `Transfer-Encoding` field the handler set is dropped (RFC 9110 §8.6, §15.2).
The status line carries HTTP/1.1, as the machine writes it for every response.
-/
def encodeUpgradeHead (head : Response.Head) : ByteArray :=
  open Std.Http.Internal in
  let headers := head.headers.erase .contentLength |>.erase .transferEncoding
  ByteArray.empty ++ Version.v11 ++ ' ' ++ head.status ++ "\r\n" ++ headers ++ "\r\n"

end Updraft
