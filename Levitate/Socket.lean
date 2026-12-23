module

public import Domino
public import Culvert

/-!
# Sockets

A `Socket` is a byte stream that levitate reads and writes without knowing what carries it: a
connection tunnelled through usbmuxd, a TLS session over another socket, a TCP connection from
Lean's standard library, or one from a user-mode stack through a tunnel. A service written over
a `Socket` runs over any of them.

Any `Culvert.Transport` can be made a socket, and a socket is itself a `Culvert.Transport`, so
TLS can run over any socket and the TLS session is a socket again. Layers nest: a service on a
device can run over TLS, over a TCP connection, over a tunnel that is itself TLS over a usbmuxd
connection.

A socket is a record of its operations rather than a type class, so that what carries it does
not appear in the types of the clients built on it: a lockdown client keeps the same type when
its connection switches to TLS (ADR 0006).

A socket has the operations of `Std.Http.Transport` too, but is not made an instance of it: that
class's `shutdown` must end the write side at once, and only what made the socket knows whether
its `shutdown` does, since a TLS socket's waits for the peer's close_notify.
-/

public section

namespace Levitate

open Std.Async

/-- culvert can run TLS over a Unix domain socket from domino. -/
instance : Culvert.Transport Domino.Socket.Client where
  recv? := Domino.Socket.Client.recv?
  sendAll := Domino.Socket.Client.sendAll
  shutdown := Domino.Socket.Client.shutdown
  close := Domino.Socket.Client.close

/-- A TLS session can carry another TLS session. -/
instance {α : Type} : Culvert.Transport (Culvert.Stream α) where
  recv? := Culvert.Stream.recv?
  sendAll := Culvert.Stream.sendAll
  shutdown := Culvert.Stream.shutdown
  close := Culvert.Stream.close

/-- A reliable, ordered byte stream, whatever carries it. It supports one read and one write in
flight, as `Culvert.Transport` does: a `recv?` and a selection on `recvSelector` are both reads,
so they must not be outstanding together. -/
structure Socket where
  /-- Receive up to the given number of bytes, or `none` at the end of the stream. A chunk is
  never empty. -/
  recv? : UInt64 → Async (Option ByteArray)
  /-- Select on received bytes, to wait on the socket and something else at once. It gives what
  `recv?` would. A selection that loses consumes nothing: the bytes stay for the next read. -/
  recvSelector : UInt64 → Selector (Option ByteArray)
  /-- Send buffers in order, returning once the socket has accepted them. -/
  sendAll : Array ByteArray → Async Unit
  /-- Shut down the write side, leaving reads open. For TLS this also sends close_notify and
  waits for the peer's. -/
  shutdown : Async Unit
  /-- Release the socket and interrupt outstanding operations. Idempotent. -/
  close : IO Unit

namespace Socket

/-- A socket over any transport culvert can use. `Culvert.Transport` has no selector, so the
transport's own is given beside it. -/
def of {α : Type} [Culvert.Transport α] (t : α)
    (recvSelector : UInt64 → Selector (Option ByteArray)) : Socket where
  recv? := Culvert.Transport.recv? t
  recvSelector := recvSelector
  sendAll := Culvert.Transport.sendAll t
  shutdown := Culvert.Transport.shutdown t
  close := Culvert.Transport.close t

/-- A socket over a Unix domain socket from domino. -/
def ofDomino (c : Domino.Socket.Client) : Socket :=
  .of c c.recvSelector

/-- A socket over a TCP connection from Lean's standard library. -/
def ofTcp (c : TCP.Socket.Client) : Socket :=
  .of c c.recvSelector

/-- A socket over a TLS session, whatever carries the session. -/
def ofTls {α : Type} (s : Culvert.Stream α) : Socket :=
  .of s s.recvSelector

/-- Send one buffer. -/
def send (s : Socket) (bytes : ByteArray) : Async Unit :=
  s.sendAll #[bytes]

/-- culvert can run TLS over any socket. -/
instance : Culvert.Transport Socket where
  recv? := Socket.recv?
  sendAll := Socket.sendAll
  shutdown := Socket.shutdown
  close := Socket.close

/-- Switch the socket to TLS as `config` requires, returning the TLS session as a socket.
`initialCiphertext` is what was already read from `s` after the plaintext ended. The session
owns `s`: closing it closes `s`, and a failed handshake closes `s` too. -/
def upgrade (s : Socket) (config : Culvert.ClientConfig)
    (initialCiphertext : ByteArray := .empty) : Async Socket :=
  Socket.ofTls <$> Culvert.Stream.upgrade s config (initialCiphertext := initialCiphertext)

end Socket

end Levitate
