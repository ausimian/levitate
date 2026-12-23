module

public import Domino
public import Culvert

/-!
# Sockets

A `Socket` is a byte stream that levitate reads and writes without knowing what carries it: a
connection tunnelled through usbmuxd, a TLS session over another socket, a TCP connection from
Lean's standard library, or one from a user-mode stack through a tunnel. A service written over
a `Socket` runs over any of them.

A socket is made from its carrier by a function that fills in the record, such as `ofDomino`.
A socket is itself a `Culvert.Transport`, the only instance of that class levitate needs, so TLS
can run over any socket and the TLS session is a socket again. Layers nest: a service on a device
can run over TLS, over a TCP connection, over a tunnel that is itself TLS over a usbmuxd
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

/-- A socket over a Unix domain socket from domino. -/
def ofDomino (c : Domino.Socket.Client) : Socket where
  recv? := c.recv?
  recvSelector := c.recvSelector
  sendAll := c.sendAll
  shutdown := c.shutdown
  close := c.close

/-- A socket over a TCP connection from Lean's standard library. -/
def ofTcp (c : TCP.Socket.Client) : Socket where
  recv? := c.recv?
  recvSelector := c.recvSelector
  sendAll := c.sendAll
  shutdown := c.shutdown
  close := c.close

/-- A socket over a TLS session, whatever carries the session. -/
def ofTls {α : Type} (s : Culvert.Stream α) : Socket where
  recv? := s.recv?
  recvSelector := s.recvSelector
  sendAll := s.sendAll
  shutdown := s.shutdown
  close := s.close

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
