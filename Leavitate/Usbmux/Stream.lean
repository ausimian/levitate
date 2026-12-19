module

public import Domino
public import Culvert
public import Leavitate.Usbmux.Monad

/-!
# Framed byte streams

A `Stream` is a byte stream with a read buffer: a socket tunnelled through usbmuxd, or a TLS
session over one. Frames are read with the proved `Framing.readFrame`, and bytes received after a
frame stay in the buffer for the next read.
-/

public section

namespace Leavitate

open Std.Async Leavitate.Wire

/-- culvert can run TLS over a Unix domain socket from domino. -/
instance : Culvert.Transport Domino.Socket.Client where
  recv? := Domino.Socket.Client.recv?
  sendAll := Domino.Socket.Client.sendAll
  shutdown := Domino.Socket.Client.shutdown
  close := Domino.Socket.Client.close

/-- The most bytes requested from the transport in one read. TLS records are at most 16 KiB. -/
def recvChunk : UInt64 := 16384

/-- A byte stream with a read buffer. -/
structure Stream where
  /-- Receive up to the given number of bytes, or `none` at the end of the stream. -/
  recv : UInt64 → Async (Option ByteArray)
  /-- Send buffers in order. -/
  sendAll : Array ByteArray → Async Unit
  /-- Release the stream. -/
  close : IO Unit
  /-- Bytes received but not yet read as a frame. -/
  buffer : IO.Ref ByteArray

namespace Stream

/-- A stream over a domino socket. -/
def ofSocket (s : Domino.Socket.Client) : IO Stream := do
  return { recv := s.recv?, sendAll := s.sendAll, close := s.close, buffer := ← IO.mkRef .empty }

/-- A stream over a TLS session, starting with an empty buffer. -/
def ofTls (s : Culvert.Stream Domino.Socket.Client) : IO Stream := do
  return { recv := s.recv?, sendAll := s.sendAll, close := s.close, buffer := ← IO.mkRef .empty }

/-- Send bytes. -/
def send (s : Stream) (bytes : ByteArray) : LeavitateM Unit :=
  transport (s.sendAll #[bytes])

/-- Read one frame, receiving more bytes as needed. Bytes after the frame stay buffered. -/
def readFrame {Meta : Type} (s : Stream) (F : Framing Meta) : LeavitateM (Meta × ByteArray) := do
  let buf ← s.buffer.swap .empty
  match ← F.readFrame (transport (s.recv recvChunk)) buf with
  | .error e => throw (.protocol (.frame e))
  | .ok (.eof rest) =>
    s.buffer.set rest
    throw (.protocol .unexpectedEof)
  | .ok (.frame m payload rest) =>
    s.buffer.set rest
    return (m, payload)

/-- Take the buffered bytes, leaving the buffer empty. -/
def takeBuffered (s : Stream) : IO ByteArray :=
  s.buffer.swap .empty

end Stream

end Leavitate
