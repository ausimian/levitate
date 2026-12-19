module

public import Levitate.Socket
public import Levitate.Usbmux.Monad

/-!
# Framed byte streams

A `Stream` is a socket with a read buffer. Frames are read with the proved `Framing.readFrame`, and bytes received after a
frame stay in the buffer for the next read.
-/

public section

namespace Levitate

open Std.Async Levitate.Wire

/-- The most bytes requested from the transport in one read. TLS records are at most 16 KiB. -/
def recvChunk : UInt64 := 16384

/-- A socket with a read buffer. -/
structure Stream where
  /-- The socket the stream reads and writes. -/
  socket : Socket
  /-- Bytes received but not yet read as a frame. -/
  buffer : IO.Ref ByteArray

namespace Stream

/-- A stream over a socket, starting with an empty buffer. -/
def ofSocket (s : Socket) : IO Stream := do
  return { socket := s, buffer := ← IO.mkRef .empty }

/-- Close the stream's socket. -/
def close (s : Stream) : IO Unit :=
  s.socket.close

/-- Send bytes. -/
def send (s : Stream) (bytes : ByteArray) : LevitateM Unit :=
  transport (s.socket.send bytes)

/-- Read one frame, receiving more bytes as needed. Bytes after the frame stay buffered. -/
def readFrame {Meta : Type} (s : Stream) (F : Framing Meta) : LevitateM (Meta × ByteArray) := do
  let buf ← s.buffer.swap .empty
  match ← F.readFrame (transport (s.socket.recv? recvChunk)) buf with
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

end Levitate
