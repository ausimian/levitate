module

public import Updraft.WebSocket.Base64
public import Updraft.WebSocket.Sha1

/-!
# The opening handshake's key and accept values

A client's `Sec-WebSocket-Key` is a nonce of 16 bytes, base64-encoded (RFC 6455 §4.1). The server
proves it read the request by answering with `Sec-WebSocket-Accept`: the base64 SHA-1 digest of the
key followed by a fixed GUID (RFC 6455 §4.2.2). Pure, with no I/O.
-/

public section

namespace Updraft.WebSocket

/-- The GUID appended to the key before hashing (RFC 6455 §1.3). -/
def acceptGuid : String := "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"

/-- Whether `key` is a valid `Sec-WebSocket-Key`: 16 bytes, strictly base64-encoded. -/
def isValidKey (key : String) : Bool :=
  match Base64.decode? key with
  | some nonce => nonce.size == 16
  | none => false

/-- The `Sec-WebSocket-Accept` value that answers `key`. -/
def acceptKey (key : String) : String :=
  Base64.encode (Sha1.hash (key ++ acceptGuid).toUTF8)

end Updraft.WebSocket
