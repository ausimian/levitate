module

public import Plister
public import Leavitate.Wire.Error

/-!
# Reading replies

Helpers for reading fields of reply plists, reporting problems as protocol errors.
-/

public section

namespace Leavitate.Wire

open Plister

/-- Encode a plist as XML for a request. -/
def toXml (p : Plist) : Except Error ByteArray :=
  (encodeXmlBytes p).mapError (.protocol ∘ .encode)

/-- Decode a reply payload. -/
def ofBytes (b : ByteArray) : Except Error Plist :=
  (decode b).mapError (.protocol ∘ .decode)

/-- A required field of a reply. -/
def field [FromPlist α] (p : Plist) (key : String) : Except Error α :=
  (p.getAs? key).mapError fun e => .protocol (.unexpectedReply s!"{key}: {e}")

/-- An optional field of a reply. -/
def field? [FromPlist α] (p : Plist) (key : String) : Except Error (Option α) :=
  (p.getAsOpt? key).mapError fun e => .protocol (.unexpectedReply s!"{key}: {e}")

end Leavitate.Wire
