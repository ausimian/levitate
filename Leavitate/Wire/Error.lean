module

public import Plister
public import Leavitate.Wire.Frame
public import Leavitate.Wire.Ids

/-!
# Errors

Everything that can go wrong talking to usbmuxd or lockdown, from the transport up.
-/

public section

namespace Leavitate

/-- A non-zero result code from usbmuxd. -/
inductive UsbmuxResult where
  /-- usbmuxd did not understand the request. -/
  | badCommand
  /-- No such device is attached. -/
  | badDevice
  /-- The device refused the connection to the requested port. -/
  | connectionRefused
  /-- The device has no service on the requested port. -/
  | noSuchService
  /-- usbmuxd does not support the requested protocol version. -/
  | badVersion
  /-- Any other code. -/
  | other (code : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace UsbmuxResult

/-- The result a usbmuxd `Number` names, or `none` for success. -/
def ofCode? : Nat → Option UsbmuxResult
  | 0 => none
  | 1 => some .badCommand
  | 2 => some .badDevice
  | 3 => some .connectionRefused
  | 4 => some .noSuchService
  | 6 => some .badVersion
  | n => some (.other n)

end UsbmuxResult

/-- An `Error` string from lockdown. -/
inductive LockdownError where
  /-- The device is locked with a passcode. -/
  | passwordProtected
  /-- The user has not yet answered the trust dialog. -/
  | pairingDialogResponsePending
  /-- The user declined to trust this host. -/
  | userDeniedPairing
  /-- The device does not recognise the pair record's host. -/
  | invalidHostId
  /-- The value cannot be read in the current state, for example without a session. -/
  | getProhibited
  /-- The value cannot be written. -/
  | setProhibited
  /-- The requested property does not exist. -/
  | missingValue
  /-- The requested service does not exist. -/
  | invalidService
  /-- The connection is not in a state lockdown accepts. -/
  | invalidConnection
  /-- The request needs a session and there is none. -/
  | sessionInactive
  /-- Any other error string. -/
  | other (name : String)
  deriving DecidableEq, Repr, Inhabited

namespace LockdownError

/-- The error a lockdown `Error` string names. -/
def ofString : String → LockdownError
  | "PasswordProtected" => .passwordProtected
  | "PairingDialogResponsePending" => .pairingDialogResponsePending
  | "UserDeniedPairing" => .userDeniedPairing
  | "InvalidHostID" => .invalidHostId
  | "GetProhibited" => .getProhibited
  | "SetProhibited" => .setProhibited
  | "MissingValue" => .missingValue
  | "InvalidService" => .invalidService
  | "InvalidConnection" => .invalidConnection
  | "SessionInactive" => .sessionInactive
  | s => .other s

/-- The `Error` string lockdown uses for this error. -/
def toString : LockdownError → String
  | .passwordProtected => "PasswordProtected"
  | .pairingDialogResponsePending => "PairingDialogResponsePending"
  | .userDeniedPairing => "UserDeniedPairing"
  | .invalidHostId => "InvalidHostID"
  | .getProhibited => "GetProhibited"
  | .setProhibited => "SetProhibited"
  | .missingValue => "MissingValue"
  | .invalidService => "InvalidService"
  | .invalidConnection => "InvalidConnection"
  | .sessionInactive => "SessionInactive"
  | .other s => s

instance : ToString LockdownError := ⟨LockdownError.toString⟩

/-- No error string is lost: reading a string and writing it back gives the same string. -/
theorem toString_ofString (s : String) : (ofString s).toString = s := by
  unfold ofString
  split <;> rfl

end LockdownError

/-- A reply that breaks the usbmuxd or lockdown protocol. -/
inductive ProtocolError where
  /-- The bytes are not a valid frame. -/
  | frame (e : Wire.FrameError)
  /-- A request could not be encoded as a plist. -/
  | encode (e : Plister.EncodeError)
  /-- A reply is not a valid plist. -/
  | decode (e : Plister.DecodeError)
  /-- A reply is a valid plist but not the one expected. -/
  | unexpectedReply (detail : String)
  /-- The stream ended in the middle of a frame, or before a reply. -/
  | unexpectedEof
  deriving Repr

instance : ToString ProtocolError where
  toString
    | .frame e => s!"invalid frame: {repr e}"
    | .encode e => s!"cannot encode request: {e}"
    | .decode e => s!"cannot decode reply: {e}"
    | .unexpectedReply d => s!"unexpected reply: {d}"
    | .unexpectedEof => "unexpected end of stream"

/-- Why talking to usbmuxd or a device failed. -/
inductive Error where
  /-- The socket or TLS layer failed. -/
  | transport (e : IO.Error)
  /-- usbmuxd answered with a non-zero result. -/
  | usbmux (result : UsbmuxResult)
  /-- Lockdown answered with an error. -/
  | lockdown (e : LockdownError)
  /-- A reply broke the protocol. -/
  | protocol (e : ProtocolError)
  /-- An operation did not finish in time. -/
  | timeout (operation : String)
  /-- No attached USB device matches: the requested UDID, or any device if none was given. -/
  | deviceNotFound (udid : Option UDID)
  /-- Several USB devices are attached and none was chosen. -/
  | multipleDevices (udids : Array UDID)
  /-- usbmuxd has no pair record for the device: it has not trusted this host. -/
  | notPaired (udid : UDID)
  /-- usbmuxd could not be reached at its socket. -/
  | usbmuxdUnreachable (socketPath : String) (detail : String)
  /-- An argument is not acceptable, such as a UDID that is not a plain name. -/
  | invalidArgument (detail : String)
  /-- An operation was used out of order, such as a usbmuxd client after `connect`. -/
  | invalidState (detail : String)

instance : ToString Error where
  toString
    | .transport e => s!"transport: {e}"
    | .usbmux r => s!"usbmuxd: {repr r}"
    | .lockdown e => s!"lockdown: {e}"
    | .protocol e => s!"protocol: {e}"
    | .timeout op => s!"timed out: {op}"
    | .deviceNotFound none => "no USB device attached"
    | .deviceNotFound (some u) => s!"device {u} is not attached by USB"
    | .multipleDevices us => s!"several USB devices attached; choose one of {us.toList.map (·.value)}"
    | .notPaired u => s!"device {u} has not trusted this computer: no pair record"
    | .usbmuxdUnreachable p d => s!"cannot reach usbmuxd at {p}: {d}"
    | .invalidArgument d => s!"invalid argument: {d}"
    | .invalidState d => s!"invalid state: {d}"

end Leavitate
