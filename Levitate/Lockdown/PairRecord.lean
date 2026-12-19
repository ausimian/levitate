module

public import Levitate.Usbmux

/-!
# Pair records

The credentials that let a host start a session with a device. usbmuxd stores them and hands them
out by UDID; they can also be read from the files usbmuxd keeps them in.
-/

public section

namespace Levitate

open Plister Levitate.Wire

/-- The credentials that establish trust between this host and a device. -/
structure PairRecord where
  /-- Identifies this host to the device. -/
  hostId : String
  /-- Identifies the host's usbmuxd installation. -/
  systemBUID : String
  /-- The host's certificate, in PEM. -/
  hostCertificate : ByteArray
  /-- The host's private key, in PEM. -/
  hostPrivateKey : ByteArray
  /-- The device's certificate, in PEM. -/
  deviceCertificate : ByteArray

/-- Shows the identifiers and certificate sizes, never the private key. -/
instance : Repr PairRecord where
  reprPrec r _ := .text s!"\{ hostId := {repr r.hostId}, systemBUID := {repr r.systemBUID}, \
    hostCertificate := <{r.hostCertificate.size} bytes>, hostPrivateKey := <redacted>, \
    deviceCertificate := <{r.deviceCertificate.size} bytes> }"

namespace PairRecord

/-- How to switch a connection to the device to TLS with this record: pin the device's
certificate and present the host's. -/
def tlsConfig (r : PairRecord) (handshakeTimeoutMs : UInt32) : Culvert.ClientConfig where
  server := .pinned r.deviceCertificate
  credential := some { certificate := r.hostCertificate, privateKey := r.hostPrivateKey }
  handshakeTimeoutMs := handshakeTimeoutMs

/-- Read a pair record from its plist bytes, binary or XML. -/
def ofBytes (bytes : ByteArray) : Except Error PairRecord := do
  let p ← Wire.ofBytes bytes
  return { hostId := ← field p "HostID", systemBUID := ← field p "SystemBUID",
           hostCertificate := ← field p "HostCertificate",
           hostPrivateKey := ← field p "HostPrivateKey",
           deviceCertificate := ← field p "DeviceCertificate" }

/-- The directory where usbmuxd keeps pair records on this platform. -/
def defaultDirectory : System.FilePath :=
  if System.Platform.isOSX then "/var/db/lockdown" else "/var/lib/lockdown"

end PairRecord

/-- Where to find a device's pair record. -/
inductive PairRecordSource where
  /-- Ask usbmuxd, which needs no special permissions. -/
  | usbmuxd
  /-- Read `<UDID>.plist` from a directory, by default where usbmuxd keeps them. Reading
  usbmuxd's own directory usually needs root. -/
  | directory (path : System.FilePath := PairRecord.defaultDirectory)
  /-- Read one file. -/
  | file (path : System.FilePath)
  deriving Inhabited

/-- Read a pair record file; a missing file means the device is not paired. -/
private def readRecordFile (udid : UDID) (path : System.FilePath) : LevitateM ByteArray :=
  tryCatchThe IO.Error (liftM (IO.FS.readBinFile path)) fun
    | .noFileOrDirectory .. => throw (.notPaired udid)
    | e => throw (.transport e)

/-- Whether a UDID can name a file in a directory: nonempty, not `.` or `..`, and free of path
separators and NUL. -/
def UDID.isFileName (udid : UDID) : Bool :=
  !udid.value.isEmpty && udid.value != "." && udid.value != ".." &&
    udid.value.all fun c => c != '/' && c != '\\' && c != '\x00'

/-- Load the pair record for a device, asking usbmuxd through `usbmux` if the source is
usbmuxd. -/
def PairRecordSource.load (source : PairRecordSource) (udid : UDID)
    (usbmux : Usbmux.Config := {}) : LevitateM PairRecord := do
  let bytes ← match source with
    | .usbmuxd => Usbmux.readPairRecord udid usbmux
    | .directory dir =>
      unless udid.isFileName do
        throw (.invalidArgument s!"UDID {repr udid.value} cannot name a pair record file")
      readRecordFile udid (dir / s!"{udid.value}.plist")
    | .file path => readRecordFile udid path
  liftExcept (PairRecord.ofBytes bytes)

end Levitate
