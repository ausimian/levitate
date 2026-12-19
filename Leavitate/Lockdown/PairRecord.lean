module

public import Leavitate.Usbmux

/-!
# Pair records

The credentials that let a host start a session with a device. usbmuxd stores them and hands them
out by UDID; they can also be read from the files usbmuxd keeps them in.
-/

public section

namespace Leavitate

open Plister Leavitate.Wire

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
  | usbmuxd (config : Usbmux.Config := {})
  /-- Read `<UDID>.plist` from a directory, by default where usbmuxd keeps them. Reading
  usbmuxd's own directory usually needs root. -/
  | directory (path : System.FilePath := PairRecord.defaultDirectory)
  /-- Read one file. -/
  | file (path : System.FilePath)
  deriving Inhabited

/-- Load the pair record for a device. -/
def PairRecordSource.load (source : PairRecordSource) (udid : UDID) : LeavitateM PairRecord := do
  let bytes ← match source with
    | .usbmuxd config => Usbmux.readPairRecord udid config
    | .directory dir => transport (liftM (IO.FS.readBinFile (dir / s!"{udid.value}.plist")))
    | .file path => transport (liftM (IO.FS.readBinFile path))
  liftExcept (PairRecord.ofBytes bytes)

end Leavitate
