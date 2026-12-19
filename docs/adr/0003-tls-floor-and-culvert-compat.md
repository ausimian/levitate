# TLS 1.2 minimum; device compatibility fixes belong in culvert

leavitate uses culvert unmodified for lockdown TLS, which means TLS 1.2 or
later and no OpenSSL security-level override. Devices whose lockdown only
negotiates older TLS are unsupported. If a supported device needs looser
settings (for example legacy signature algorithms in pair record
certificates), the fix is an explicit option added to culvert, not a
workaround in leavitate (such as a second TLS stack or a raw OpenSSL
binding), so that one library owns TLS policy.

## Evidence

The 2026-12-19 spike tested one iPhone (iPhone13,1, iOS 27.2) with its pair record from usbmuxd,
using culvert against OpenSSL 4.1.0. The lockdown session's TLS handshake succeeded with culvert
unmodified: `.pinned` on the pair record's device certificate plus the host certificate and key
as the client credential. The device requests a client certificate: without the credential it
closes the handshake. The session changes what can be read: a `com.apple.disk_usage` GetValue
fails with `GetProhibited` before StartSession and succeeds within the session. This says
nothing yet about older devices or pair records.
