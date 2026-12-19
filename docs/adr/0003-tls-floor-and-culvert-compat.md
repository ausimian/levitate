# TLS 1.2 minimum; device compatibility fixes belong in culvert

leavitate uses culvert unmodified for lockdown TLS, which means TLS 1.2 or
later and no OpenSSL security-level override. Devices whose lockdown only
negotiates older TLS are unsupported. If a supported device needs looser
settings (for example legacy signature algorithms in pair record
certificates), the fix is an explicit option added to culvert, not a
workaround in leavitate (such as a second TLS stack or a raw OpenSSL
binding), so that one library owns TLS policy.
