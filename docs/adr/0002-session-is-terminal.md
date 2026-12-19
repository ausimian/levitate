# A lockdown session is terminal

Once StartSession has upgraded a lockdown connection to TLS, the connection
stays encrypted until it closes: `stopSession` sends StopSession and then
closes the connection, instead of returning to plaintext as pymobiledevice3
and libimobiledevice do. culvert deliberately has no way back from TLS to
plaintext, and a new lockdown connection over usbmux is cheap, so the
typestate never goes from `session` back to `plain`. Do not "fix" this by
adding a TLS downgrade to culvert.
