# Levitate

Talking to iOS devices from a host computer through usbmuxd and lockdown:
finding attached devices, authenticating with a pair record, and reading
device properties.

## Parties

**Host**:
The computer levitate runs on, identified to a device by its Host ID.
_Avoid_: client, computer, Mac

**Device**:
An iOS device, identified by its UDID.
_Avoid_: phone, iPhone, target

**UDID**:
The stable, globally unique identifier of a device.
_Avoid_: serial, device ID

**Attachment ID**:
The numeric handle usbmuxd assigns to a device while it is attached; it is
not a device's identity and changes on every re-attach.
_Avoid_: device ID, DeviceID, handle

**Connection Type**:
How a device is attached to the host: by cable (USB) or over the network. One host can see
several devices, each with its own connection type.
_Avoid_: transport, link

## Trust

**Pair Record**:
The credentials that establish trust between a host and a device: host and
device certificates, host private key, Host ID and System BUID.
_Avoid_: pairing record, pairing file, lockdown record

**Host ID**:
The identifier of a host within one pair record.
_Avoid_: host UUID

**System BUID**:
The identifier of the host's usbmuxd installation, presented alongside the
Host ID when starting a session.
_Avoid_: BUID, system ID

## Communication

**usbmuxd**:
The host daemon that multiplexes byte streams to attached devices and
stores pair records.
_Avoid_: muxer, mux

**Socket**:
A reliable, ordered byte stream that levitate reads and writes without
knowing what carries it: a connection, a TLS session over another socket,
or a TCP connection. Services are written over sockets.
_Avoid_: transport, channel

**Connection**:
A socket from the host to one port on a device, tunnelled through
usbmuxd.
_Avoid_: channel, tunnel

**Lockdown**:
The device-side service on port 62078 that answers property queries,
starts sessions and starts services.
_Avoid_: lockdownd (except when naming the process)

**Session**:
The authenticated, encrypted state of a lockdown connection after a
successful StartSession; it ends only when the connection closes.
_Avoid_: TLS connection, secure channel

**Property**:
A value read from lockdown, addressed by an optional domain and an
optional key.
_Avoid_: value, attribute, info

**Domain**:
A named group of properties within lockdown, such as
`com.apple.disk_usage`; the absence of a domain means the global domain.
_Avoid_: namespace, category

**Service**:
A device-side endpoint started via lockdown and reached on its own port.
_Avoid_: daemon, endpoint

## Device events

**Device Event**:
A device being attached to or detached from the host, named by its UDID
and attachment ID.
_Avoid_: notification, attach message

**Listener**:
A usbmuxd connection that `Listen` has turned into a stream of device
events.
_Avoid_: watcher, monitor

**Subscription**:
One consumer's stream of device events from a listener. It starts with
an attach event for each device attached when it subscribed.
_Avoid_: observer, callback, handler

## Serving HTTP and WebSocket

**Upgraded Stream**:
An HTTP connection handed over after a `101 Switching Protocols`
response, to speak another protocol such as WebSocket.
_Avoid_: raw socket, hijacked connection

**WebSocket Session**:
The exchange of WebSocket messages over one upgraded stream, from the
`101` response to the closing handshake. Not a lockdown session: say
"WebSocket session" wherever the two could be confused.
_Avoid_: socket, channel
