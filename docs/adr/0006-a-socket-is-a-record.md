# A socket is a record of operations, not a type class

A `Socket` is a structure holding a transport's operations as fields:
`recv?`, `recvSelector`, `sendAll`, `shutdown` and `close`. Streams,
usbmux connections and lockdown clients hold a `Socket` and do not name
what carries it.

A type class would put the carrier in the type of everything built on
it: `Stream α`, `Connection α`, `Lockdown.Client α s`. A lockdown
connection changes its carrier while it is in use, since `startSession`
switches it to TLS, so the client's type would change from
`Client Domino.Socket.Client` to
`Client (Culvert.Stream Domino.Socket.Client)`. Each further layer nests
again: a service reached through a tunnel is TLS over a TCP connection
from a user-mode stack, over a tunnel that is itself TLS over a usbmuxd
connection. Code that handles "a lockdown client" or "a service
connection" would have to be generic over all of these, or hide the
parameter behind an existential, which is a record of operations by
another name.

With a record the carrier is erased where the socket is made. Switching
to TLS replaces one `Socket` with another of the same type, and a test
can write a socket inline, as the conformance tests do to wrap one.

The cost is an indirect call for each operation, which is small beside
the system call or TLS record behind it, and that a socket cannot be
turned back into what it was made from. Code that needs the carrier,
such as the usbmuxd client closing its own domino socket, keeps it
beside the socket.

## Where the selector comes from

`Socket.of` builds a socket from any `Culvert.Transport`, but that class
has no selector, so `of` takes the transport's own `recvSelector` as an
argument. `ofDomino`, `ofTcp` and `ofTls` supply it for the carriers
levitate knows. A carrier with no selector of its own cannot be made a
socket by running `recv?` in a task instead: a selection that lost would
have consumed bytes, and `recvSelector` promises it does not.

A `Socket` is a `Culvert.Transport`, so TLS runs over any socket. It has
the operations of `Std.Http.Transport` as well, selector included, but
is not an instance of it. That class's `shutdown` must end the write
side at once so that the server can drain what the peer still sends,
and a TLS socket's `shutdown` waits for the peer's close_notify. A
record cannot say which kind it is, so an instance would have to either
stall HTTP teardown over TLS or give up half-close over TCP. Whoever
first serves HTTP over a socket decides that where the carrier is known.

## Considered options

- A type class with the carrier as a parameter of every client: rejected
  for the reasons above.
- An existential `⟨α, Culvert.Transport α, α⟩`: the same erasure, but it
  cannot carry a selector without changing culvert's class, and a fake
  needs a type and an instance where a record needs only a value.
- Adding `recvSelector` to `Culvert.Transport`: it would let `of` take
  one argument, but it breaks every implementer of the class for the
  sake of a caller that can pass the selector itself.
