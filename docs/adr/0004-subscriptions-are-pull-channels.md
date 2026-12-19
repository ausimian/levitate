# Subscriptions are pull channels, so the registry holds no closures

A listener passes device events to its subscribers through a channel per
subscription, which the subscriber reads from. It does not call
callbacks. Lean frees memory by reference counting and cannot reclaim a
cycle. A registry of callbacks would hold closures, and a closure that
captures its listener (for example, to unsubscribe after the first
detach) makes a cycle. That cycle keeps the listener, its reader task
and its socket alive forever. The listener's shared registry therefore
holds only the tracker, the channels and counters, never a closure, a
subscription or the listener. A subscription refers to the registry to
remove itself, and nothing refers back.

A subscriber that wants callbacks can loop over `recv` itself: the loop
then owns its own references, and they end with it.

Two other consequences of reference counting follow. Dropping a
subscription or listener does nothing, so `unsubscribe` and `close` are
explicit, with `withSubscription` and `withListener` as brackets. The
reader task's handle is kept nowhere: it ends when the socket closes
and reports how through a promise that `wait` reads.

## Considered options

- Callbacks with a documented rule not to capture the listener: one
  mistake leaks silently, and nothing checks the rule.
- `Std.Broadcast`: one shared buffer for all subscribers, but it cannot
  give a new subscriber the devices already attached before the live
  events, atomically.
