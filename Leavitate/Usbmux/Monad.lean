module

public import Std.Async.Select
public import Std.Async.Timer
public import Leavitate.Wire

/-!
# The leavitate monad

Operations that talk to usbmuxd or a device run in `LeavitateM`: asynchronous, failing with a
typed `Leavitate.Error`. Socket and TLS failures, which `Std.Async` reports as `IO.Error`, become
`Error.transport`.
-/

public section

namespace Leavitate

open Std.Async

/-- Asynchronous operations that fail with a `Leavitate.Error`. -/
abbrev LeavitateM := ExceptT Error Async

/-- Run a socket or TLS operation, reporting its failure as a transport error. -/
def transport (x : Async α) : LeavitateM α :=
  tryCatchThe IO.Error (liftM x) fun e => throw (.transport e)

/-- Run `x`, failing with `Error.timeout operation` if it takes longer than `ms` milliseconds.
On timeout `abort` runs, and must make `x` finish, for example by closing its socket. -/
def withDeadline (ms : UInt32) (operation : String) (abort : IO Unit) (x : LeavitateM α) :
    LeavitateM α := do
  let reply : IO.Promise (Except Error α) ← @IO.Promise.new _ ⟨.error (.timeout operation)⟩
  transport <| background (t := AsyncTask) do
    let result ← try x.run catch e => pure (.error (.transport e))
    reply.resolve result
  let completion : Selector (Except Error α) := {
    tryFn := do
      if ← reply.isResolved then await reply.result? else pure none
    registerFn := fun waiter => BaseIO.chainTask reply.result? fun
      | none => pure ()
      | some result => waiter.race (pure ()) fun promise => promise.resolve (.ok result)
    unregisterFn := pure ()
  }
  let timer ← transport (Sleep.mk (Int.ofNat ms.toNat |> Std.Time.Millisecond.Offset.ofInt))
  let result ← transport do
    try
      Selectable.one #[⟨completion, pure⟩, ⟨timer.selector, fun _ => pure (.error (.timeout operation))⟩]
    finally
      timer.stop
  if let .error (.timeout _) := result then
    if !(← reply.isResolved) then
      abort
  liftExcept result

end Leavitate
