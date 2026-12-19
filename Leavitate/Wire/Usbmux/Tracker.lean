module

public import Leavitate.Wire.Usbmux.Message

/-!
# Tracking attached devices

usbmuxd names a detached device only by its attachment ID, which is not an identity. A `Tracker`
remembers the entry each attach carried, so every device event names the device in full, and
lists the devices attached now for a subscriber that starts late.
-/

public section

namespace Leavitate.Wire.Usbmux

/-- A device attached or detached, with everything usbmuxd said about it when it attached. -/
inductive DeviceEvent where
  /-- The device was attached, or was already attached. -/
  | attached (entry : DeviceEntry)
  /-- The device was detached. -/
  | detached (entry : DeviceEntry)
  deriving DecidableEq, Repr, Inhabited

/-- The entry the event is about. -/
def DeviceEvent.entry : DeviceEvent → DeviceEntry
  | .attached e | .detached e => e

/-- The devices attached now, in the order they attached. -/
structure Tracker where
  /-- The entries, at most one for each attachment ID. -/
  entries : Array DeviceEntry := #[]
  deriving Repr, Inhabited

namespace Tracker

/-- The entries other than the one with attachment ID `id`. -/
def without (t : Tracker) (id : AttachmentId) : Array DeviceEntry :=
  t.entries.filter (·.attachmentId != id)

/-- Apply a usbmuxd message: the tracker afterwards, and the event to pass on. An attach
replaces any entry with the same attachment ID. A detach is filled in from the entry it removes,
and one for an attachment ID never seen gives no event. -/
def apply (t : Tracker) : RawEvent → Tracker × Option DeviceEvent
  | .attached e => (⟨(t.without e.attachmentId).push e⟩, some (.attached e))
  | .detached id =>
    match t.entries.find? (·.attachmentId == id) with
    | some e => (⟨t.without id⟩, some (.detached e))
    | none => (t, none)

/-- An attach event for each device attached now, in the order they attached. -/
def snapshot (t : Tracker) : Array DeviceEvent :=
  t.entries.map .attached

/-- An attach is passed on as it is, and its entry is tracked afterwards. -/
theorem apply_attached (t : Tracker) (e : DeviceEntry) :
    (t.apply (.attached e)).2 = some (.attached e) ∧ e ∈ (t.apply (.attached e)).1.entries := by
  simp [apply]

/-- A detach is passed on only for a tracked entry with that attachment ID, and the entry is not
tracked afterwards. -/
theorem apply_detached {t : Tracker} {id : AttachmentId} {e : DeviceEntry}
    (h : (t.apply (.detached id)).2 = some (.detached e)) :
    e ∈ t.entries ∧ e.attachmentId = id ∧ e ∉ (t.apply (.detached id)).1.entries := by
  simp only [apply] at h ⊢
  cases hf : t.entries.find? (·.attachmentId == id) with
  | none => simp [hf] at h
  | some x =>
    simp only [hf, Option.some.injEq, DeviceEvent.detached.injEq] at h
    subst h
    have hmem := Array.mem_of_find?_eq_some hf
    have hid : x.attachmentId = id := by simpa using Array.find?_some hf
    refine ⟨hmem, hid, ?_⟩
    simp [without, hid]

/-- The snapshot is exactly an attach event for each tracked entry. -/
theorem mem_snapshot (t : Tracker) (ev : DeviceEvent) :
    ev ∈ t.snapshot ↔ ∃ e ∈ t.entries, ev = .attached e := by
  simp [snapshot, eq_comm]

end Tracker

end Leavitate.Wire.Usbmux
