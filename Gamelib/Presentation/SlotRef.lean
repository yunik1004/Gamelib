import Gamelib.Presentation.Feedback.Catalog

/-! Turn a runtime asset ID into a reference for one catalog and channel. -/

namespace Gamelib

/-- The channel and catalog are part of the type accepted by a slot. -/
structure SlotRef {I C : Type} [DecidableEq I] [DecidableEq C]
    (catalog : Catalog I C) (channel : C) where
  id : I
  valid : catalog.issue id channel = none := by decide

namespace Catalog

variable {I C : Type} [DecidableEq I] [DecidableEq C] (catalog : Catalog I C)

/-- Check the ID before constructing a channel-specific reference.
Multiple rows for the same ID are ambiguous even if only one supports the channel. -/
def bindSlot (key : I) (channel : C) : Except BindingIssue (SlotRef catalog channel) :=
  match h : catalog.issue key channel with
  | none => .ok ⟨key,h⟩
  | some why => .error why

theorem bindSlot_ok_iff (key : I) (channel : C) (ref : SlotRef catalog channel) :
    catalog.bindSlot key channel = .ok ref ↔ ref.id = key := by
  obtain ⟨id,valid⟩ := ref
  unfold bindSlot
  split
  · simp [eq_comm]
  · rename_i h
    have ne : id ≠ key := by rintro rfl; simp [valid] at h
    simp [ne]

theorem bindSlot_error_iff (key : I) (channel : C) (why : BindingIssue) :
    catalog.bindSlot key channel = .error why ↔ catalog.issue key channel = some why := by
  unfold bindSlot
  split <;> rename_i h <;> simp [h]

end Catalog
end Gamelib
