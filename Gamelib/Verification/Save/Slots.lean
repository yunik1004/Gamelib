import Gamelib.Verification.Save.Storage

/-! Keep independent save records for caller-defined slot keys. -/

namespace Gamelib

/-- Each key identifies a save location with its own durable and temporary data. -/
structure SaveSlots (K D : Type) where
  get : K → SaveSlot D := fun _ => {}

namespace SaveSlots

variable {K D : Type} (slots : SaveSlots K D)

/-- Clear temporary data at every key. -/
def restart : SaveSlots K D := ⟨fun key => (slots.get key).restart⟩

@[simp] theorem get_restart (key : K) :
    slots.restart.get key = (slots.get key).restart := rfl

variable [DecidableEq K]

/-- Update one location. Other keys retain both records. -/
def write (key : K) (data : D) (result : SaveSlot.Outcome) : SaveSlots K D :=
  ⟨fun k => if k = key then (slots.get k).write data result else slots.get k⟩

@[simp] theorem get_write (key : K) (data : D) (result : SaveSlot.Outcome) :
    (slots.write key data result).get key = (slots.get key).write data result := by
  simp [write]

@[simp] theorem get_write_ne {key other : K} (data : D) (result : SaveSlot.Outcome)
    (ne : other ≠ key) :
    (slots.write key data result).get other = slots.get other := by
  simp [write,ne]

/-- Keep only this key's writes, in the original order. -/
def forKey (key : K) (history : List (K × D × SaveSlot.Outcome)) :=
  history.filterMap fun entry => if key = entry.1 then some entry.2 else none

/-- Apply a batch lazily. Each lookup scans the batch once with a single slot
as the accumulator. The batch retains the history and creates no per-write
lookup functions. -/
def writes (history : List (K × D × SaveSlot.Outcome)) : SaveSlots K D :=
  ⟨fun key => history.foldl (fun slot entry =>
    if key = entry.1 then slot.write entry.2.1 entry.2.2 else slot) (slots.get key)⟩

@[simp] theorem writes_nil : slots.writes [] = slots := rfl

theorem writes_cons (key : K) (data : D) (result : SaveSlot.Outcome)
    (history : List (K × D × SaveSlot.Outcome)) :
    slots.writes ((key,data,result) :: history) = (slots.write key data result).writes history := rfl

theorem writes_append (xs ys : List (K × D × SaveSlot.Outcome)) :
    slots.writes (xs ++ ys) = (slots.writes xs).writes ys := by
  simp [writes,List.foldl_append]

/-- Writes to other locations cannot affect the requested slot. -/
theorem get_writes (history : List (K × D × SaveSlot.Outcome)) (key : K) :
    (slots.writes history).get key = (slots.get key).writes (forKey key history) := by
  induction history generalizing slots with
  | nil => rfl
  | cons entry xs ih =>
    obtain ⟨k,d,o⟩ := entry
    rw [writes_cons,ih]
    by_cases same : key = k <;> simp [forKey,same,SaveSlot.writes]

theorem get_restart_writes (history : List (K × D × SaveSlot.Outcome)) (key : K) :
    (slots.writes history).restart.get key =
      ((slots.get key).writes (forKey key history)).restart := by
  rw [get_restart,get_writes]

end SaveSlots
end Gamelib
