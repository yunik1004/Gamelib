import Gamelib.Verification.Save.Slots
import Std.Data.HashMap.Lemmas

/-! Index save locations for interleaved writes and lookups. -/

namespace Gamelib.SaveSlots

variable {K D : Type} [DecidableEq K] [Hashable K]

/-- Keep one override per successfully written key. The base supplies untouched
locations. A restart flag clears their temporary data without enumerating keys. -/
structure Index (K D : Type) [DecidableEq K] [Hashable K] where
  private base : SaveSlots K D
  private overrides : Std.HashMap K (SaveSlot D)
  private restarted : Bool

/-- Start indexing before processing a stream of writes. No keys are read here. -/
def index (slots : SaveSlots K D) : Index K D := ⟨slots, ∅, false⟩

namespace Index
variable (idx : Index K D)

/-- Look up the latest record. Consult the base only for an untouched key. -/
def get (key : K) : SaveSlot D :=
  match idx.overrides[key]? with
  | some slot => slot
  | none => if idx.restarted then (idx.base.get key).restart else idx.base.get key

/-- Expose the current snapshot to operations that expect ordinary save slots. -/
def toSlots : SaveSlots K D := ⟨idx.get⟩

/-- A failed write leaves the index unchanged. Only a session write needs the
previous durable record. -/
def write (key : K) (data : D) (result : SaveSlot.Outcome) : Index K D :=
  match result with
  | .failed => idx
  | .persisted => {idx with overrides := idx.overrides.insert key {durable := some data}}
  | .sessionOnly =>
    {idx with overrides := idx.overrides.insert key ((idx.get key).write data .sessionOnly)}

/-- Apply a batch in input order without retaining the batch as a lookup log. -/
def writes (history : List (K × D × SaveSlot.Outcome)) : Index K D :=
  history.foldl (fun acc entry => acc.write entry.1 entry.2.1 entry.2.2) idx

/-- Clear temporary copies in the override table and mask those in the base. -/
def restart : Index K D :=
  {idx with restarted := true, overrides := idx.overrides.map fun _ slot => slot.restart}

@[simp] theorem toSlots_index (slots : SaveSlots K D) : slots.index.toSlots = slots := by
  unfold toSlots
  congr 1
  funext k
  simp [index, get]

@[simp] theorem get_index (slots : SaveSlots K D) (key : K) :
    slots.index.get key = slots.get key := by simp [index,get]

@[simp] theorem toSlots_write (key : K) (data : D) (result : SaveSlot.Outcome) :
    (idx.write key data result).toSlots = idx.toSlots.write key data result := by
  unfold toSlots SaveSlots.write
  congr 1
  funext k
  by_cases h : key = k
  · subst k
    cases result <;> simp [write,get,SaveSlot.write] <;> rfl
  · cases result <;> simp [write,get,Std.HashMap.getElem?_insert,h,Ne.symm h] <;> rfl

@[simp] theorem toSlots_writes (history : List (K × D × SaveSlot.Outcome)) :
    (idx.writes history).toSlots = idx.toSlots.writes history := by
  induction history generalizing idx with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨k,d,o⟩ := entry
    rw [SaveSlots.writes_cons, ← toSlots_write, ← ih]
    rfl

@[simp] theorem toSlots_restart : idx.restart.toSlots = idx.toSlots.restart := by
  unfold toSlots SaveSlots.restart
  congr 1
  funext k
  simp only [restart,get,Std.HashMap.getElem?_map]
  cases idx.overrides[k]? <;> cases idx.restarted <;> simp

end Index
end Gamelib.SaveSlots
