/-! Model the data visible during a session and the data that survives a restart. -/

namespace Gamelib

/-- One save location. Temporary data takes precedence until a durable write or restart. -/
structure SaveSlot (D : Type) where
  durable : Option D := none
  temporary : Option D := none
  deriving Repr, DecidableEq

namespace SaveSlot

/-- The caller supplies the storage result for each attempted write. -/
inductive Outcome where
  | persisted
  | sessionOnly
  | failed
  deriving Repr, DecidableEq

variable {D : Type} (slot : SaveSlot D)

/-- A durable write replaces both previous views. A failed write changes neither. -/
def write (data : D) (result : Outcome) : SaveSlot D :=
  match result with
  | .persisted => {durable := some data}
  | .sessionOnly => {slot with temporary := some data}
  | .failed => slot

def read := slot.temporary.or slot.durable

def restart : SaveSlot D := {slot with temporary := none}

@[simp] theorem read_restart : slot.restart.read = slot.durable := rfl

@[simp] theorem restart_restart : slot.restart.restart = slot.restart := rfl

theorem read_write (data : D) (result : Outcome) :
    (slot.write data result).read = if result = .failed then slot.read else some data := by
  cases result <;> rfl

theorem restart_write (data : D) (result : Outcome) :
    (slot.write data result).restart =
      if result = .persisted then {durable := some data} else slot.restart := by
  cases result <;> rfl

/-- Apply writes in chronological order, starting from the supplied slot. -/
def writes (history : List (D × Outcome)) :=
  history.foldl (fun state entry => state.write entry.1 entry.2) slot

theorem writes_append (xs ys : List (D × Outcome)) :
    slot.writes (xs ++ ys) = (slot.writes xs).writes ys :=
  List.foldl_append

/-- Read the most recent successful write of either kind, or the initial value. -/
theorem read_writes (history : List (D × Outcome)) :
    (slot.writes history).read =
      ((history.reverse.find? (fun entry => entry.2 != .failed)).map Prod.fst).or slot.read := by
  induction history generalizing slot with
  | nil => rfl
  | cons entry xs ih =>
    obtain ⟨data,result⟩ := entry
    rw [show slot.writes ((data,result) :: xs) = (slot.write data result).writes xs from rfl,ih]
    cases h : xs.reverse.find? (fun entry => entry.2 != .failed) <;>
      cases result <;> simp [List.find?_append,h,write,read,Option.or]

/-- Restart with the most recent durable write, ignoring failures and temporary saves. -/
theorem restart_writes (history : List (D × Outcome)) :
    (slot.writes history).restart =
      {durable := ((history.reverse.find? (fun entry => entry.2 == .persisted)).map Prod.fst).or
        slot.durable} := by
  induction history generalizing slot with
  | nil => rfl
  | cons entry xs ih =>
    obtain ⟨data,result⟩ := entry
    rw [show slot.writes ((data,result) :: xs) = (slot.write data result).writes xs from rfl,ih]
    cases h : xs.reverse.find? (fun entry => entry.2 == .persisted) <;>
      cases result <;> simp [List.find?_append,h,write,Option.or]

theorem read_restart_writes (history : List (D × Outcome)) :
    (slot.writes history).restart.read =
      ((history.reverse.find? (fun entry => entry.2 == .persisted)).map Prod.fst).or slot.durable := by
  rw [restart_writes]
  rfl

end SaveSlot
end Gamelib
