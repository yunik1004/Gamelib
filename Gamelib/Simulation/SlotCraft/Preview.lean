import Gamelib.Simulation.SlotCraft.Restricted

/-! Explain crafting failures while preserving the exact selected layout. -/

namespace Gamelib.SlotBag
variable {S K : Type} [DecidableEq S] [DecidableEq K] (bag : SlotBag S K)

inductive CraftFault (S K : Type) where
  | invalidLocked (slot : S)
  | missing (units : List (K × Nat))
  | noLayout
  deriving Repr, DecidableEq

/-- First invalid occupied slot in declaration order. -/
def invalidSlot? (s : State S K) := bag.slots.find? fun i => !bag.accepts i (s i)

omit [DecidableEq S] [DecidableEq K] in
theorem invalidSlot_none (s : State S K) : bag.invalidSlot? s = none ↔ bag.valid s := by
  simp [invalidSlot?,valid,List.find?_eq_none,List.all_eq_true]

/-- Return the exact result of crafting, or explain the failure without
running the layout search a second time. -/
def preview (allow : S → Bool) (s : State S K) (e : Exchange K) :
    Except (CraftFault S K) (State S K) :=
  match bag.craftWithin allow s e with
  | some t => .ok t
  | none =>
    match (bag.restrict fun i => !allow i).invalidSlot? s with
    | some i => .error (.invalidLocked i)
    | none =>
      let missing := e.shortfalls (Exchange.amount ((bag.restrict allow).items s))
      if missing.isEmpty then .error .noLayout else .error (.missing missing)

theorem preview_eq (allow : S → Bool) (s : State S K) (e : Exchange K) :
    (bag.preview allow s e).toOption = bag.craftWithin allow s e := by
  unfold preview
  cases bag.craftWithin allow s e with
  | some _ => rfl
  | none =>
    cases (bag.restrict fun i => !allow i).invalidSlot? s with
    | some _ => rfl
    | none => dsimp only; split <;> rfl

theorem preview_locked_iff (allow : S → Bool) (s : State S K) (e : Exchange K) (i : S) :
    bag.preview allow s e = .error (.invalidLocked i) ↔
      (bag.restrict fun j => !allow j).invalidSlot? s = some i := by
  let frozen := bag.restrict fun j => !allow j
  by_cases ok : frozen.valid s
  · have clear := (frozen.invalidSlot_none s).mpr ok
    unfold preview
    rw [clear]
    split <;> simp <;> split <;> simp
  · have fail : bag.craftWithin allow s e = none := by
      unfold frozen at ok
      simp [craftWithin,ok]
    unfold preview
    rw [fail]
    cases h : frozen.invalidSlot? s with
    | none => exact False.elim (ok ((frozen.invalidSlot_none s).mp h))
    | some j => simp

theorem preview_missing_iff (allow : S → Bool) (s : State S K) (e : Exchange K)
    (xs : List (K × Nat)) :
    bag.preview allow s e = .error (.missing xs) ↔
      (bag.restrict fun i => !allow i).valid s ∧
      e.shortfalls (Exchange.amount ((bag.restrict allow).items s)) = xs ∧ xs ≠ [] := by
  rw [← invalidSlot_none]
  unfold preview
  cases h : bag.craftWithin allow s e with
  | some t =>
    have paid := (bag.craftWithin_sound h).2.2
    have zero := (e.shortfalls_nil_iff _).mpr ⟨_,paid⟩
    simp [zero]
  | none =>
    cases bad : (bag.restrict fun i => !allow i).invalidSlot? s with
    | some i => simp
    | none =>
      cases e.shortfalls (Exchange.amount ((bag.restrict allow).items s)) <;> simp <;> grind

theorem preview_noLayout_iff (allow : S → Bool) (s : State S K) (e : Exchange K) :
    bag.preview allow s e = .error .noLayout ↔
      (bag.restrict fun i => !allow i).valid s ∧
      (∃ out, e.settle (Exchange.amount ((bag.restrict allow).items s)) = some out) ∧
      ¬∃ t, bag.Permitted allow s e t := by
  rw [← invalidSlot_none,← e.shortfalls_nil_iff,← bag.craftWithin_iff]
  unfold preview
  cases bag.craftWithin allow s e with
  | some t => simp
  | none =>
    cases (bag.restrict fun i => !allow i).invalidSlot? s with
    | some i => simp
    | none =>
      cases e.shortfalls (Exchange.amount ((bag.restrict allow).items s)) <;> simp

end Gamelib.SlotBag
