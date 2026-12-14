import Gamelib.Verification.Search
import Gamelib.Core.Scale
import Gamelib.Core.Resources

namespace Gamelib

/-- Each entry compares the same two strategies under one opposing choice. -/
def dominates {A B : Type} (score : A → B → Int) (alternatives : List B) (a b : A) :=
  alternatives.all (fun x => score b x ≤ score a x) &&
  alternatives.any (fun x => score b x < score a x)

theorem dominates_iff {A B : Type} (score : A → B → Int) (xs : List B) (a b : A) :
    dominates score xs a b = true ↔
    (∀ x ∈ xs, score b x ≤ score a x) ∧ ∃ x ∈ xs, score b x < score a x := by
  simp [dominates,List.any_eq_true]

namespace System
variable {S A : Type} (m : System S A Int)

/-- Signals are signed cash flows. The system state must include all noncash constraints. -/
def profitable [DecidableEq S] (choices : List A) (limit : Nat) (capital : Int) :=
  m.counterexample choices limit fun t =>
    !(t.outcome.state == m.initial && t.outcome.signals.sum > 0 &&
      Budget.required t.outcome.signals ≤ capital)

def repeatInputs (xs : List A) : Nat → List A
  | 0 => []
  | n+1 => xs ++ repeatInputs xs n

theorem repeat_exact {s : S} {cycle : List A} {deltas : List Int}
    (loop : m.runFrom s cycle = some ⟨s,deltas⟩) (n : Nat) :
    m.runFrom s (repeatInputs cycle n) = some ⟨s,repeatInputs deltas n⟩ ∧
      (repeatInputs deltas n).sum = (n : Int) * deltas.sum := by
  induction n with
  | zero => exact ⟨rfl,by simp [repeatInputs]⟩
  | succ n ih =>
    simp [repeatInputs,run_append,loop,ih.1,ih.2,Int.add_mul,Int.add_comm]

theorem repeat_gain (xs : List A) (deltas : List Int)
    (loop : m.replay xs = some ⟨m.initial,deltas⟩) (n : Nat) :
    ∃ ds, m.replay (repeatInputs xs n) = some ⟨m.initial,ds⟩ ∧
      ds.sum = (n : Int) * deltas.sum := by
  exact ⟨repeatInputs deltas n,m.repeat_exact loop n⟩

theorem profitable_sound [DecidableEq S] {choices : List A} {limit : Nat} {capital : Int}
    {t : Trace S A Int} (h : m.profitable choices limit capital = some t) :
    Budget.solvent capital t.outcome.signals ∧ 0 < t.outcome.signals.sum ∧
    ∀ n, ∃ ds, m.replay (repeatInputs t.actions n) = some ⟨m.initial,ds⟩ ∧
      ds.sum = (n : Int) * t.outcome.signals.sum := by
  obtain ⟨run,fail⟩ := m.counterexample_sound h
  simp at fail
  obtain ⟨⟨eq,gain⟩,cost⟩ := fail
  refine ⟨(Budget.solvent_iff ..).mpr cost,gain,m.repeat_gain _ _ ?_⟩
  rw [run, ← eq]

end System
end Gamelib

namespace Gamelib

/-- Return the first level that decreasing rewards or an excessive jump would break. -/
def Growth.firstJump (g : Growth Nat) (maxIncrease lastLevel : Nat) : Option Nat :=
  ((List.range lastLevel).find? fun n =>
    g.value (n+1) < g.value n || g.value n + maxIncrease < g.value (n+1)).map (· + 1)

theorem Growth.firstJump_iff (g : Growth Nat) (cap last : Nat) :
    g.firstJump cap last = none ↔
    ∀ n < last, g.value n ≤ g.value (n+1) ∧ g.value (n+1) ≤ g.value n + cap := by
  simp [firstJump,List.find?_eq_none]

theorem Budget.solvent_append (cash : Int) (xs ys : List Int) :
    solvent cash (xs ++ ys) ↔ solvent cash xs ∧ solvent (cash + xs.sum) ys := by
  induction xs generalizing cash with
  | nil =>
    have h : solvent cash ys → 0 ≤ cash := by
      cases ys <;> simp [solvent] <;> grind
    simpa [solvent] using h
  | cons d ds ih =>
    simp [solvent,ih,Int.add_assoc,and_assoc]

theorem Budget.solvent_repeat (cash : Int) (xs : List Int)
    (funded : solvent cash xs) (gain : 0 ≤ xs.sum) (n : Nat) :
    solvent cash (System.repeatInputs xs n) := by
  induction n generalizing cash with
  | zero =>
    change 0 ≤ cash
    cases xs <;> simp [solvent] at funded <;> omega
  | succ n ih =>
    rw [System.repeatInputs,solvent_append]
    refine ⟨funded,ih _ ?_⟩
    rw [solvent_iff] at *
    omega

end Gamelib

namespace Gamelib.System
variable {S A : Type} [DecidableEq S] (m : System S A Int)

/-- A one-time setup may unlock a repeatable opportunity. Budget both phases in order. -/
def opportunity (choices : List A) (setupLimit cycleLimit : Nat) (cash : Int) :=
  let cycleAt := fun (t : Trace S A Int) =>
    if Budget.required t.outcome.signals ≤ cash then
      ({ m with initial := t.outcome.state }).profitable choices cycleLimit
        (cash + t.outcome.signals.sum)
    else none
  (m.counterexample choices setupLimit (fun t => (cycleAt t).isNone)).bind fun t =>
    (cycleAt t).map fun loop => (t,loop)

end Gamelib.System
