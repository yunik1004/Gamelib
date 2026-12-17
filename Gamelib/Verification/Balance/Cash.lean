import Gamelib.Core.Budget
import Gamelib.Verification.Search.Trace

/-! Search for profitable cycles and prove that repeated trades stay solvent. -/

namespace Gamelib
namespace System
variable {S A : Type} (m : System S A Int)

/-- Signals are signed cash flows. The system state must include all noncash constraints. -/
def profitable [DecidableEq S] (choices : List A) (limit : Nat) (capital : Int) :=
  m.counterexample choices limit fun t =>
    !(t.outcome.state == m.initial && t.outcome.signals.sum > 0 &&
      Budget.required t.outcome.signals ≤ capital)

private def profitableTR [DecidableEq S] (choices : List A) (limit : Nat) (capital : Int) :=
  m.counterexample choices limit fun t =>
    !(t.outcome.state == m.initial &&
      (Budget.closing? capital t.outcome.signals).any (capital < ·))

@[csimp] private theorem profitable_eq : @profitable = @profitableTR := by
  funext S A m _ choices limit capital
  have gain (xs : List Int) : (Budget.closing? capital xs).any (capital < ·) =
      (xs.sum > 0 && Budget.required xs ≤ capital) := by
    rw [Budget.closing_eq]
    split <;> simp_all <;> omega
  simp [profitable,profitableTR,gain,Bool.and_assoc]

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

private def opportunityTR (choices : List A) (setupLimit cycleLimit : Nat) (cash : Int) :=
  m.findTraceResult choices setupLimit fun t =>
    (Budget.closing? cash t.outcome.signals).bind fun available =>
      ({ m with initial := t.outcome.state }).profitable choices cycleLimit available

@[csimp] private theorem opportunity_eq : @opportunity = @opportunityTR := by
  funext S A _ m choices setupLimit cycleLimit cash
  have settle (xs : List Int) (f : Int → Option (Trace S A Int)) :
      (Budget.closing? cash xs).bind f =
        if Budget.required xs ≤ cash then f (cash + xs.sum) else none := by
    rw [Budget.closing_eq]
    split <;> rfl
  simp only [opportunityTR,findTraceResult_eq,opportunity,settle]

end Gamelib.System
