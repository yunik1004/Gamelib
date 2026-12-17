import Gamelib.Verification.CueWindow.Timing.Replay
import Gamelib.Verification.Tradeoffs

/-! Compare elapsed ticks and input counts across failing replays. -/

namespace Gamelib

namespace CueProgram
variable {S A F E K C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (program : CueProgram K C I) (game : System S A F) (read : S → A → Change S F → List (CueTick E K C I))
  (closed : S → Bool)

variable [DecidableEq S] [Hashable S] [DecidableEq A] [DecidableEq K]
  [Hashable E] [Hashable K] [Hashable C] [Hashable I]

/-- Return one failing replay per nondominated pair of ticks and input count.
Use price for elapsed ticks and usage for the number of accepted inputs. -/
def issueTradeoffs (actions : List A) (limit : Nat)
    (accept : CueBatchIssue E I → Bool := fun _ => true) (simultaneous : Bool := false) :=
  (program.timedMonitor game read closed accept simultaneous).tradeoffs monitorTicks (fun _ _ _ => 1)
    actions Option.isNone limit

variable {actions : List A} {limit : Nat} {plans : List (Tradeoff A)}
  {accept : CueBatchIssue E I → Bool} {simultaneous : Bool}

theorem issueTradeoffs_sound
    (hit : program.issueTradeoffs game read closed actions limit accept simultaneous = .complete plans) :
    (∀ p ∈ plans, program.FailsAt game read closed actions p.path p.price accept simultaneous ∧
      p.usage = p.path.length) ∧
    (∀ path n, program.FailsAt game read closed actions path n accept simultaneous →
      ∃ p ∈ plans, p.price ≤ n ∧ p.usage ≤ path.length) ∧
    plans.Pairwise (fun x y => ¬x.dominates y ∧ ¬y.dominates x) := by
  let m := program.timedMonitor game read closed accept simultaneous
  have spec := m.tradeoffs_sound monitorTicks (fun _ _ _ => 1) actions Option.isNone hit
  refine ⟨?_,?_,spec.2.2⟩
  · intro p mem
    obtain ⟨paid,spent⟩ := spec.1 p mem
    exact ⟨(program.timedMonitor_priced_iff ..).mp paid,((m.priced_one_iff ..).mp spent).2⟩
  · intro path n fail
    have paid := (program.timedMonitor_priced_iff ..).mpr fail
    exact spec.2.1 path n path.length paid ((m.priced_one_iff ..).mpr
      ⟨(m.reaches_iff_priced monitorTicks ..).mpr ⟨_,paid⟩,rfl⟩)

/-- Every frontier replay uses the fewest inputs among selected failures that
happen no later. This also breaks ties in elapsed time for bestWithin. -/
theorem issueTradeoffs_shortest
    (hit : program.issueTradeoffs game read closed actions limit accept simultaneous = .complete plans)
    {p : Tradeoff A} (mem : p ∈ plans) {path : List A} {n : Nat}
    (fail : program.FailsAt game read closed actions path n accept simultaneous) (early : n ≤ p.price) :
    p.path.length ≤ path.length := by
  obtain ⟨valid,cover,pairs⟩ := program.issueTradeoffs_sound game read closed hit
  obtain ⟨q,mq,fast,short⟩ := cover path n fail
  have len := (valid p mem).2
  by_cases le : p.path.length ≤ path.length
  · exact le
  have eq := Pareto.eq_of_pairwise Tradeoff.dominates pairs mq mem
    (by simp [Tradeoff.dominates,Tradeoff.covers]; omega)
  subst q
  omega

/-- A complete frontier answers every input budget without another search. -/
theorem issueTradeoffs_bestWithin
    (hit : program.issueTradeoffs game read closed actions limit accept simultaneous = .complete plans)
    (maxInputs : Nat) :
    match Tradeoff.bestWithin plans maxInputs with
    | none => ∀ path n, ¬(program.FailsAt game read closed actions path n accept simultaneous ∧
        path.length ≤ maxInputs)
    | some p => p ∈ plans ∧
      (program.FailsAt game read closed actions p.path p.price accept simultaneous ∧ p.path.length ≤ maxInputs) ∧
      ∀ other n, program.FailsAt game read closed actions other n accept simultaneous ∧ other.length ≤ maxInputs →
        p.price ≤ n := by
  let m := program.timedMonitor game read closed accept simultaneous
  have spec := m.tradeoffs_sound monitorTicks (fun _ _ _ => 1) actions Option.isNone hit
  have best := System.FrontierSpec.bestWithin _ _ _ _ _ spec maxInputs
  cases h : Tradeoff.bestWithin plans maxInputs <;> rw [h] at best <;>
    simp only [System.within_steps_iff,m,timedMonitor_priced_iff] at best ⊢ <;> exact best

end CueProgram
end Gamelib
