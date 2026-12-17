import Gamelib.Interaction.Focus.Basic
import Gamelib.Space.Transitions.Priority
import Std.Data.HashSet

/-! Give selected navigation shortcuts priority over a panel's usual controls. -/

namespace Gamelib.Panel

variable {I S P K A E : Type} [DecidableEq I] [DecidableEq K]
  (p : Panel I S P A) (plan : FocusPlan I S K A) (preferred : S → Transitions I K)

private def liveRows (s : S) : Transitions I K :=
  let live := p.focusScope plan s
  (preferred s).filter fun e => live.contains e.source && live.contains e.target

/-- Choose the first preferred destination in scope for this live source.
Skip disabled, hidden and out-of-scope widgets before resolving conflicts. -/
def preferredFocusTarget (s : S) (i : I) (k : K) : Option I :=
  (p.liveRows plan preferred s).step i k

/-- Give live shortcuts precedence over the original movements and activation.
Reevaluate both endpoints on each screen. Keep the old binding, including a
blocked move, when no shortcut applies. -/
def preferFocusMoves : FocusPlan I S K A :=
  {plan with moves := fun s => Transitions.prioritize (p.liveRows plan preferred s) (plan.moves s)}

/-- Build the live widget set and index preferred movements each time the plan
requests a screen's rows. The resulting plan still uses ordered transition lists. -/
def preferFocusMovesIndexed [Hashable I] [Hashable K] : FocusPlan I S K A :=
  {plan with moves := fun s =>
    let live := Std.HashSet.ofList (p.focusScope plan s)
    let rows := (preferred s).filter fun e => live.contains e.source && live.contains e.target
    Transitions.prioritizeIndexed rows (plan.moves s)}

@[simp] theorem preferFocusMovesIndexed_eq [Hashable I] [Hashable K] :
    p.preferFocusMovesIndexed plan preferred = p.preferFocusMoves plan preferred := by
  have eq (xs : List I) (i : I) : (Std.HashSet.ofList xs).contains i = xs.contains i := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [preferFocusMovesIndexed,preferFocusMoves,liveRows,eq,Transitions.prioritizeIndexed_eq]

variable (s : S) (i : I) (k : K)

theorem preferredFocusTarget_eq_none_iff :
    p.preferredFocusTarget plan preferred s i k = none ↔
      ∀ e ∈ preferred s, e.source = i → e.action = k →
        i ∉ p.focusScope plan s ∨ e.target ∉ p.focusScope plan s := by
  simp only [preferredFocusTarget,Transitions.step_eq_none_iff,liveRows,List.mem_filter,
    Bool.and_eq_true,List.contains_iff_mem]
  grind

theorem preferredFocusTarget_live {j : I}
    (hit : p.preferredFocusTarget plan preferred s i k = some j) :
    i ∈ p.focusScope plan s ∧ j ∈ p.focusScope plan s := by
  obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have keys := List.find?_some found
  have live := (List.mem_filter.mp (List.mem_of_find?_eq_some found)).2
  simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at keys live
  exact keys.1 ▸ live

theorem preferFocusMoves_deterministic (h : (plan.moves s).deterministic) :
    ((p.preferFocusMoves plan preferred).moves s).deterministic :=
  Transitions.prioritize_deterministic _ _ h

theorem preferFocusMoves_move :
    ((p.preferFocusMoves plan preferred).moves s).step i k =
      (p.preferredFocusTarget plan preferred s i k).or ((plan.moves s).step i k) :=
  Transitions.step_prioritize _ _ _ _

/-- A shortcut changes only focus and emits no signals. If none applies,
preserve the full original result, including failures and restoration. -/
theorem preferFocusMoves_step (game : System S A E) :
    p.focusStep game (p.preferFocusMoves plan preferred) (s,i) k =
      match p.preferredFocusTarget plan preferred s i k with
      | some j => .ok ⟨(s,j),[]⟩
      | none => p.focusStep game plan (s,i) k := by
  cases hit : p.preferredFocusTarget plan preferred s i k with
  | none =>
    simp only [focusStep,preferFocusMoves_move,hit,Option.none_or]
    rfl
  | some j =>
    obtain ⟨src,dst⟩ := p.preferredFocusTarget_live plan preferred s i k hit
    have scope : p.focusScope (p.preferFocusMoves plan preferred) s = p.focusScope plan s := rfl
    simp [focusStep,scope,preferFocusMoves_move,hit,src,dst]

/-- Applying a higher priority layer last gives the same plan as listing it
first. The equality covers all screens, including activation and restoration. -/
theorem preferFocusMoves_append (lower : S → Transitions I K) :
    p.preferFocusMoves plan (fun ctx => preferred ctx ++ lower ctx) =
      p.preferFocusMoves (p.preferFocusMoves plan lower) preferred := by
  simp only [preferFocusMoves,liveRows,focusScope,List.filter_append,Transitions.prioritize_append]

end Gamelib.Panel
