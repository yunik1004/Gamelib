import Gamelib.Simulation.Prediction.Live.Basic
import Gamelib.Simulation.Prediction.Extend

/-! Append and correct inputs after discarding confirmed history. -/

namespace Gamelib.System.Prediction

variable {S A E : Type} {game : System S A E}

namespace Live
variable (live : Live game)

/-- Execute only the new inputs. Keep the editable window open and append the
new signals in order. A rejection gives the absolute tick across both segments. -/
@[inline] def extend (extra : List A) : Except (Failure A) (Live game) :=
  if extra.isEmpty then .ok live else
    match h : Internal.extendForecast game live.first live.provisional live.forecast extra with
    | .error why => .error why
    | .ok out => .ok ⟨live.first,live.base,live.provisional ++ extra,out,
        Internal.extendForecast_ok live.simulated h⟩

@[simp] theorem extend_nil : live.extend [] = .ok live := rfl

/-- A rejection occurs in the extension, after a successful prefix starting at
the forecast state. The tick counts from the supplied checkpoint's absolute origin. -/
theorem extend_rejected {extra : List A} {e : Failure A} (bad : live.extend extra = .error e) :
    ∃ before a after s, extra = before ++ a :: after ∧
      game.endpoint live.forecast.state before = some s ∧ game.step s a = none ∧
      e = .rejected (live.first + live.provisional.length + before.length) a := by
  unfold extend at bad
  split at bad
  · contradiction
  · split at bad
    · rename_i h
      cases bad
      exact Internal.extendForecast_error h
    · contradiction

/-- Check absolute tick positions in request order before simulating the edited
window. The last edit at each tick wins. A failed batch returns no partial state. -/
def correctMany (edits : List (Nat × A)) : Except (Failure A) (Live game) :=
  if edits.isEmpty then .ok live else
    match invalidEditAt? live.first live.provisional.length edits with
    | some failure => .error failure
    | none => Live.start game live.first live.base (patch live.first live.provisional.toArray edits)

@[simp] theorem correctMany_nil : live.correctMany [] = .ok live := rfl

/-- A failed packet names the first out-of-window request or, when every
position is valid, the first rejected input in the final edited window. The
successful prefix runs from the supplied checkpoint, even without a full log. -/
theorem correctMany_error {edits : List (Nat × A)} {e : Failure A}
    (bad : live.correctMany edits = .error e) :
    (∃ prior tick input rest, edits = prior ++ (tick,input) :: rest ∧
      (∀ edit ∈ prior, live.first ≤ edit.1 ∧ edit.1 < live.first + live.provisional.length) ∧
      ((tick < live.first ∧ e = .confirmed tick) ∨
        (live.first + live.provisional.length ≤ tick ∧ e = .outOfRange tick))) ∨
    ((∀ edit ∈ edits, live.first ≤ edit.1 ∧ edit.1 < live.first + live.provisional.length) ∧
      ∃ before a after s, patch live.first live.provisional.toArray edits = before ++ a :: after ∧
        game.endpoint live.base before = some s ∧ game.step s a = none ∧
        e = .rejected (live.first + before.length) a) := by
  have bounds (xs : List (Nat × A)) :
      invalidEditAt? live.first live.provisional.length xs = none ↔
        ∀ edit ∈ xs, live.first ≤ edit.1 ∧ edit.1 < live.first + live.provisional.length := by
    simp [invalidEditAt?,List.findSome?_eq_none_iff,Prod.forall]
    grind
  unfold correctMany at bad
  split at bad
  · contradiction
  · split at bad
    · rename_i invalid
      cases bad
      simp only [invalidEditAt?,List.findSome?_eq_some_iff,Prod.exists] at invalid
      obtain ⟨prior,tick,input,rest,eq,why,valid⟩ := invalid
      refine .inl ⟨prior,tick,input,rest,eq,(bounds prior).mp ?_,?_⟩
      · exact List.findSome?_eq_none_iff.mpr valid
      · split at why <;> grind
    · rename_i valid
      exact .inr ⟨(bounds edits).mp valid,Live.start_error bad⟩

/-- Replace one provisional input by absolute tick. Earlier ticks are confirmed. -/
def correct (tick : Nat) (input : A) : Except (Failure A) (Live game) :=
  live.correctMany [(tick,input)]

end Live

variable (p : Prediction game)

/-- Compaction preserves append results, including the exact rejection tick. -/
theorem compact_extend (extra : List A) :
    p.compact.extend extra = (p.extend extra).map compact := by
  unfold Live.extend extend
  simp only [compact]
  split
  · rfl
  · split <;> split <;> simp only [Except.map,compact] <;> grind

/-- Starting at a certified checkpoint agrees with predicting from its complete
history and discarding that history, including on rejection. -/
theorem compact_start (inputs : List A) :
    Live.start game p.confirmed.size p.checkpoint.state inputs =
      (game.predictFrom p.confirmed p.checkpoint p.trusted inputs).map compact := by
  unfold Live.start predictFrom simulateFrom
  split <;> split <;> simp only [Except.map,compact] <;> grind

/-- Discarding confirmed history preserves the first invalid edit, rejection
and final forecast for every batch, including repeated and out-of-order edits. -/
theorem compact_correctMany (edits : List (Nat × A)) :
    p.compact.correctMany edits = (p.correctMany edits).map compact := by
  unfold Live.correctMany correctMany
  split
  · rfl
  · rw [show invalidEditAt? p.compact.first p.compact.provisional.length edits =
        p.firstInvalidEdit? edits from rfl]
    cases h : p.firstInvalidEdit? edits
    · exact p.compact_start _
    · rfl

theorem compact_correct (tick : Nat) (input : A) :
    p.compact.correct tick input = (p.correct tick input).map compact := by
  rw [Live.correct,compact_correctMany,correctMany_singleton]

end Gamelib.System.Prediction
