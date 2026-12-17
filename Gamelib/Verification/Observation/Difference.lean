import Gamelib.Verification.Reachability.Search
import Gamelib.Verification.Observation.Diagnosis

/-! Search for a shortest input that produces different observations in two games. -/

namespace Gamelib.Observation

variable {S T A E F V W : Type} (left : Observation S E V W) (right : Observation T F V W)
  (first : System S A E) (second : System T A F)

variable [DecidableEq V] [DecidableEq W]

-- None marks a disagreement. Keep it through every suffix so a later rejection
-- cannot hide an earlier difference.
private def comparison : System (Option (S × T)) A Empty where
  initial := if left.state first.initial = right.state second.initial then
    some (first.initial,second.initial) else none
  step p a :=
    match p with
    | none => some ⟨none,[]⟩
    | some (s,t) =>
      match first.step s a, second.step t a with
      | none, none => none
      | some x, some y =>
        if left.read x = right.read y then some ⟨some (x.state,y.state),[]⟩
        else some ⟨none,[]⟩
      | _, _ => some ⟨none,[]⟩

private theorem mismatch (path : List A) :
    (left.comparison right first second).endpoint none path = some none := by
  induction path with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem detects (s : S) (t : T) (path : List A) :
    (left.comparison right first second).endpoint (some (s,t)) path = some none ↔
      left.steps first s path ≠ right.steps second t path := by
  induction path generalizing s t with
  | nil => simp [System.endpoint,steps]
  | cons a rest ih =>
    have miss := left.mismatch right first second rest
    rw [System.endpoint,steps,steps]
    cases l : first.step s a <;> cases r : second.step t a <;>
      simp [comparison,l,r] at miss ih ⊢
    all_goals try exact miss
    rename_i x y
    by_cases eq : left.read x = right.read y
    · simpa [eq] using ih x.state y.state
    · simpa [eq] using miss

private theorem detects_record (path : List A) :
    (left.comparison right first second).endpoint
      (left.comparison right first second).initial path = some none ↔
      left.record first path ≠ right.record second path := by
  unfold record
  by_cases same : left.state first.initial = right.state second.initial
  · have h := left.detects right first second first.initial second.initial path
    simpa [comparison,same] using h
  · have h := left.mismatch right first second path
    simpa [comparison,same] using h

variable [DecidableEq S] [Hashable S] [DecidableEq T] [Hashable T] [DecidableEq A]

/-- Return a shortest input distinguishing two games, including empty input when initial
observations differ. Explore pairs of underlying states even if their projections agree. -/
def findDifference (actions : List A) (limit : Nat) :=
  (left.comparison right first second).findRoute actions limit Option.isNone

theorem findDifference_sound {actions : List A} {limit : Nat} {result : RouteResult A}
    (hit : left.findDifference right first second actions limit = result) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      left.record first path ≠ right.record second path) limit result := by
  have cert := (left.comparison right first second).findRoute_sound (actions := actions)
    (goal := Option.isNone) (limit := limit) hit
  apply RouteResult.Spec.transfer cert
  intro path
  unfold System.Reaches
  rw [← left.detects_record right first second path,System.endpoint_eq]
  simp [System.replay,Option.map_eq_some_iff]

/-- A shortest witness ends at its first difference. -/
theorem findDifference_diagnose {actions : List A} {limit : Nat} {path : List A}
    (hit : left.findDifference right first second actions limit = .found path) :
    ∃ d, left.diagnose right first second path = some d ∧ d.index = path.length := by
  obtain ⟨⟨allowed,diff⟩,_,shortest⟩ := left.findDifference_sound right first second hit
  cases h : left.diagnose right first second path with
  | none => exact (diff ((left.diagnose_iff right first second path).mp h)).elim
  | some d =>
    obtain ⟨bound,prefixes⟩ := left.diagnose_first right first second h
    have le := shortest (path.take d.index)
      ⟨fun a mem => allowed a (List.mem_of_mem_take mem),(prefixes _).mpr (Nat.le_refl _)⟩
    exact ⟨d,rfl,Nat.le_antisymm bound (Nat.le_trans le (List.length_take_le _ _))⟩

/-- Exhaustive agreement covers recordings of every length over the supplied inputs. -/
theorem equal_of_unreachable {actions : List A} {limit : Nat}
    (hit : left.findDifference right first second actions limit = .unreachable)
    {path : List A} (allowed : ∀ a ∈ path, a ∈ actions) :
    left.record first path = right.record second path := by
  have cert := left.findDifference_sound right first second hit
  exact Classical.byContradiction fun diff => cert path ⟨allowed,diff⟩

end Gamelib.Observation
