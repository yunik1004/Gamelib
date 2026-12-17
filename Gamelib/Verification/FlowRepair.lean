import Gamelib.Core.SublistCost
import Gamelib.Verification.Flow

/-!
# Add escape routes to a first-match transition table

Choose from proposed rows without changing existing moves. Each trial checks every
reachable state, including states that the proposed rows make reachable.
-/

namespace Gamelib.Transitions

variable {S A : Type} [DecidableEq S] [DecidableEq A] (edges : Transitions S A)

/-- Appending rows preserves the destination of every previously accepted move. -/
theorem step_append_of_some (extra : Transitions S A) {s t : S} {a : A}
    (h : edges.step s a = some t) : (edges ++ extra).step s a = some t := by
  unfold step at *
  rw [List.find?_append]
  cases he : edges.find? (fun e => e.source == s && e.action == a) <;>
    simp [he] at h ⊢
  exact h

/-- Any previously accepted input sequence still ends at the same state. -/
theorem follow_append_rows (extra : Transitions S A) {s t : S} {xs : List A}
    (h : edges.follow s xs = some t) : (edges ++ extra).follow s xs = some t := by
  induction xs generalizing s with
  | nil => exact h
  | cons a rest ih =>
    cases ha : edges.step s a with
    | none => simp [follow,ha] at h
    | some u =>
      have tail := ih (s := u) (by simpa [follow,ha] using h)
      simpa [follow,edges.step_append_of_some extra ha] using tail

/-- Every accepted trace admits a continuation to a goal, possibly with no more inputs. -/
def Recoverable (start : S) (goals : List S) : Prop :=
  ∀ xs s, edges.follow start xs = some s →
    ∃ ys t, t ∈ goals ∧ edges.follow start (xs ++ ys) = some t

theorem not_recoverable_no_goals (start : S) : ¬ edges.Recoverable start [] := by
  intro ok
  obtain ⟨_,_,h,_⟩ := ok [] start rfl
  contradiction

variable (start : S) (goals : List S) (candidates : Transitions S A)
  (cost : Edge S A → Nat) (budget : Nat)

private theorem goalCandidate {rows : Transitions S A} (sub : rows.Sublist candidates)
    (ok : (edges ++ rows).Recoverable start goals) :
    Transitions.hasGoalCandidate (edges ++ candidates) start goals := by
  obtain ⟨xs,t,goal,hit⟩ := ok [] start rfl
  exact hasGoalCandidate_of_follow _ (List.Sublist.append (List.Sublist.refl edges) sub).subset hit goal

private def passes (extra : Transitions S A) :=
  ((edges ++ extra).audit [] start goals).stranded.isEmpty

private theorem passes_iff (extra : Transitions S A) :
    edges.passes start goals extra = true ↔ (edges ++ extra).Recoverable start goals :=
  List.isEmpty_iff.trans ((edges ++ extra).stranded_eq_nil_iff_follow [] start goals)

/-- Return the cheapest subsequence to append within the inclusive budget.
On equal costs, skip the earliest differing candidate. An empty result list means
the original table already works. A missing result means no affordable repair exists. -/
def repairEscapes? : Option (Transitions S A) :=
  if !Transitions.hasGoalCandidate (edges ++ candidates) start goals then none else
    SublistCost.cheapest? cost candidates (edges.passes start goals) budget

/-- The returned rows restore recovery after every accepted trace and minimize total cost.
Failure excludes every affordable subsequence, including the empty one. -/
theorem repairEscapes_spec :
    match edges.repairEscapes? start goals candidates cost budget with
    | none => ∀ rows, rows.Sublist candidates → (edges ++ rows).Recoverable start goals →
        budget < (rows.map cost).sum
    | some rows => rows.Sublist candidates ∧ (edges ++ rows).Recoverable start goals ∧
        (rows.map cost).sum ≤ budget ∧
        ∀ other, other.Sublist candidates → (edges ++ other).Recoverable start goals →
          (rows.map cost).sum ≤ (other.map cost).sum := by
  have h := SublistCost.cheapest_spec cost candidates (edges.passes start goals) budget
  unfold repairEscapes?
  by_cases missing : (!Transitions.hasGoalCandidate (edges ++ candidates) start goals) = true
  · rw [ite_eq_left missing]
    intro rows sub ok
    simp [edges.goalCandidate start goals candidates sub ok] at missing
  rw [ite_eq_right missing]
  cases he : SublistCost.cheapest? cost candidates (edges.passes start goals) budget <;>
    rw [he] at h <;> simpa only [passes_iff] using h

theorem repairEscapes_empty_iff :
    edges.repairEscapes? start goals candidates cost budget = some [] ↔
      edges.Recoverable start goals := by
  constructor
  · intro h
    have spec := edges.repairEscapes_spec start goals candidates cost budget
    rw [h] at spec
    simpa using spec.2.1
  · intro ok
    unfold repairEscapes?
    split
    · rename_i empty
      have hit := edges.goalCandidate start goals candidates (List.nil_sublist candidates) (by simpa using ok)
      simp [hit] at empty
    apply SublistCost.cheapest_empty
    exact (edges.passes_iff start goals []).mpr (by simpa using ok)

theorem repairEscapes_none_iff :
    edges.repairEscapes? start goals candidates cost budget = none ↔
      ∀ rows, rows.Sublist candidates → (rows.map cost).sum ≤ budget →
        ¬ (edges ++ rows).Recoverable start goals := by
  have spec := edges.repairEscapes_spec start goals candidates cost budget
  cases h : edges.repairEscapes? start goals candidates cost budget <;> rw [h] at spec
  · exact ⟨fun _ rows sub le ok => Nat.not_lt_of_ge le (spec rows sub ok),fun _ => rfl⟩
  · exact ⟨fun e => by contradiction,fun no => absurd spec.2.1 (no _ spec.1 spec.2.2.1)⟩

end Gamelib.Transitions
