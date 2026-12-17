import Gamelib.Core.SublistCost
import Gamelib.Interaction.Focus.Extension
import Gamelib.Verification.Focus.Audit

/-! Minimum-cost escape routes that preserve a panel's existing controls. -/

namespace Gamelib.Panel

variable {I S P K A : Type} [DecidableEq I] [DecidableEq K] [DecidableEq S]
  (p : Panel I S P A) (plan : FocusPlan I S K A) (screen : S) (start : I)
  (keys : List K) (exits : List I)

/-- The proposed moves use free keys without competing with each other.
Every widget reachable after adding them has a route to an exit. -/
def IsFocusRepair (rows : Transitions I K) : Prop :=
  (∀ e ∈ rows, p.canAddMove plan screen keys e) ∧ rows.deterministic = true ∧
    ∃ report, p.focusPlanAudit (p.addFocusMoves plan screen keys rows) screen start keys exits =
      .ok report ∧ report.stranded = []

theorem IsFocusRepair.escape {rows : Transitions I K}
    (ok : p.IsFocusRepair plan screen start keys exits rows) (i : I)
    (reached : p.CanNavigate (p.addFocusMoves plan screen keys rows) screen keys start i) :
    ∃ exit ∈ exits, p.CanNavigate (p.addFocusMoves plan screen keys rows) screen keys i exit := by
  obtain ⟨_,_,report,checked,empty⟩ := ok
  apply Classical.byContradiction
  intro stuck
  have mem := (p.focusPlanAudit_spec _ screen keys checked i).2.mpr ⟨reached,stuck⟩
  simp [empty] at mem

private def passesRepair (rows : Transitions I K) : Bool :=
  rows.deterministic && match
    p.focusPlanAudit (p.addFocusMoves plan screen keys rows) screen start keys exits with
    | .error _ => false
    | .ok report => report.stranded.isEmpty

variable (candidates : Transitions I K) (cost : Edge I K → Nat) (budget : Nat)

private theorem exitCandidate {rows : Transitions I K} (sub : rows.Sublist candidates)
    (ok : p.IsFocusRepair plan screen start keys exits rows) :
    Transitions.hasGoalCandidate
      (plan.moves screen ++ candidates.filter (p.canAddMove plan screen keys)) start exits := by
  let fixed := p.addFocusMoves plan screen keys rows
  obtain ⟨exit,goal,path,_,out,run,dest⟩ :=
    IsFocusRepair.escape p plan screen start keys exits ok start
      ⟨[],by simp,⟨start,[]⟩,rfl,rfl⟩
  have hit : (p.movement fixed screen start).endpoint start path = some exit := by
    rw [System.endpoint_eq]
    exact Option.map_eq_some_iff.mpr ⟨out,run,dest⟩
  rw [p.movement_endpoint] at hit
  apply Transitions.hasGoalCandidate_of_follow _ _ hit goal
  unfold Transitions.restrictTo
  apply List.Subset.trans List.filter_sublist.subset
  simp only [fixed,addFocusMoves,↓reduceIte]
  exact (List.Sublist.append (List.Sublist.refl _) (sub.filter _)).subset

/-- Find a cheapest subsequence of proposed moves within the inclusive budget.
On ties skip the earliest differing proposal. Invalid panels and unavailable
starts return errors. An empty list means no repair is needed. A missing result
means no affordable repair exists. Search can take exponential time. -/
def repairFocus? : Except (FocusIssue I) (Option (Transitions I K)) :=
  match p.focusTable plan screen start keys with
  | .error issue => .error issue
  | .ok _ =>
    let eligible := candidates.filter (p.canAddMove plan screen keys)
    if !Transitions.hasGoalCandidate (plan.moves screen ++ eligible) start exits then .ok none
    else .ok (SublistCost.cheapest? cost eligible
      (p.passesRepair plan screen start keys exits) budget)

private theorem acceptedRepair (rows : Transitions I K) :
    rows.Sublist (candidates.filter (p.canAddMove plan screen keys)) ∧
      p.passesRepair plan screen start keys exits rows = true ↔
    rows.Sublist candidates ∧ p.IsFocusRepair plan screen start keys exits rows := by
  have eligible : rows.Sublist (candidates.filter (p.canAddMove plan screen keys)) ↔
      rows.Sublist candidates ∧ ∀ e ∈ rows, p.canAddMove plan screen keys e := by
    constructor
    · intro sub
      exact ⟨sub.trans List.filter_sublist, fun e mem => (List.mem_filter.mp (sub.subset mem)).2⟩
    · rintro ⟨sub,all⟩
      have h := sub.filter (p.canAddMove plan screen keys)
      rwa [List.filter_eq_self.mpr all] at h
  rw [eligible]
  unfold IsFocusRepair passesRepair
  cases p.focusPlanAudit (p.addFocusMoves plan screen keys rows) screen start keys exits <;>
    simp [and_assoc]

theorem repairFocus_spec {result : Option (Transitions I K)}
    (checked : p.repairFocus? plan screen start keys exits candidates cost budget = .ok result) :
    match result with
    | none => ∀ rows, rows.Sublist candidates → p.IsFocusRepair plan screen start keys exits rows →
        budget < (rows.map cost).sum
    | some rows => rows.Sublist candidates ∧ p.IsFocusRepair plan screen start keys exits rows ∧
        (rows.map cost).sum ≤ budget ∧ ∀ other, other.Sublist candidates →
          p.IsFocusRepair plan screen start keys exits other →
            (rows.map cost).sum ≤ (other.map cost).sum := by
  unfold repairFocus? at checked
  split at checked
  · contradiction
  dsimp only at checked
  split at checked
  · rename_i missing
    cases checked
    intro rows sub ok
    simp [p.exitCandidate plan screen start keys exits candidates sub ok] at missing
  have best := SublistCost.cheapest_spec cost (candidates.filter (p.canAddMove plan screen keys))
    (p.passesRepair plan screen start keys exits) budget
  rw [Except.ok.inj checked] at best
  have iff := p.acceptedRepair plan screen start keys exits candidates
  cases result with
  | none =>
    intro rows sub ok
    exact (iff rows).mpr ⟨sub,ok⟩ |>.elim (best rows)
  | some rows =>
    obtain ⟨sub,ok,limit,least⟩ := best
    obtain ⟨orig,safe⟩ := (iff rows).mp ⟨sub,ok⟩
    exact ⟨orig,safe,limit,fun other h good => ((iff other).mpr ⟨h,good⟩).elim (least other)⟩

/-- The search returns an empty list exactly when the original audit
succeeds with no stranded widgets, even with free proposals. -/
theorem repairFocus_empty_iff :
    p.repairFocus? plan screen start keys exits candidates cost budget = .ok (some []) ↔
      ∃ report, p.focusPlanAudit plan screen start keys exits = .ok report ∧
        report.stranded = [] := by
  constructor
  · intro done
    have ok := (p.repairFocus_spec plan screen start keys exits candidates cost budget done).2.1
    simpa only [addFocusMoves_nil] using ok.2.2
  · rintro ⟨report,checked,empty⟩
    have safe : p.IsFocusRepair plan screen start keys exits [] :=
      ⟨by simp,rfl,report,by rw [addFocusMoves_nil,checked],empty⟩
    have sub := List.nil_sublist candidates
    have hit := p.exitCandidate plan screen start keys exits candidates sub safe
    have pass := ((p.acceptedRepair plan screen start keys exits candidates []).mpr ⟨sub,safe⟩).2
    unfold repairFocus?
    cases built : p.focusTable plan screen start keys with
    | error why => unfold focusPlanAudit at checked; rw [built] at checked; contradiction
    | ok table => simp [hit,SublistCost.cheapest_empty _ _ _ _ pass]

/-- Once the start passes validation, failure rules out every affordable repair. -/
theorem repairFocus_none_iff {table : Transitions I K}
    (valid : p.focusTable plan screen start keys = .ok table) :
    p.repairFocus? plan screen start keys exits candidates cost budget = .ok none ↔
      ∀ rows, rows.Sublist candidates → (rows.map cost).sum ≤ budget →
        ¬ p.IsFocusRepair plan screen start keys exits rows := by
  cases h : p.repairFocus? plan screen start keys exits candidates cost budget with
  | error why =>
    unfold repairFocus? at h
    rw [valid] at h
    simp only at h
    split at h <;> contradiction
  | ok result =>
    have spec := p.repairFocus_spec plan screen start keys exits candidates cost budget h
    cases result with
    | none =>
      exact ⟨fun _ rows sub le ok => Nat.not_lt_of_ge le (spec rows sub ok),fun _ => rfl⟩
    | some rows =>
      exact ⟨fun e => (by cases e),fun no => absurd spec.2.1 (no _ spec.1 spec.2.2.1)⟩

end Gamelib.Panel
