import Gamelib.Verification.Assignment.Deletion
import Gamelib.Interaction.TapPlan.Repair
import Gamelib.Interaction.Rhythm.Cues
import Gamelib.Interaction.TapPlan.Held
import Gamelib.Interaction.HeldReplay

namespace Gamelib.BeatCue
open InputCue

inductive PlanError where
  | invalid (rows : List (Nat × List Issue))
  | blocked (row : Nat)
  deriving Repr, DecidableEq

variable {K : Type} [DecidableEq K] (m : TempoMap) (timing : K → Timing)

/-- Validate all beat rows before searching for key-down times in ticks. -/
def planHeld (cs : List (BeatCue K)) : Except PlanError (Timeline Nat K) :=
  match compile m cs with
  | .error _ => .error (.invalid (diagnostics m cs))
  | .ok rows => (InputCue.planHeldChecked timing rows).mapError PlanError.blocked

/-- Dropping diagnostics gives the same taps as compiling first and running
the tick planner on the resulting chart. -/
theorem planHeld_toOption (cs : List (BeatCue K)) :
    (planHeld m timing cs).toOption = (compile m cs).toOption.bind (InputCue.planHeld timing) := by
  unfold planHeld
  cases compile m cs with
  | error => rfl
  | ok rows =>
    change ((InputCue.planHeldChecked timing rows).mapError PlanError.blocked).toOption =
      InputCue.planHeld timing rows
    rw [← InputCue.planHeldChecked_toOption]
    cases InputCue.planHeldChecked timing rows <;> rfl

private theorem playable_iff {cs : List (BeatCue K)} {rows : List (InputCue K)}
    (ok : compile m cs = .ok rows) :
    (∃ taps, planHeld m timing cs = .ok taps) ↔ (InputCue.planHeld timing rows).isSome := by
  have same : (planHeld m timing cs).toOption = InputCue.planHeld timing rows := by
    rw [planHeld_toOption,ok]
    rfl
  rw [← same]
  cases planHeld m timing cs <;> simp [Except.toOption]

theorem planHeld_spec (cs : List (BeatCue K)) :
    match planHeld m timing cs with
    | .error (.invalid issues) => issues = diagnostics m cs ∧ issues ≠ []
    | .error (.blocked i) => i < cs.length ∧ ∃ rows, compile m cs = .ok rows ∧
        ∀ n, (∃ ys, HeldFits timing (rows.take n) ys) ↔ n ≤ i
    | .ok xs => ∃ rows, compile m cs = .ok rows ∧ HeldFits timing rows xs ∧
        (review timing rows (heldTrace timing xs)).passed := by
  unfold planHeld
  cases e : compile m cs with
  | error bad =>
    refine ⟨rfl,?_⟩
    rw [ne_eq,diagnostics_empty_iff,e]
    simp [Except.toOption]
  | ok rows =>
    dsimp only
    have spec := InputCue.planHeldChecked_spec timing rows
    cases h : InputCue.planHeldChecked timing rows <;> rw [h] at spec
    · exact ⟨by rw [← compile_length m e]; exact spec.1,rows,rfl,spec.2⟩
    · exact ⟨rows,rfl,spec,spec.review_passed⟩

/-- Report invalid beat rows first. For a valid chart, return the original
indices of one irreducible timing conflict, or none if playable. -/
def heldConflict (cs : List (BeatCue K)) : Except (List (Nat × List Issue)) (Option (List Nat)) :=
  match compile m cs with
  | .error _ => .error (diagnostics m cs)
  | .ok rows => .ok (InputCue.heldConflict? timing rows)

theorem heldConflict_spec (cs : List (BeatCue K)) :
    match heldConflict m timing cs with
    | .error issues => issues = diagnostics m cs ∧ issues ≠ []
    | .ok none => ∃ rows xs, compile m cs = .ok rows ∧ HeldFits timing rows xs
    | .ok (some ids) =>
      (∃ i pre, planHeld m timing cs = .error (.blocked i) ∧ i < cs.length ∧
        ids = pre ++ [i] ∧ pre.Sublist (List.range i)) ∧
      ∃ rows, compile m cs = .ok rows ∧
        let playable := fun js : List Nat =>
          ∃ xs, HeldFits timing (js.filterMap fun j => rows[j]?) xs
        ¬ playable ids ∧ ∀ ys, ys.Sublist ids → ys.length < ids.length → playable ys := by
  unfold heldConflict planHeld
  cases e : compile m cs with
  | error bad =>
    refine ⟨rfl,?_⟩
    rw [ne_eq,diagnostics_empty_iff,e]
    simp [Except.toOption]
  | ok rows =>
    dsimp only
    have spec := InputCue.heldConflict_spec timing rows
    cases h : InputCue.heldConflict? timing rows <;> rw [h] at spec
    · obtain ⟨xs,fit⟩ := spec
      exact ⟨rows,xs,rfl,fit⟩
    · obtain ⟨⟨i,pre,blocked,eq,sub⟩,bad,minimal⟩ := spec
      have limit := planHeldChecked_spec timing rows
      rw [blocked] at limit
      exact ⟨⟨i,pre,by rw [blocked]; rfl,by rw [← compile_length m e]; exact limit.1,eq,sub⟩,
        rows,rfl,bad,minimal⟩

/-- For a valid chart, report all single-row repairs in source order.
An empty list means no single removal suffices. -/
def heldRepairs (cs : List (BeatCue K)) : Except (List (Nat × List Issue)) (Option (List Nat)) :=
  match compile m cs with
  | .error _ => .error (diagnostics m cs)
  | .ok rows => .ok (InputCue.heldRepairs? timing rows)

theorem heldRepairs_spec (cs : List (BeatCue K)) :
    let playable := fun chart => ∃ taps, planHeld m timing chart = .ok taps
    match heldRepairs m timing cs with
    | .error issues => issues = diagnostics m cs ∧ issues ≠ []
    | .ok none => playable cs
    | .ok (some ids) => ¬ playable cs ∧ ids.Sublist (List.range cs.length) ∧
        ∀ i, i ∈ ids ↔ i < cs.length ∧ playable (cs.eraseIdx i) := by
  have works (chart : List (BeatCue K)) (rows : List (InputCue K))
      (ok : compile m chart = .ok rows) :
      (∃ taps, planHeld m timing chart = .ok taps) ↔ ∃ taps, HeldFits timing rows taps := by
    rw [playable_iff m timing ok,InputCue.planHeld_iff]
  simp only [heldRepairs]
  cases e : compile m cs with
  | error bad =>
    refine ⟨rfl,?_⟩
    rw [ne_eq,diagnostics_empty_iff,e]
    simp [Except.toOption]
  | ok rows =>
    simp only
    have spec := InputCue.heldRepairs_spec timing rows
    cases h : InputCue.heldRepairs? timing rows <;> rw [h] at spec
    · exact (works cs rows e).mpr spec
    · obtain ⟨bad,sub,each⟩ := spec
      have len := compile_length m e
      refine ⟨fun ok => bad ((works cs rows e).mp ok),by rwa [len] at sub,fun i => ?_⟩
      rw [each,len,works _ _ (compile_eraseIdx m e i)]

private def withoutRows {A : Type} (cs : List A) (ids : List Nat) (start : Nat) :=
  (cs.zipIdx start).filterMap fun (c,i) => if ids.contains i then none else some c

omit [DecidableEq K] in
private theorem compile_withoutRows {cs : List (BeatCue K)} {rows : List (InputCue K)}
    (ok : compile m cs = .ok rows) (ids : List Nat) (start : Nat) :
    compile m (withoutRows cs ids start) = .ok (withoutRows rows ids start) := by
  induction cs generalizing rows start with
  | nil =>
    simp [compile] at ok
    simp [ok,withoutRows,compile]
  | cons c cs ih =>
    have all := (compile_ok m _).mp (by rw [ok]; rfl)
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (all c (by simp))
    have good : (cs.map (prepare? m)).all Option.isSome := by
      simp [List.all_eq_true]
      exact fun a ha => all a (by simp [ha])
    simp [compile,hx,good] at ok
    subst rows
    have recOk := ih (rows := (cs.map (prepare? m)).filterMap id)
      (by simp [compile,good]) (start+1)
    simp only [withoutRows,List.zipIdx_cons,List.filterMap_cons] at recOk ⊢
    by_cases deleted : start ∈ ids
    · simpa [deleted] using recOk
    · simp [deleted,compile,hx] at recOk ⊢
      split at recOk <;> simp_all

/-- Remove original zero-based row indices together. Ignore unknown indices. -/
def removeRows (cs : List (BeatCue K)) (ids : List Nat) := Assignment.removeRows cs ids

omit [DecidableEq K] in
theorem compile_removeRows {cs : List (BeatCue K)} {rows : List (InputCue K)}
    (ok : compile m cs = .ok rows) (ids : List Nat) :
    compile m (removeRows cs ids) = .ok (Assignment.removeRows rows ids) := by
  rw [removeRows,Assignment.removeRows_eq,Assignment.removeRows_eq]
  exact compile_withoutRows m ok ids 0

variable (editable : Nat → Bool) (cost : Nat → Nat) (budget : Nat)

/-- Minimize the cost of deletions. A valid chart returns either a list of
original indices or no solution within the budget. -/
def repairHeld (cs : List (BeatCue K)) : Except (List (Nat × List Issue)) (Option (List Nat)) :=
  match compile m cs with
  | .error _ => .error (diagnostics m cs)
  | .ok rows => .ok (InputCue.repairHeld timing editable cost budget rows)

theorem repairHeld_spec (cs : List (BeatCue K)) :
    let allowed := (List.range cs.length).filter editable
    let works := fun ids => ∃ taps, planHeld m timing (removeRows cs ids) = .ok taps
    match repairHeld m timing editable cost budget cs with
    | .error issues => issues = diagnostics m cs ∧ issues ≠ []
    | .ok none => diagnostics m cs = [] ∧
        ∀ ids, ids.Sublist allowed → works ids → budget < (ids.map cost).sum
    | .ok (some ids) => diagnostics m cs = [] ∧ ids.Sublist allowed ∧ works ids ∧
        (ids.map cost).sum ≤ budget ∧
        ∀ other, other.Sublist allowed → works other → (ids.map cost).sum ≤ (other.map cost).sum := by
  simp only [repairHeld]
  cases e : compile m cs with
  | error =>
    refine ⟨rfl,?_⟩
    rw [ne_eq,diagnostics_empty_iff,e]
    simp [Except.toOption]
  | ok rows =>
    have clean : diagnostics m cs = [] := by
      rw [diagnostics_empty_iff,e]; rfl
    have iff (ids) : (∃ taps, HeldFits timing (Assignment.removeRows rows ids) taps) ↔
        ∃ taps, planHeld m timing (removeRows cs ids) = .ok taps := by
      rw [playable_iff m timing (compile_removeRows m e ids),InputCue.planHeld_iff]
    have h := InputCue.repairHeld_spec timing editable cost budget rows
    rw [compile_length m e] at h
    dsimp only
    cases r : InputCue.repairHeld timing editable cost budget rows <;> rw [r] at h
    · exact ⟨clean,fun ids sub ok => h ids sub ((iff ids).mpr ok)⟩
    · exact ⟨clean,h.1,(iff _).mp h.2.1,h.2.2.1,
        fun ids sub ok => h.2.2.2 ids sub ((iff ids).mpr ok)⟩

end Gamelib.BeatCue
