import Gamelib.Core.SublistCost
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
    simp only [planHeld,ok,InputCue.planHeldChecked,← InputCue.planHeld_iff]
    cases InputCue.planHeld timing rows <;> simp [Except.mapError]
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

private theorem withoutRows_sublist {A : Type} (cs : List A) (start : Nat)
    {ys zs : List Nat} (sub : ys.Sublist zs) :
    (withoutRows cs zs start).Sublist (withoutRows cs ys start) := by
  induction cs generalizing start with
  | nil => simp [withoutRows]
  | cons c cs ih =>
    have tail := ih (start + 1)
    simp only [withoutRows,List.zipIdx_cons,List.filterMap_cons] at tail ⊢
    by_cases y : start ∈ ys
    · simpa [y,sub.subset y] using tail
    by_cases z : start ∈ zs
    · simpa [y,z] using tail.cons c
    · simpa [y,z] using tail.cons_cons c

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

/-- Remove original zero-based row indices in one pass. Ignore unknown indices. -/
def removeRows (cs : List (BeatCue K)) (ids : List Nat) := withoutRows cs ids 0

private def playableAfter (rows : List (InputCue K)) (ids : List Nat) :=
  (InputCue.planHeld timing (withoutRows rows ids 0)).isSome

private theorem playableAfter_up (rows : List (InputCue K)) (ys zs : List Nat)
    (sub : ys.Sublist zs) (ok : playableAfter timing rows ys) :
    playableAfter timing rows zs := by
  obtain ⟨xs,fit⟩ := (InputCue.planHeld_iff timing _).mp ok
  obtain ⟨_,_,valid⟩ := fit.sublist (withoutRows_sublist rows 0 sub)
  exact (InputCue.planHeld_iff timing _).mpr ⟨_,valid⟩

variable (editable : Nat → Bool) (cost : Nat → Nat) (budget : Nat)

/-- Minimize the cost of deletions. A valid chart returns either a list of
original indices or no solution within the budget. -/
def repairHeld (cs : List (BeatCue K)) : Except (List (Nat × List Issue)) (Option (List Nat)) :=
  match compile m cs with
  | .error _ => .error (diagnostics m cs)
  | .ok rows =>
    .ok (SublistCost.cheapestUpward? cost ((List.range cs.length).filter editable)
      (playableAfter timing rows) budget (playableAfter_up timing rows))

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
  let allowed := (List.range cs.length).filter editable
  simp only [repairHeld]
  cases e : compile m cs with
  | error =>
    refine ⟨rfl,?_⟩
    rw [ne_eq,diagnostics_empty_iff,e]
    simp [Except.toOption]
  | ok rows =>
    have clean : diagnostics m cs = [] := by
      rw [diagnostics_empty_iff,e]; rfl
    let test := playableAfter timing rows
    have iff (ids) : test ids ↔ ∃ taps, planHeld m timing (removeRows cs ids) = .ok taps := by
      simp only [test,playableAfter,planHeld,removeRows,compile_withoutRows m e,
        InputCue.planHeldChecked]
      cases InputCue.planHeld timing (withoutRows rows ids 0) <;> simp [Except.mapError]
    have h := SublistCost.cheapest_spec cost allowed test budget
    simp only [SublistCost.cheapestUpward_eq]
    cases r : SublistCost.cheapest? cost allowed test budget <;> rw [r] at h
    · exact ⟨clean,fun ids sub ok => h ids sub ((iff ids).mpr ok)⟩
    · exact ⟨clean,h.1,(iff _).mp h.2.1,h.2.2.1,
        fun ids sub ok => h.2.2.2 ids sub ((iff ids).mpr ok)⟩

end Gamelib.BeatCue
