import Gamelib.Verification.Assignment.Basic
import Gamelib.Core.Threshold
import Gamelib.Interaction.TapPlan.Spaced

namespace Gamelib.InputCue

variable {K : Type} [DecidableEq K]

variable (timing : K → Timing)

private def extendRest : InputCue K → InputCue K
  | .press p => .press p
  | .rest k s =>
    .rest k ⟨s.first - (timing k).hold,s.last,Nat.le_trans (Nat.sub_le ..) s.ordered⟩

omit [DecidableEq K] in
private theorem matches_extended (cs : List (InputCue K)) (xs : Timeline Nat K) :
    Matches (cs.map (extendRest timing)) xs ↔ Matches cs xs := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | rest => exact ih xs
    | press => cases xs <;> simp only [List.map_cons,extendRest,Matches,ih]

omit [DecidableEq K] in
private theorem held_iff (cs : List (InputCue K)) (xs : Timeline Nat K) :
    HeldFits timing cs xs ↔ Fits (cs.map (extendRest timing)) xs ∧
      Spaced (fun k => (timing k).spacing) xs := by
  rw [HeldFits,Fits,matches_extended]
  constructor
  · rintro ⟨ok,sep,safe⟩
    refine ⟨⟨ok,?_⟩,sep⟩
    intro x m s row
    obtain ⟨c,mem,eq⟩ := List.mem_map.mp row
    cases c with
    | press => contradiction
    | rest k r =>
      simp only [extendRest,rest.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      have := safe x m r mem
      simp only [Interval.contains]
      omega
  · rintro ⟨⟨ok,safe⟩,sep⟩
    refine ⟨ok,sep,?_⟩
    intro x m s row
    have h := safe x m _ (List.mem_map_of_mem (f := extendRest timing) row)
    simp only [Interval.contains] at h
    omega

/-- Choose down times for taps held for the minimum duration on each key. -/
def planHeld (cs : List (InputCue K)) :=
  planSpaced (fun k => (timing k).spacing) (cs.map (extendRest timing))

theorem planHeld_spec (cs : List (InputCue K)) :
    match planHeld timing cs with
    | some xs => HeldFits timing cs xs
    | none => ∀ xs, ¬HeldFits timing cs xs := by
  have h := planSpaced_spec (fun k => (timing k).spacing) (cs.map (extendRest timing))
  unfold planHeld
  cases eq : planSpaced (fun k => (timing k).spacing) (cs.map (extendRest timing)) <;> rw [eq] at h
  · intro xs ok
    obtain ⟨valid,sep⟩ := (held_iff timing cs xs).mp ok
    exact h xs valid sep
  · exact (held_iff timing cs _).mpr h

theorem planHeld_iff (cs : List (InputCue K)) :
    (planHeld timing cs).isSome ↔ ∃ xs, HeldFits timing cs xs := by
  simp only [planHeld,planSpaced_iff,held_iff]

/-- Largest common minimum hold through the cap, retaining recovery and gap rules. -/
def greatestHold (cs : List (InputCue K)) (cap : Nat) : Option Nat :=
  Threshold.greatest? (fun n => (planHeld (holdAtLeast timing n) cs).isSome) cap

theorem greatestHold_spec (cs : List (InputCue K)) (cap : Nat) :
    let feasible := fun n => ∃ xs, HeldFits (holdAtLeast timing n) cs xs
    match greatestHold timing cs cap with
    | none => ∀ n, n ≤ cap → ¬feasible n
    | some n => feasible n ∧ n ≤ cap ∧ ∀ k, k ≤ cap → feasible k → k ≤ n := by
  apply Threshold.greatest_spec _ _ (fun n => planHeld_iff (holdAtLeast timing n) cs)
  rintro a b ⟨xs,ok⟩ le
  refine ⟨xs,ok.relax ?_ ?_⟩
  · intro k
    simp only [holdAtLeast]
    omega
  · intro k
    simp only [holdAtLeast,Timing.spacing]
    omega

theorem planHeld_fits {timing : K → Timing} {cs : List (InputCue K)} {xs : Timeline Nat K}
    (ok : planHeld timing cs = some xs) : HeldFits timing cs xs := by
  have spec := planHeld_spec timing cs
  rw [ok] at spec
  exact spec

/-- On failure, return the first zero-based row whose inclusion makes
the prefix infeasible. Later rests can invalidate earlier presses. -/
def planHeldChecked (cs : List (InputCue K)) : Except Nat (Timeline Nat K) :=
  match planHeld timing cs with
  | some xs => .ok xs
  | none => .error (Threshold.least
      (fun i => (planHeld timing (cs.take (i+1))).isNone) (cs.length-1))

theorem planHeldChecked_spec (cs : List (InputCue K)) :
    match planHeldChecked timing cs with
    | .ok xs => HeldFits timing cs xs
    | .error i => i < cs.length ∧
        ∀ n, (∃ ys, HeldFits timing (cs.take n) ys) ↔ n ≤ i := by
  unfold planHeldChecked
  cases h : planHeld timing cs with
  | some xs => exact planHeld_fits h
  | none =>
    let possible := fun n => ∃ ys, HeldFits timing (cs.take n) ys
    have empty : possible 0 := ⟨[],by simp [HeldFits,Matches,Spaced]⟩
    have down {a b : Nat} (le : a ≤ b) (ok : possible b) : possible a := by
      obtain ⟨xs,fit⟩ := ok
      obtain ⟨ys,_,valid⟩ := fit.sublist (List.take_sublist a _)
      rw [List.take_take,Nat.min_eq_left le] at valid
      exact ⟨ys,valid⟩
    have fail : ¬possible cs.length := by
      simp only [possible,List.take_length,← planHeld_iff,h]
      simp
    have pos : 0 < cs.length := Nat.pos_of_ne_zero (fun e => fail (e.symm ▸ empty))
    have bound : ¬possible (cs.length-1+1) := by rwa [Nat.sub_add_cancel pos]
    let test := fun i => (planHeld timing (cs.take (i+1))).isNone
    have check (i) : test i ↔ ¬possible (i+1) := by
      simp [test,possible,← planHeld_iff]
    have spec := Threshold.least_spec test (fun i => ¬possible (i+1)) check
      (fun bad le ok => bad (down (Nat.succ_le_succ le) ok)) _ bound
    let i := Threshold.least test (cs.length-1)
    refine ⟨Nat.lt_of_le_of_lt (spec.2 _ bound) (by omega),fun n => ?_⟩
    change possible n ↔ n ≤ i
    constructor
    · intro ok
      exact Nat.le_of_not_gt (fun gt => spec.1 (down gt ok))
    · intro le
      cases n with
      | zero => exact empty
      | succ k =>
        apply Classical.byContradiction
        intro bad
        exact (Nat.not_lt_of_ge (spec.2 k bad)) le

omit [DecidableEq K] in
private theorem take_rows (cs : List (InputCue K)) (i : Nat) (bound : i ≤ cs.length) :
    (List.range i).filterMap (fun j => cs[j]?) = cs.take i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ,List.filterMap_append,ih (by omega),
      List.take_succ_eq_append_getElem bound]
    simp [List.getElem?_eq_getElem bound]

/-- Isolate a failing subsequence of the first unplayable prefix. The result
lists original row indices in increasing order, ending at the blocking row. -/
def heldConflict? (cs : List (InputCue K)) : Option (List Nat) :=
  match planHeldChecked timing cs with
  | .ok _ => none
  | .error i =>
    let rows := cs.toArray
    some (Assignment.isolate (fun ids =>
      (planHeld timing (ids.filterMap fun j => rows[j]?)).isSome) (List.range (i+1)))

theorem heldConflict_spec (cs : List (InputCue K)) :
    let playable := fun ids : List Nat =>
      ∃ xs, HeldFits timing (ids.filterMap fun j => cs[j]?) xs
    match heldConflict? timing cs with
    | none => ∃ xs, HeldFits timing cs xs
    | some ids =>
      (∃ i pre, planHeldChecked timing cs = .error i ∧ ids = pre ++ [i] ∧
        pre.Sublist (List.range i)) ∧
      ¬ playable ids ∧ ∀ ys, ys.Sublist ids → ys.length < ids.length → playable ys := by
  let playable := fun ids : List Nat =>
    ∃ xs, HeldFits timing (ids.filterMap fun j => cs[j]?) xs
  have down {xs ys : List Nat} (sub : ys.Sublist xs) (ok : playable xs) : playable ys := by
    obtain ⟨taps,fit⟩ := ok
    obtain ⟨zs,_,works⟩ := fit.sublist (sub.filterMap _)
    exact ⟨zs,works⟩
  have spec := planHeldChecked_spec timing cs
  simp only [heldConflict?,List.getElem?_toArray]
  cases e : planHeldChecked timing cs <;> rw [e] at spec
  · rename_i i
    obtain ⟨bound,exactPrefix⟩ := spec
    have fail : ¬ playable (List.range (i+1)) := by
      simp only [playable,take_rows cs (i+1) bound,exactPrefix]
      omega
    have pass : playable (List.range i) := by
      simp only [playable,take_rows cs i (by omega),exactPrefix,Nat.le_refl]
    let check := fun ids : List Nat =>
      (planHeld timing (ids.filterMap fun j => cs[j]?)).isSome
    obtain ⟨sub,bad,minimal⟩ := Assignment.isolate_spec check playable
      (fun _ => planHeld_iff ..) down _ fail
    refine ⟨?_,bad,minimal⟩
    rw [List.range_succ] at sub
    obtain ⟨pre,last,eq,earlier,tail⟩ := List.sublist_append_iff.mp sub
    rw [← List.range_succ] at eq
    rcases List.sublist_cons_iff.mp tail with empty | ⟨rest,rfl,sub⟩
    · simp at empty
      subst last
      rw [List.append_nil] at eq
      exact (bad (down (eq.symm ▸ earlier) pass)).elim
    · simp at sub
      subst rest
      exact ⟨i,pre,rfl,eq,earlier⟩
  · exact ⟨_,spec⟩

omit [DecidableEq K] in
private theorem erase_rows (cs : List (InputCue K)) (i n : Nat) (h : i < n)
    (bound : n ≤ cs.length) :
    ((List.range n).filter (· != i)).filterMap (fun j => cs[j]?) = (cs.take n).eraseIdx i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.filterMap_append,
      List.take_succ_eq_append_getElem bound]
    by_cases eq : i = n
    · subst i
      rw [List.eraseIdx_append_of_length_le (by simp; omega)]
      have same : (List.range n).filter (· != n) = List.range n := by
        apply List.filter_eq_self.mpr
        intro j m
        simp [Nat.ne_of_lt (List.mem_range.mp m)]
      rw [same,take_rows _ _ (by omega)]
      simp [Nat.min_eq_left (show n ≤ cs.length by omega)]
    · rw [List.eraseIdx_append_of_lt_length (by simp; omega),ih (by omega) (by omega)]
      simp [Ne.symm eq,List.getElem?_eq_getElem bound]

/-- For an unplayable chart, list every single row whose removal allows
a full plan. Return none if the original chart is already playable. -/
def heldRepairs? (cs : List (InputCue K)) : Option (List Nat) :=
  (heldConflict? timing cs).map fun ids =>
    ids.filter fun i => (planHeld timing (cs.eraseIdx i)).isSome

theorem heldRepairs_spec (cs : List (InputCue K)) :
    match heldRepairs? timing cs with
    | none => ∃ xs, HeldFits timing cs xs
    | some ids => (¬∃ xs, HeldFits timing cs xs) ∧ ids.Sublist (List.range cs.length) ∧
        ∀ i, i ∈ ids ↔ i < cs.length ∧ ∃ xs, HeldFits timing (cs.eraseIdx i) xs := by
  have core := heldConflict_spec timing cs
  unfold heldRepairs?
  cases e : heldConflict? timing cs <;> rw [e] at core
  · exact core
  rename_i ids
  obtain ⟨⟨last,pre,blocked,rfl,sub⟩,bad,_⟩ := core
  have failure := planHeldChecked_spec timing cs
  rw [blocked] at failure
  obtain ⟨lt,prefixes⟩ := failure
  have ordered : (pre ++ [last]).Sublist (List.range cs.length) := by
    apply List.Sublist.trans _ (List.range_sublist.mpr (show last+1 ≤ cs.length from lt))
    rw [List.range_succ]
    exact sub.append_right _
  refine ⟨?_,List.filter_sublist.trans ordered,fun i => ?_⟩
  · have := prefixes cs.length
    rw [List.take_length] at this
    exact fun fit => Nat.not_le_of_gt lt (this.mp fit)
  · simp only [List.mem_filter,planHeld_iff]
    constructor
    · exact fun ⟨m,fit⟩ => ⟨List.mem_range.mp (ordered.subset m),fit⟩
    · rintro ⟨bound,xs,fit⟩
      refine ⟨?_,xs,fit⟩
      apply Classical.byContradiction
      intro absent
      have keep : (pre ++ [last]).filter (· != i) = pre ++ [last] := by
        apply List.filter_eq_self.mpr
        intro j m
        exact bne_iff_ne.mpr (fun eq => absent (eq ▸ m))
      have part := (ordered.filter (· != i)).filterMap (fun j => cs[j]?)
      rw [keep,erase_rows cs i cs.length bound (Nat.le_refl _),List.take_length] at part
      obtain ⟨ys,_,ok⟩ := fit.sublist part
      exact bad ⟨ys,ok⟩

end Gamelib.InputCue
