import Gamelib.Verification.Inspection.Placement

/-! Diagnose infeasible marker placement with at most two source indices. -/

namespace Gamelib.MarkerFacts

/-- A minimal obstruction on the target grid. Indices refer to the original
constraint list, starting at zero. -/
inductive PlacementConflict where
  | emptyClip
  | single (index : Nat)
  | pair (later earlier : Nat)
  deriving DecidableEq, Repr

variable {F : Type} (cs : List LagConstraint) (b : MarkerFacts F)

-- Only called after the joint scan has ruled out all source errors.
private def ticksFor (b : MarkerFacts F) (c : LagConstraint) : Option (Interval Nat) :=
  (commonTicks [c] b).toOption.join

private abbrev Row := Option (Interval Nat) × Nat
private def start (x : Row) := (x.1.map (·.first)).getD 0
private def finish (x : Row) := (x.1.map (·.last)).getD 0

private def diagnose (rows : List Row) : Option PlacementConflict := do
  if let some x := rows.find? (fun x => x.1.isNone) then return .single x.2
  let t ← (rows.map start).max?
  let x ← rows.find? (fun x => start x == t)
  let y ← rows.find? (fun y => finish y < t)
  return .pair x.2 y.2

/-- Return no conflict for a feasible placement. Source errors take priority,
then an empty clip, then the first constraint with no valid tick. Otherwise
report the first constraint with the latest start and the first whose last
tick precedes that start. Both constraints work individually. The diagnostic
pass takes linear time in the constraint count, independent of clip length. -/
def placementConflict (cs : List LagConstraint) (b : MarkerFacts F) :
    Except (Nat × Issue) (Option PlacementConflict) :=
  match commonTicks cs b with
  | .error e => .error e
  | .ok (some _) => .ok none
  | .ok none => .ok (if b.duration = 0 then some .emptyClip
      else diagnose (cs.map (ticksFor b)).zipIdx)


/-- An empty target needs no source witness. A single source excludes every
tick of a nonempty clip. For a pair, each constraint permits at least one tick,
and every tick for the first follows every tick for the second. -/
def PlacementConflict.Valid (problem : PlacementConflict) (cs : List LagConstraint)
    (b : MarkerFacts F) : Prop :=
  match problem with
  | .emptyClip => b.duration = 0
  | .single i => 0 < b.duration ∧ ∃ c, cs[i]? = some c ∧ ∀ n, ¬ JointlyFeasible [c] b n
  | .pair i j => i ≠ j ∧ ∃ c d, cs[i]? = some c ∧ cs[j]? = some d ∧
      (∃ n, JointlyFeasible [c] b n) ∧ (∃ m, JointlyFeasible [d] b m) ∧
      ∀ n m, JointlyFeasible [c] b n → JointlyFeasible [d] b m → m < n

private theorem row_spec (ok : Resolved cs) (x : Row)
    (hx : x ∈ (cs.map (ticksFor b)).zipIdx) :
    ∃ c, cs[x.2]? = some c ∧ ∀ n, JointlyFeasible [c] b n ↔
      x.1.isSome = true ∧ start x ≤ n ∧ n ≤ finish x := by
  rw [List.mem_zipIdx_iff_getElem?,List.getElem?_map,Option.map_eq_some_iff] at hx
  obtain ⟨c,hc,he⟩ := hx
  refine ⟨c,hc,?_⟩
  have good := ok c (List.mem_iff_getElem?.mpr ⟨_,hc⟩)
  have spec := commonTicks_spec [c] b
  unfold ticksFor at he
  cases h : commonTicks [c] b with
  | error e =>
    obtain ⟨i,e⟩ := e
    rw [h] at spec
    obtain ⟨pre,d,post,eq,_,_,bad⟩ := spec
    have hd : d ∈ [c] := by rw [eq]; simp
    simp only [List.mem_singleton] at hd
    subst d
    simp [bad,Except.toOption] at good
  | ok out =>
    rw [h] at spec he
    cases out with
    | none => simp [start,finish,← he,Except.toOption,spec.2]
    | some r => simp [start,finish,← he,Except.toOption,← spec.2,Interval.contains]

private theorem row_mem (c : LagConstraint) (hc : c ∈ cs) :
    ∃ x ∈ (cs.map (ticksFor b)).zipIdx, cs[x.2]? = some c := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hc
  exact ⟨(ticksFor b c,i),List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]),hi⟩

private theorem diagnose_spec (ok : Resolved cs) (pos : 0 < b.duration)
    (impossible : ∀ n, ¬ JointlyFeasible cs b n) :
    ∃ p, diagnose (cs.map (ticksFor b)).zipIdx = some p ∧ p.Valid cs b := by
  let rows := (cs.map (ticksFor b)).zipIdx
  change ∃ p, diagnose rows = some p ∧ _
  cases single : rows.find? (fun x => x.1.isNone) with
  | some x =>
    obtain ⟨c,hc,spec⟩ := row_spec cs b ok x (List.mem_of_find?_eq_some single)
    have empty := List.find?_some single
    refine ⟨.single x.2,by simp [diagnose,single],pos,c,hc,?_⟩
    have hx := Option.isNone_iff_eq_none.mp empty
    intro n
    simp [spec,hx]
  | none =>
    have present (x : Row) (hx : x ∈ rows) : x.1.isSome = true := by
      exact Option.isSome_iff_ne_none.mpr (by simpa using List.find?_eq_none.mp single x hx)
    have gap (t : Nat) (lower : ∀ x ∈ rows, start x ≤ t) (valid : t < b.duration) :
        ∃ y ∈ rows, finish y < t := by
      apply Classical.byContradiction
      intro no
      apply impossible t
      refine ⟨valid,fun c hc => ?_⟩
      obtain ⟨x,hx,hi⟩ := row_mem cs b c hc
      obtain ⟨d,hd,spec⟩ := row_spec cs b ok x hx
      rw [hi] at hd
      cases hd
      have last : t ≤ finish x := Nat.le_of_not_gt fun h => no ⟨x,hx,h⟩
      exact ((spec t).mpr ⟨present x hx,lower x hx,last⟩).2 c (by simp)
    cases hm : (rows.map start).max? with
    | none =>
      have nil := List.map_eq_nil_iff.mp (List.max?_eq_none_iff.mp hm)
      obtain ⟨x,hx,_⟩ := gap 0 (by simp [nil]) pos
      simp [nil] at hx
    | some t =>
      obtain ⟨mem,le⟩ := List.max?_eq_some_iff.mp hm
      obtain ⟨z,hz,hzt⟩ := List.mem_map.mp mem
      have found := (List.find?_isSome (xs := rows) (p := fun x => start x == t)).mpr ⟨z,hz,by simp [hzt]⟩
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp found
      have mx := List.mem_of_find?_eq_some hx
      have xt : start x = t := by simpa using List.find?_some hx
      obtain ⟨c,hc,sx⟩ := row_spec cs b ok x mx
      have ordered (v : Row) (hv : v ∈ rows) : start v ≤ finish v := by
        have isSome := present v hv
        obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp isSome
        simp [start,finish,hr,r.ordered]
      have fit := (sx (start x)).mpr ⟨present x mx,Nat.le_refl _,ordered x mx⟩
      obtain ⟨w,hw,lt⟩ := gap t (fun v hv => le _ (List.mem_map_of_mem hv)) (xt ▸ fit.1)
      have foundY := (List.find?_isSome (xs := rows) (p := fun v => decide (finish v < t))).mpr
        ⟨w,hw,by simp [lt]⟩
      obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp foundY
      have my := List.mem_of_find?_eq_some hy
      have yt : finish y < t := by simpa using List.find?_some hy
      obtain ⟨d,hd,sy⟩ := row_spec cs b ok y my
      have earlier := (sy (start y)).mpr ⟨present y my,Nat.le_refl _,ordered y my⟩
      have apart (n m : Nat) (hn : JointlyFeasible [c] b n) (hm : JointlyFeasible [d] b m) :
          m < n := by
        have := (sx n).mp hn
        have := (sy m).mp hm
        omega
      refine ⟨.pair x.2 y.2,by simp [diagnose,single,hm,hx,hy],?_,c,d,hc,hd,
        ⟨_,fit⟩,⟨_,earlier⟩,apart⟩
      intro eq
      rw [eq,hd] at hc
      cases hc
      exact Nat.lt_irrefl _ (apart _ _ fit fit)

/-- A successful query either certifies that a joint placement exists or
identifies a minimal obstruction and certifies infeasibility. Lookup errors
identify the first invalid source, even if earlier constraints conflict. -/
theorem placementConflict_spec :
    match placementConflict cs b with
    | .error (i,e) => FirstIssue cs i e
    | .ok none => Resolved cs ∧ ∃ n, JointlyFeasible cs b n
    | .ok (some p) => Resolved cs ∧ (∀ n, ¬ JointlyFeasible cs b n) ∧ p.Valid cs b := by
  have spec := commonTicks_spec cs b
  unfold placementConflict
  cases h : commonTicks cs b with
  | error e => cases e; rw [h] at spec; exact spec
  | ok out =>
    rw [h] at spec
    cases out with
    | some r =>
      exact ⟨spec.1,r.first,(spec.2 _).mp ⟨Nat.le_refl _,r.ordered⟩⟩
    | none =>
      by_cases empty : b.duration = 0
      · rw [ite_eq_left empty]
        exact ⟨spec.1,spec.2,empty⟩
      obtain ⟨p,hp,valid⟩ := diagnose_spec cs b spec.1 (Nat.pos_of_ne_zero empty) spec.2
      rw [ite_eq_right empty,hp]
      exact ⟨spec.1,spec.2,valid⟩

end Gamelib.MarkerFacts
