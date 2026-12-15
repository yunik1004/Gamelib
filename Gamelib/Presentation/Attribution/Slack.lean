import Gamelib.Core.Threshold
import Gamelib.Presentation.Attribution.Adjustment

namespace Gamelib.CuePlan
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

private theorem Offset.allows_mono (o : Offset) {e l e' l' : Nat} (he : e ≤ e') (hl : l ≤ l')
    (a b ta tb : Nat) (h : (o.extend e l).allows a b ta tb) :
    (o.extend e' l').allows a b ta tb := by
  by_cases f : (a == o.source && b == o.target) <;>
    by_cases g : (b == o.source && a == o.target) <;>
    simp only [allows,extend,Interval.contains,f,g,↓reduceIte] at h ⊢ <;>
    first | rfl | (apply decide_eq_true; have := of_decide_eq_true h; omega)

private theorem canSync_extend {R : Type} {trace : Timeline Nat (Cue E C I)} {items : List R}
    (base : R → Offset) (e l e' l' : R → Nat)
    (ok : plan.CanSync trace (items.map fun r => (base r).extend (e r) (l r)))
    (le : ∀ r ∈ items, e r ≤ e' r ∧ l r ≤ l' r) :
    plan.CanSync trace (items.map fun r => (base r).extend (e' r) (l' r)) := by
  obtain ⟨owners,ok⟩ := ok
  simp only [Matching.acceptsPairs,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨owners,Bool.and_eq_true_iff.mpr ⟨ok.1,decide_eq_true (ok.2.imp ?_)⟩⟩
  intro a b yes
  unfold offsetCheck at yes ⊢
  dsimp only at yes ⊢
  split at yes <;> simp_all only [List.all_eq_true,List.mem_map,Bool.false_eq_true]
  rintro _ ⟨o,m,rfl⟩
  exact (base o).allows_mono (le o m).1 (le o m).2 _ _ _ _ (yes _ ⟨o,m,rfl⟩)

theorem canSync_widen {trace : Timeline Nat (Cue E C I)} {offsets : List Offset}
    {n k : Nat} (ok : plan.CanSync trace (offsets.map (Offset.widen n))) (le : n ≤ k) :
    plan.CanSync trace (offsets.map (Offset.widen k)) :=
  plan.canSync_extend (items := offsets) id (fun _ => n) (fun _ => n)
    (fun _ => k) (fun _ => k) ok (fun _ _ => ⟨le,le⟩)

private def largest (values : List Nat) := values.max?.getD 0

private theorem le_largest {x : Nat} {values : List Nat} (mem : x ∈ values) :
    x ≤ largest values := by
  unfold largest
  cases eq : values.max? with
  | none => rw [List.max?_eq_none_iff.mp eq] at mem; contradiction
  | some v => exact (List.max?_eq_some_iff.mp eq).2 _ mem

private def radius (o : Offset) := max o.lag.first.natAbs o.lag.last.natAbs

private def ceiling (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :=
  largest (trace.map Timed.atTime) + largest (offsets.map radius)

private theorem ceiling_suffices {trace : Timeline Nat (Cue E C I)} (offsets : List Offset)
    (ok : plan.CanSync trace []) :
    plan.CanSync trace (offsets.map (Offset.widen (ceiling trace offsets))) := by
  obtain ⟨owners,accepted⟩ := (plan.canSync_nil trace).mp ok
  have len : owners.length = trace.length := by
    simpa [matching] using Matching.eligible_length
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
  refine ⟨owners,Bool.and_eq_true_iff.mpr ⟨accepted,decide_eq_true ?_⟩⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj _
  have li : i < trace.length := by simpa [len] using hi
  have lj : j < trace.length := by simpa [len] using hj
  have ti := le_largest (List.mem_map_of_mem (f := Timed.atTime) (List.getElem_mem li))
  have tj := le_largest (List.mem_map_of_mem (f := Timed.atTime) (List.getElem_mem lj))
  simp [offsetCheck,List.getElem_zipIdx,li,lj]
  intro o m
  have bound := le_largest (List.mem_map_of_mem (f := radius) m)
  change max o.lag.first.natAbs o.lag.last.natAbs ≤ largest (offsets.map radius) at bound
  by_cases f : (owners[i] == o.source && owners[j] == o.target) <;>
    by_cases g : (owners[j] == o.source && owners[i] == o.target) <;>
    simp only [Offset.allows,Offset.widen,Offset.extend,Interval.contains,ceiling,f,g,↓reduceIte] <;>
    first | rfl | (apply decide_eq_true; omega)

private def findSlack (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) (expand : Nat → List Offset) (limit : Nat) : Option (Nat × List Nat) :=
  if (plan.assignmentIssues through trace).isEmpty && offsets.all (Offset.valid plan.rules.length) then
    let m := plan.matching trace
    Threshold.findWith? (fun n => m.solvePairs (offsetCheck trace (expand n))) limit
  else none

private theorem findSlack_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) (expand : Nat → List Offset) (limit : Nat)
    (preserve : ∀ n, (∀ o ∈ offsets, o.valid plan.rules.length) →
      ∀ o ∈ expand n, o.valid plan.rules.length)
    (mono : ∀ {n k}, plan.CanSync trace (expand n) → n ≤ k → plan.CanSync trace (expand k)) :
    let valid := plan.assignmentIssues through trace = [] ∧ ∀ o ∈ offsets, o.valid plan.rules.length
    match plan.findSlack through trace offsets expand limit with
    | none => ¬ (valid ∧ plan.CanSync trace (expand limit))
    | some (n,owners) => valid ∧ plan.synchronize through trace (expand n) = .assigned owners ∧
        ∀ k, plan.CanSync trace (expand k) ↔ n ≤ k := by
  unfold findSlack
  by_cases ok : ((plan.assignmentIssues through trace).isEmpty &&
      offsets.all (Offset.valid plan.rules.length)) = true
  · rw [ite_eq_left ok]
    simp only [Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true] at ok
    let run := fun n => (plan.matching trace).solvePairs (offsetCheck trace (expand n))
    have check (n : Nat) : (run n).isSome ↔ plan.CanSync trace (expand n) :=
      (plan.matching trace).solvePairs_iff _
    have spec := Threshold.findWith_spec _ run check mono limit
    dsimp only
    cases h : Threshold.findWith? run limit with
    | none =>
      rw [h] at spec
      exact fun v => spec _ (Nat.le_refl _) v.2
    | some pair =>
      obtain ⟨n,owners⟩ := pair
      rw [h] at spec
      refine ⟨ok,?_,fun k => ⟨spec.2.2.2 k,fun le => mono spec.2.1 le⟩⟩
      have valid : (expand n).zipIdx.find? (fun (o,_) => !o.valid plan.rules.length) = none := by
        apply List.find?_eq_none.mpr
        rintro ⟨o,i⟩ mem
        have good := preserve n ok.2 o (List.mem_iff_getElem?.mpr
          ⟨i,List.mem_zipIdx_iff_getElem?.mp mem⟩)
        simp [good]
      have hit : (plan.matching trace).solvePairs (offsetCheck trace (expand n)) = some owners :=
        spec.1
      simp [synchronize,ok.1,valid,hit]
  · rw [ite_eq_right ok]
    simp only [Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true] at ok
    exact fun v => ok v.1

/-- Return the least uniform allowance and the rule index for each recorded cue. -/
def assignAtMinimumSlack (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :
    Option (Nat × List Nat) :=
  plan.findSlack through trace offsets (fun n => offsets.map (Offset.widen n)) (ceiling trace offsets)

theorem assignAtMinimumSlack_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) :
    let valid := plan.assignmentIssues through trace = [] ∧ ∀ o ∈ offsets, o.valid plan.rules.length
    match plan.assignAtMinimumSlack through trace offsets with
    | none => ¬ (valid ∧ plan.CanSync trace [])
    | some (n,owners) => valid ∧
        plan.synchronize through trace (offsets.map (Offset.widen n)) = .assigned owners ∧
        ∀ k, plan.CanSync trace (offsets.map (Offset.widen k)) ↔ n ≤ k := by
  have spec := plan.findSlack_spec through trace offsets (fun n => offsets.map (Offset.widen n))
    (ceiling trace offsets) (fun _ valid => by simp only [List.forall_mem_map] at valid ⊢; exact valid)
    (fun ok le => plan.canSync_widen ok le)
  unfold assignAtMinimumSlack
  cases h : plan.findSlack through trace offsets _ _ with
  | none =>
    rw [h] at spec
    exact fun v => spec ⟨v.1,plan.ceiling_suffices offsets v.2⟩
  | some pair =>
    obtain ⟨_,_⟩ := pair
    rw [h] at spec
    exact spec

/-- The least uniform allowance on relative timings. Absolute response windows,
recording checks and owner counts stay fixed. -/
def minimumSlack (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset) :
    Option Nat :=
  (plan.assignAtMinimumSlack through trace offsets).map Prod.fst

theorem minimumSlack_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (offsets : List Offset) :
    let valid := plan.assignmentIssues through trace = [] ∧ ∀ o ∈ offsets, o.valid plan.rules.length
    match plan.minimumSlack through trace offsets with
    | none => ¬ (valid ∧ plan.CanSync trace [])
    | some n => valid ∧ ∀ k, plan.CanSync trace (offsets.map (Offset.widen k)) ↔ n ≤ k := by
  have spec := plan.assignAtMinimumSlack_spec through trace offsets
  unfold minimumSlack
  cases h : plan.assignAtMinimumSlack through trace offsets with
  | none => rw [h] at spec; exact spec
  | some pair =>
    obtain ⟨_,_⟩ := pair
    rw [h] at spec
    exact ⟨spec.1,spec.2.2⟩

private def maxBudget (bs : List OffsetBudget) := largest (bs.map fun b => max b.early b.late)

private theorem apply_maxBudget (bs : List OffsetBudget) :
    bs.map (OffsetBudget.apply (maxBudget bs)) = bs.map OffsetBudget.full := by
  apply List.map_congr_left
  intro b m
  have top : max b.early b.late ≤ maxBudget bs :=
    le_largest (List.mem_map_of_mem (f := fun b => max b.early b.late) m)
  simp only [OffsetBudget.apply,OffsetBudget.full,Nat.min_eq_right (show b.early ≤ maxBudget bs by omega),
    Nat.min_eq_right (show b.late ≤ maxBudget bs by omega)]

/-- Return the least feasible allowance and owners under separate endpoint limits. -/
def assignAtMinimumSlackWithin (through : Nat) (trace : Timeline Nat (Cue E C I))
    (bs : List OffsetBudget) : Option (Nat × List Nat) :=
  plan.findSlack through trace (bs.map OffsetBudget.offset) (fun n => bs.map (OffsetBudget.apply n))
    (maxBudget bs)

theorem assignAtMinimumSlackWithin_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (bs : List OffsetBudget) :
    let valid := plan.assignmentIssues through trace = [] ∧ ∀ b ∈ bs, b.offset.valid plan.rules.length
    match plan.assignAtMinimumSlackWithin through trace bs with
    | none => ¬ (valid ∧ plan.CanSync trace (bs.map OffsetBudget.full))
    | some (n,owners) => valid ∧
        plan.synchronize through trace (bs.map (OffsetBudget.apply n)) = .assigned owners ∧
        ∀ k, plan.CanSync trace (bs.map (OffsetBudget.apply k)) ↔ n ≤ k := by
  have spec := plan.findSlack_spec through trace (bs.map OffsetBudget.offset)
    (fun n => bs.map (OffsetBudget.apply n)) (maxBudget bs)
    (fun _ valid => by simp only [List.forall_mem_map] at valid ⊢; exact valid) (by
      intro n k ok le
      exact plan.canSync_extend (items := bs) OffsetBudget.offset
        (fun b => min n b.early) (fun b => min n b.late)
        (fun b => min k b.early) (fun b => min k b.late) ok (by intros; constructor <;> omega))
  simpa [assignAtMinimumSlackWithin,apply_maxBudget] using spec

/-- Minimize the largest endpoint change while respecting every early and late limit. -/
def minimumSlackWithin (through : Nat) (trace : Timeline Nat (Cue E C I)) (bs : List OffsetBudget) :=
  (plan.assignAtMinimumSlackWithin through trace bs).map Prod.fst

theorem minimumSlackWithin_spec (through : Nat) (trace : Timeline Nat (Cue E C I))
    (bs : List OffsetBudget) :
    let valid := plan.assignmentIssues through trace = [] ∧ ∀ b ∈ bs, b.offset.valid plan.rules.length
    match plan.minimumSlackWithin through trace bs with
    | none => ¬ (valid ∧ plan.CanSync trace (bs.map OffsetBudget.full))
    | some n => valid ∧ ∀ k, plan.CanSync trace (bs.map (OffsetBudget.apply k)) ↔ n ≤ k := by
  have spec := plan.assignAtMinimumSlackWithin_spec through trace bs
  unfold minimumSlackWithin
  cases h : plan.assignAtMinimumSlackWithin through trace bs with
  | none => rw [h] at spec; exact spec
  | some pair =>
    obtain ⟨_,_⟩ := pair
    rw [h] at spec
    exact ⟨spec.1,spec.2.2⟩

/-- No other legal choice of endpoint changes can have a smaller maximum. -/
theorem minimumSlackWithin_le {through : Nat} {trace : Timeline Nat (Cue E C I)}
    {bs : List OffsetBudget} {n : Nat} (hit : plan.minimumSlackWithin through trace bs = some n)
    (early late : OffsetBudget → Nat) (k : Nat)
    (limits : ∀ b ∈ bs, early b ≤ b.early ∧ late b ≤ b.late ∧ early b ≤ k ∧ late b ≤ k)
    (works : plan.CanSync trace (bs.map fun b => b.offset.extend (early b) (late b))) : n ≤ k := by
  have spec := plan.minimumSlackWithin_spec through trace bs
  rw [hit] at spec
  apply (spec.2 k).mp
  exact plan.canSync_extend (items := bs) OffsetBudget.offset early late
    (fun b => min k b.early) (fun b => min k b.late) works (by
      intro b m
      have := limits b m
      constructor <;> omega)

/-- The selected owners still work after trimming each endpoint to its own
required change. Each change respects its budget and the optimal allowance. -/
theorem assignAtMinimumSlackWithin_required {through : Nat} {trace : Timeline Nat (Cue E C I)}
    {bs : List OffsetBudget} {n : Nat} {owners : List Nat}
    (hit : plan.assignAtMinimumSlackWithin through trace bs = some (n,owners)) :
    (plan.matching trace).acceptsPairs (offsetCheck trace
      (bs.map fun b => (b.offset.required trace owners).full)) owners ∧
    ∀ b ∈ bs, (b.offset.required trace owners).early ≤ min n b.early ∧
      (b.offset.required trace owners).late ≤ min n b.late := by
  have spec := plan.assignAtMinimumSlackWithin_spec through trace bs
  rw [hit] at spec
  have sync := plan.synchronize_spec through trace (bs.map (OffsetBudget.apply n))
  rw [spec.2.1,SyncSpec] at sync
  have ok := sync.2.2
  have valid : ∀ b ∈ bs, b.offset.source ≠ b.offset.target := by
    intro b hb
    have h := spec.1.2 b hb
    simp [Offset.valid] at h
    exact h.2
  have iff := plan.accepts_extensions_iff trace owners (Bool.and_eq_true_iff.mp ok).1
    bs OffsetBudget.offset
  refine ⟨?_,(iff (fun b => min n b.early) (fun b => min n b.late) valid).mp ok⟩
  exact (iff (fun b => (b.offset.required trace owners).early)
    (fun b => (b.offset.required trace owners).late) valid).mpr
      (fun _ _ => ⟨Nat.le_refl _,Nat.le_refl _⟩)

end Gamelib.CuePlan
