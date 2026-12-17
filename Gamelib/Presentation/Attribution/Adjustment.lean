import Gamelib.Core.Foundation.Types
import Gamelib.Presentation.Attribution.Linked

namespace Gamelib.CuePlan
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

/-- A separate limit on each endpoint. An omitted limit fixes that endpoint. -/
structure OffsetBudget where
  offset : Offset
  early : Nat := 0
  late : Nat := 0

def OffsetBudget.apply (n : Nat) (b : OffsetBudget) :=
  b.offset.extend (min n b.early) (min n b.late)

def OffsetBudget.full (b : OffsetBudget) := b.offset.extend b.early b.late

namespace Offset
omit [DecidableEq E] [DecidableEq C] [DecidableEq I]

private def deficit (xs ys : List Nat) (lower : Int) : Nat :=
  match xs.max?, ys.min? with
  | some x, some y => (lower + x - y).toNat
  | _, _ => 0

private theorem deficit_le (xs ys : List Nat) (lower : Int) (n : Nat) :
    deficit xs ys lower ≤ n ↔ ∀ x ∈ xs, ∀ y ∈ ys, lower - n ≤ (y : Int) - x := by
  unfold deficit
  cases a : xs.max? with
  | none => simp [List.max?_eq_none_iff.mp a]
  | some x =>
    cases b : ys.min? with
    | none => simp [List.min?_eq_none_iff.mp b]
    | some y =>
      obtain ⟨hx,mx⟩ := List.max?_eq_some_iff.mp a
      obtain ⟨hy,my⟩ := List.min?_eq_some_iff.mp b
      dsimp only
      constructor
      · intro h i hi j hj
        have := mx i hi
        have := my j hj
        omega
      · intro h
        have := h x hx y hy
        omega

private def times (trace : Timeline Nat (Cue E C I)) (owners : List Nat) (rule : Nat) :=
  (owners.zipWith Prod.mk trace).filterMap fun (a,c) => if a == rule then some c.atTime else none

private theorem mem_times (trace : Timeline Nat (Cue E C I)) (owners : List Nat) (rule t : Nat)
    (len : owners.length = trace.length) :
    t ∈ times trace owners rule ↔
      ∃ i, ∃ hi : i < owners.length, owners[i] = rule ∧ (trace[i]'(by omega)).atTime = t := by
  rw [times,← List.zip_eq_zipWith,List.mem_filterMap]
  simp only [List.mem_iff_getElem,List.length_zip]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,h⟩
    exact ⟨i,by omega,by simpa [List.getElem_zip] using h⟩
  · rintro ⟨i,hi,e,rfl⟩
    exact ⟨_,⟨i,by omega,rfl⟩,by simp [List.getElem_zip,e]⟩

/-- The smallest changes to this offset for the given cue owners. An absent
source or target imposes no timing constraint. Use an owner per recorded cue. -/
def required (o : Offset) (trace : Timeline Nat (Cue E C I)) (owners : List Nat) : OffsetBudget :=
  let xs := times trace owners o.source
  let ys := times trace owners o.target
  ⟨o,deficit xs ys o.lag.first,deficit ys xs (-o.lag.last)⟩

private theorem times_subset (trace : Timeline Nat (Cue E C I)) (pre rest : List Nat)
    (rule : Nat) : times trace pre rule ⊆ times trace (pre ++ rest) rule := by
  have sub : pre.zip trace <+: (pre ++ rest).zip trace := by
    induction pre generalizing trace with
    | nil => simp
    | cons x xs ih =>
      cases trace with
      | nil => simp
      | cons c cs => simpa using ih cs
  exact (sub.filterMap _).subset

private theorem deficit_mono {xs ys xs' ys' : List Nat} (hx : xs ⊆ xs') (hy : ys ⊆ ys')
    (lower : Int) : deficit xs ys lower ≤ deficit xs' ys' lower := by
  have all := (deficit_le xs' ys' lower _).mp (Nat.le_refl _)
  exact (deficit_le ..).mpr fun x a y b => all x (hx a) y (hy b)

/-- Additional owners can introduce new constraints but cannot remove a pair
of source and target times already present in the prefix. -/
theorem required_mono (o : Offset) (trace : Timeline Nat (Cue E C I)) (pre rest : List Nat) :
    (o.required trace pre).early ≤ (o.required trace (pre ++ rest)).early ∧
    (o.required trace pre).late ≤ (o.required trace (pre ++ rest)).late :=
  ⟨deficit_mono (times_subset trace pre rest _) (times_subset trace pre rest _) _,
   deficit_mono (times_subset trace pre rest _) (times_subset trace pre rest _) _⟩

theorem required_le_iff (o : Offset) (trace : Timeline Nat (Cue E C I)) (owners : List Nat)
    (len : owners.length = trace.length) (e l : Nat) :
    (o.required trace owners).early ≤ e ∧ (o.required trace owners).late ≤ l ↔
      ∀ i j (hi : i < owners.length) (hj : j < owners.length),
        owners[i] = o.source → owners[j] = o.target →
        (o.extend e l).lag.contains
          ((trace[j]'(by omega)).atTime - (trace[i]'(by omega)).atTime : Int) := by
  simp only [required,deficit_le,mem_times trace owners _ _ len,Offset.extend,Interval.contains]
  constructor
  · rintro ⟨a,b⟩ i j hi hj s t
    have left := a _ ⟨i,hi,s,rfl⟩ _ ⟨j,hj,t,rfl⟩
    have right := b _ ⟨j,hj,t,rfl⟩ _ ⟨i,hi,s,rfl⟩
    omega
  · intro h
    constructor
    · rintro _ ⟨i,hi,s,rfl⟩ _ ⟨j,hj,t,rfl⟩
      exact (h i j hi hj s t).1
    · rintro _ ⟨j,hj,t,rfl⟩ _ ⟨i,hi,s,rfl⟩
      have := (h i j hi hj s t).2
      omega

end Offset

omit [DecidableEq E] [DecidableEq C] [DecidableEq I] in
private theorem pairs_extensions_iff {A : Type} (trace : Timeline Nat (Cue E C I))
    (owners : List Nat) (len : owners.length = trace.length)
    (items : List A) (base : A → Offset) (early late : A → Nat)
    (valid : ∀ a ∈ items, (base a).source ≠ (base a).target) :
    owners.zipIdx.Pairwise (fun x y => offsetCheck trace
      (items.map fun a => (base a).extend (early a) (late a)) x y) ↔
      ∀ a ∈ items, ((base a).required trace owners).early ≤ early a ∧
        ((base a).required trace owners).late ≤ late a := by
  simp only [List.pairwise_iff_getElem,List.length_zipIdx,List.getElem_zipIdx,Nat.zero_add,
    Offset.required_le_iff _ trace owners len]
  constructor
  · intro pairs a ha i j hi hj s t
    have different := valid a ha
    have ti : i < trace.length := by omega
    have tj : j < trace.length := by omega
    rcases Nat.lt_trichotomy i j with lt | eq | gt
    · have h := pairs i j hi hj lt
      simp [offsetCheck,ti,tj] at h
      apply of_decide_eq_true
      simpa [Offset.allows,Offset.extend,s,t] using h a ha
    · subst j; exact (different (s.symm.trans t)).elim
    · have h := pairs j i hj hi gt
      simp [offsetCheck,ti,tj] at h
      apply of_decide_eq_true
      simpa [Offset.allows,Offset.extend,s,t,different] using h a ha
  · intro works i j hi hj _
    have ti : i < trace.length := by omega
    have tj : j < trace.length := by omega
    simp [offsetCheck,ti,tj]
    intro a ha
    unfold Offset.allows
    split
    · rename_i h
      simp [Offset.extend] at h
      exact decide_eq_true (works a ha i j hi hj h.1 h.2)
    split
    · rename_i h
      simp [Offset.extend] at h
      exact decide_eq_true (works a ha j i hj hi h.1 h.2)
    · rfl

/-- For fixed owners, meeting every calculated endpoint change is necessary and
sufficient for the assignment to pass the relative timing checks. -/
theorem accepts_extensions_iff {A : Type} (trace : Timeline Nat (Cue E C I))
    (owners : List Nat) (accepted : (plan.matching trace).accepts owners)
    (items : List A) (base : A → Offset) (early late : A → Nat)
    (valid : ∀ a ∈ items, (base a).source ≠ (base a).target) :
    (plan.matching trace).acceptsPairs (offsetCheck trace
      (items.map fun a => (base a).extend (early a) (late a))) owners ↔
      ∀ a ∈ items, ((base a).required trace owners).early ≤ early a ∧
        ((base a).required trace owners).late ≤ late a := by
  have len : owners.length = trace.length := by
    simpa [matching] using Matching.eligible_length
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
  simp only [Matching.acceptsPairs,accepted,Bool.true_and,decide_eq_true_eq]
  exact pairs_extensions_iff trace owners len items base early late valid

/-- Relative timing for a fixed assignment of partially labeled outputs. -/
theorem explain_extensions_iff {A : Type} {through : Nat}
    {trace : Timeline Nat (Cue (Option E) C I)} {xs : List (E × Nat)}
    (accepted : plan.Explains through trace xs)
    (items : List A) (base : A → Offset) (early late : A → Nat)
    (valid : ∀ a ∈ items, (base a).valid plan.rules.length) :
    plan.ExplainsWith through trace (items.map fun a => (base a).extend (early a) (late a)) xs ↔
      ∀ a ∈ items, ((base a).required trace (xs.map Prod.snd)).early ≤ early a ∧
        ((base a).required trace (xs.map Prod.snd)).late ≤ late a := by
  cases items with
  | nil => simp [explainsWith_nil,accepted]
  | cons a rest =>
    have len : (xs.map Prod.snd).length = trace.length := by simp [accepted.2.1.length_eq]
    have different : ∀ b ∈ a :: rest, (base b).source ≠ (base b).target := by
      intro b mem
      have ok := valid b mem
      simp [Offset.valid] at ok
      exact ok.2
    rw [ExplainsWith,List.forall_mem_map]
    exact ⟨fun h => (pairs_extensions_iff trace _ len _ base early late different).mp h.2.2,
      fun h => ⟨accepted,valid,(pairs_extensions_iff trace _ len _ base early late different).mpr h⟩⟩

/-- One change per original offset. Keep zero changes and duplicate offsets. -/
def causeAdjustments (trace : Timeline Nat (Cue (Option E) C I))
    (offsets : List Offset) (xs : List (E × Nat)) :=
  let owners := xs.map Prod.snd
  offsets.map fun o => o.required trace owners

theorem explains_adjusted {through : Nat} {trace : Timeline Nat (Cue (Option E) C I)}
    {xs : List (E × Nat)} (accepted : plan.Explains through trace xs) (offsets : List Offset)
    (valid : ∀ o ∈ offsets, o.valid plan.rules.length) :
    plan.ExplainsWith through trace ((causeAdjustments trace offsets xs).map OffsetBudget.full) xs := by
  simp only [causeAdjustments,List.map_map,Function.comp_def]
  exact (plan.explain_extensions_iff accepted offsets id
    (fun o => (o.required trace (xs.map Prod.snd)).early)
    (fun o => (o.required trace (xs.map Prod.snd)).late) valid).mpr
      (fun _ _ => ⟨Nat.le_refl _,Nat.le_refl _⟩)

/-- Extend one offset while keeping the other constraints and the assignment fixed. -/
theorem accepts_extension_iff (trace : Timeline Nat (Cue E C I)) (owners : List Nat)
    (rest : List Offset)
    (ok : (plan.matching trace).acceptsPairs (offsetCheck trace rest) owners)
    (o : Offset) (different : o.source ≠ o.target) (early late : Nat) :
    (plan.matching trace).acceptsPairs (offsetCheck trace (o.extend early late :: rest)) owners ↔
      (o.required trace owners).early ≤ early ∧ (o.required trace owners).late ≤ late := by
  have base := (Bool.and_eq_true_iff.mp ok).1
  have one := plan.accepts_extensions_iff trace owners base [o] id
    (fun _ => early) (fun _ => late) (by simpa)
  simp only [List.map_cons,List.map_nil,id_eq,List.forall_mem_singleton] at one
  rw [← one]
  simp only [Matching.acceptsPairs,base,Bool.true_and,decide_eq_true_eq,
    List.pairwise_iff_getElem] at ok ⊢
  constructor
  · intro h i j hi hj lt
    have pair := h i j hi hj lt
    unfold offsetCheck at pair ⊢
    dsimp only at pair ⊢
    split at pair <;> simp_all only [List.all_cons,List.all_nil,Bool.and_true,
      Bool.and_eq_true,Bool.false_eq_true]
  · intro h i j hi hj lt
    have pair := h i j hi hj lt
    have other := ok i j hi hj lt
    unfold offsetCheck at pair other ⊢
    dsimp only at pair other ⊢
    split at pair <;> simp_all only [List.all_cons,List.all_nil,Bool.and_true,
      Bool.false_eq_true]

end Gamelib.CuePlan
