import Gamelib.Core.History
import Gamelib.Logic.Decision

namespace Gamelib

/-- A natural-number range includes its lower bound. A missing stop means no upper bound. -/
structure Band (Output : Type) where
  label : String
  first : Nat
  stop : Option Nat
  output : Output

namespace Band
variable {O : Type} (rows : List (Band O))

def accepts (row : Band O) (n : Nat) : Bool :=
  row.first ≤ n && !(row.stop.any (· ≤ n))

section Intersection
variable {A : Type} (base : Band O) (limits : List (Band A))

/-- Restrict the base range while retaining its label and output. -/
def intersect (limit : Band A) : Band O :=
  {base with first := max base.first limit.first
             stop := match base.stop, limit.stop with
               | some a, some b => some (min a b)
               | none, b => b
               | a, none => a}

theorem intersect_accepts (limit : Band A) (n : Nat) :
    (base.intersect limit).accepts n ↔ base.accepts n ∧ limit.accepts n := by
  cases h : base.stop <;> cases k : limit.stop <;>
    simp [intersect,accepts,h,k] <;> omega

theorem fold_accepts (n : Nat) :
    (limits.foldl intersect base).accepts n ↔
      base.accepts n ∧ ∀ b ∈ limits, b.accepts n := by
  induction limits generalizing base with
  | nil => simp
  | cons b bs ih => simp [ih,intersect_accepts,and_assoc]

private theorem accepts_first (n : Nat) (h : base.accepts n) : base.accepts base.first := by
  cases k : base.stop <;> simp [accepts,k] at h ⊢ <;> omega

/-- Intersect all restrictions. An empty intersection has no result. -/
def common : Option (Band O) :=
  let out := limits.foldl intersect base
  if out.accepts out.first then some out else none

theorem common_spec :
    match base.common limits with
    | none => ∀ n, ¬ (base.accepts n ∧ ∀ b ∈ limits, b.accepts n)
    | some out => out.accepts out.first ∧ out.label = base.label ∧ out.output = base.output ∧
        ∀ n, out.accepts n ↔ base.accepts n ∧ ∀ b ∈ limits, b.accepts n := by
  unfold common
  dsimp only
  by_cases pass : (limits.foldl intersect base).accepts (limits.foldl intersect base).first
  · rw [ite_eq_left pass]
    refine ⟨pass,?_,?_,base.fold_accepts limits⟩
    all_goals
      clear pass
      induction limits generalizing base with
      | nil => rfl
      | cons b bs ih => exact ih (base.intersect b)
  · rw [ite_eq_right pass]
    exact fun n h => pass (accepts_first _ n ((base.fold_accepts limits n).mpr h))

end Intersection

/-- Move an integer to the nearest accepted value, preserving it if possible. -/
def closest? (row : Band O) (target : Nat) : Option Nat :=
  if row.accepts row.first then
    some (match row.stop with
      | none => max row.first target
      | some stop => max row.first (min target (stop - 1)))
  else none

theorem closest?_spec (row : Band O) (target : Nat) :
    match row.closest? target with
    | none => ∀ n, ¬ row.accepts n
    | some n => row.accepts n ∧ ∀ m, row.accepts m → m ≠ n →
        (n - target) + (target - n) < (m - target) + (target - m) := by
  unfold closest?
  by_cases pass : row.accepts row.first
  · rw [ite_eq_left pass]
    cases e : row.stop <;> simp [accepts,e] at pass ⊢ <;> constructor <;> intros <;> omega
  · rw [ite_eq_right pass]
    exact fun n h => pass (row.accepts_first n h)

/-- Find two rows with no shared input. A row with an empty range can
conflict with itself. Ties follow the input order. -/
def conflict : Option (Band O × Band O) := do
  let n ← (rows.map Band.first).max?
  let a ← rows.find? fun r => r.first == n
  let b ← rows.find? fun r => !r.accepts n
  return (a,b)

theorem conflict_spec :
    match conflict rows with
    | none => ∃ n, ∀ row ∈ rows, row.accepts n
    | some (a,b) => a ∈ rows ∧ b ∈ rows ∧ ∀ n, ¬ (a.accepts n ∧ b.accepts n) := by
  unfold conflict
  cases h : (rows.map Band.first).max? with
  | none =>
    have nil := List.max?_eq_none_iff.mp h
    simp at nil
    subst rows
    exact ⟨0,by simp⟩
  | some n =>
    obtain ⟨m,top⟩ := List.max?_eq_some_iff.mp h
    obtain ⟨w,mw,hw⟩ := List.mem_map.mp m
    simp only [Option.bind_eq_bind,Option.bind]
    cases ha : rows.find? (fun r => r.first == n) with
    | none => exact False.elim (List.find?_eq_none.mp ha w mw (by simp [hw]))
    | some a =>
      simp only
      cases hb : rows.find? (fun r => !r.accepts n) with
      | none =>
        refine ⟨n,fun r hr => ?_⟩
        simpa using List.find?_eq_none.mp hb r hr
      | some b =>
        refine ⟨List.mem_of_find?_eq_some ha,List.mem_of_find?_eq_some hb,fun k both => ?_⟩
        have left : a.first = n := by simpa using List.find?_some ha
        have start := top b.first (List.mem_map_of_mem (List.mem_of_find?_eq_some hb))
        have bad : ¬ b.accepts n := by simpa using List.find?_some hb
        obtain ⟨x,y⟩ := both
        have le : a.first ≤ k := by
          simp [accepts] at x
          exact x.1
        apply bad
        cases e : b.stop <;> simp [accepts,e,start] at y ⊢ <;> omega

section Fitting
variable {K : Type} [DecidableEq K] (limits : List (K × Band O)) (target : K → Nat)

private def atKey (k : K) :=
  limits.filterMap fun (key,row) => if key = k then some row else none

private theorem mem_atKey (k : K) (r : Band O) : r ∈ atKey limits k ↔ (k,r) ∈ limits := by
  simp [atKey,List.mem_filterMap]

private def setting (k : K) :=
  let range := (atKey limits k).foldl intersect (⟨"",0,none,()⟩ : Band Unit)
  (range.closest? (target k)).getD (target k)

private def cache (keys : List K) :=
  keys.map fun k => (k,setting limits target k)

private def readCache (entries : List (K × Nat)) (k : K) :=
  match entries.lookup k with
  | some n => n
  | none => target k

private theorem cache_eq (k : K) :
    readCache target (cache limits target (limits.map Prod.fst).eraseDups) k = setting limits target k := by
  have lookup (ks : List K) : readCache target (cache limits target ks) k =
      if k ∈ ks then setting limits target k else target k := by
    unfold readCache cache
    induction ks with
    | nil => simp
    | cons x xs ih =>
      by_cases h : k = x
      · subst x; simp
      · simpa [List.lookup,h,beq_eq_false_iff_ne.mpr h] using ih
  rw [lookup]
  simp only [List.mem_eraseDups]
  split
  · rfl
  · rename_i absent
    have empty : atKey limits k = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r m
      exact absent (List.mem_map.mpr ⟨_,(mem_atKey ..).mp m,rfl⟩)
    simp [setting,empty,closest?,accepts]

/-- Fit independent natural-number settings to labeled ranges. A conflict names
the key and two incompatible rows. Unmentioned keys keep their target values. -/
def fit : Except (K × Band O × Band O) (K → Nat) :=
  let keys := (limits.map Prod.fst).eraseDups
  match keys.findSome? (fun k => (conflict (atKey limits k)).map (k,·)) with
  | some bad => .error bad
  | none =>
    -- Bind the table before constructing the function so lookups share it.
    .ok (readCache target (cache limits target keys))

theorem fit_spec :
    match fit limits target with
    | .error (k,r,s) => (k,r) ∈ limits ∧ (k,s) ∈ limits ∧
        ∀ n, ¬ (r.accepts n ∧ s.accepts n)
    | .ok values =>
      (∀ k r, (k,r) ∈ limits → r.accepts (values k)) ∧
      ∀ k n, (∀ r, (k,r) ∈ limits → r.accepts n) → n ≠ values k →
        (values k - target k) + (target k - values k) < (n - target k) + (target k - n) := by
  let keys := (limits.map Prod.fst).eraseDups
  unfold fit
  dsimp only
  cases h : keys.findSome? (fun k => (conflict (atKey limits k)).map (k,·)) with
  | some bad =>
    obtain ⟨_,k,_,_,hit,_⟩ := List.findSome?_eq_some_iff.mp h
    obtain ⟨⟨r,s⟩,pair,rfl⟩ := Option.map_eq_some_iff.mp hit
    have spec := conflict_spec (atKey limits k)
    rw [pair] at spec
    exact ⟨(mem_atKey ..).mp spec.1,(mem_atKey ..).mp spec.2.1,spec.2.2⟩
  | none =>
    have best (k : K) :
        let v := readCache target (cache limits target keys) k
        (∀ r, (k,r) ∈ limits → r.accepts v) ∧
          ∀ n, (∀ r, (k,r) ∈ limits → r.accepts n) → n ≠ v →
            (v - target k) + (target k - v) < (n - target k) + (target k - n) := by
      have possible : ∃ n, ∀ r ∈ atKey limits k, r.accepts n := by
        by_cases m : k ∈ keys
        · have clean := List.findSome?_eq_none_iff.mp h k m
          have spec := conflict_spec (atKey limits k)
          rw [Option.map_eq_none_iff.mp clean] at spec
          exact spec
        · refine ⟨0,fun r hr => ?_⟩
          exact (m (List.mem_eraseDups.mpr (List.mem_map.mpr
            ⟨_,(mem_atKey ..).mp hr,rfl⟩))).elim
      let range := (atKey limits k).foldl intersect (⟨"",0,none,()⟩ : Band Unit)
      have valid (n) : range.accepts n ↔ ∀ r, (k,r) ∈ limits → r.accepts n := by
        unfold range
        rw [fold_accepts]
        simp only [mem_atKey]
        exact and_iff_right (by simp [accepts])
      have spec := range.closest?_spec (target k)
      dsimp only [keys]
      rw [cache_eq,setting]
      cases eq : range.closest? (target k) <;> rw [eq] at spec
      · obtain ⟨n,ok⟩ := possible
        exact (spec n ((valid n).mpr fun r m => ok r ((mem_atKey ..).mpr m))).elim
      · exact ⟨(valid _).mp spec.1,fun n hn => spec.2 n ((valid _).mpr hn)⟩
    exact ⟨fun k => (best k).1,fun k => (best k).2⟩

end Fitting

def table : Decision Nat O :=
  rows.map fun r => onValue r.label r.accepts r.output

/-- Membership can change only at a lower bound or an exclusive stop. -/
def boundaries : List Nat :=
  (0 :: rows.flatMap (fun r => r.first :: r.stop.toList)).eraseDups

def audit : Decision.Audit Nat := (table rows).audit (boundaries rows)

def partitioned : Bool :=
  (boundaries rows).all fun n => ((table rows).labels n).length == 1

theorem representative (x : Nat) : ∃ y ∈ boundaries rows,
    (table rows).labels x = (table rows).labels y := by
  obtain ⟨y,mem,_,stable⟩ := boundaryRepresentative (boundaries rows) x
    ⟨0,by simp [boundaries],Nat.zero_le _⟩
  refine ⟨y,mem,?_⟩
  unfold Decision.labels
  congr 1
  apply List.filter_congr
  intro r hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
  have start := stable b.first (by
    apply List.mem_eraseDups.mpr
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b,hb,by simp⟩))
  cases h : b.stop with
  | none => simp [onValue, accepts, h, start]
  | some n =>
    have stop := stable n (by
      apply List.mem_eraseDups.mpr
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b,hb,by simp [h]⟩))
    simp [onValue, accepts, h, start, stop]

/-- A finite check certifies exact coverage of every natural number, including the unbounded tail. -/
theorem partitioned_iff : partitioned rows = true ↔
    ∀ x, ((table rows).labels x).length = 1 := by
  simp only [partitioned, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h x
    obtain ⟨y,hy,eq⟩ := representative rows x
    rw [eq]
    exact h y hy
  · exact fun h n _ => h n

def resolve (proof : partitioned rows = true) : Nat → O :=
  (table rows).resolve ((partitioned_iff rows).mp proof)

end Band
end Gamelib
