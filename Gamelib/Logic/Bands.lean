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

private theorem accepts_stable (r : Band O) (mem : r ∈ rows) (x y : Nat)
    (stable : ∀ n ∈ boundaries rows, n ≤ x ↔ n ≤ y) :
    r.accepts x = r.accepts y := by
  have start := stable r.first (by
    apply List.mem_eraseDups.mpr
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,mem,by simp⟩))
  cases h : r.stop with
  | none => simp [accepts,h,start]
  | some n =>
    have stop := stable n (by
      apply List.mem_eraseDups.mpr
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,mem,by simp [h]⟩))
    simp [accepts,h,start,stop]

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
  exact accepts_stable rows b hb x y stable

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

section Steps

variable (key : O → Nat)

private def stepRows (lo : Nat) (current : Option O) : List O → List (Band (Option O))
  | [] => [⟨toString lo,lo,none,current⟩]
  | x::xs =>
    let tail := stepRows (key x) (some x) xs
    if lo < key x then ⟨toString lo,lo,some (key x),current⟩ :: tail else tail

/-- Turn choices in ascending threshold order into labeled ranges. Each range
starts at its label. The initial gap, if any, has output none. At equal
thresholds the last choice wins. -/
def fromThresholds (choices : List O) := stepRows key 0 none choices

private theorem stepRows_spec (choices : List O)
    (sorted : choices.Pairwise (fun a b => key a ≤ key b))
    (lo : Nat) (current : Option O) (lower : ∀ x ∈ choices, lo ≤ key x) (n : Nat) :
    let d := table (stepRows key lo current choices)
    (d.labels n).length = (if lo ≤ n then 1 else 0) ∧
    (lo ≤ n → d.run n = some ((choices.reverse.find? (fun x => key x ≤ n)).or current)) := by
  induction choices generalizing lo current with
  | nil =>
    by_cases h : lo ≤ n <;>
      simp [stepRows,table,Decision.labels,Decision.run,Decision.explain,onValue,accepts,h]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    have le := lower x (by simp)
    obtain ⟨len,run⟩ := ih tail (key x) (some x) head
    rw [stepRows]
    dsimp only
    rw [List.reverse_cons,List.find?_append]
    by_cases active : key x ≤ n
    · have hit := run active
      have before : lo ≤ n := Nat.le_trans le active
      have rhs : ((xs.reverse.find? (fun y => key y ≤ n)).or
          ([x].find? (fun y => key y ≤ n))).or current =
          (xs.reverse.find? (fun y => key y ≤ n)).or (some x) := by
        cases xs.reverse.find? (fun y => key y ≤ n) <;> simp [active,Option.or]
      rw [rhs]
      simp only [active,ite_true] at len
      split
      · simp only [table,List.map_cons] at hit len ⊢
        rw [Decision.skip _ _ _ (by simp [onValue,accepts,active])]
        refine ⟨?_,fun _ => hit⟩
        simp only [Decision.labels,List.filter_cons] at len ⊢
        rw [ite_eq_right (by simp [onValue,accepts,active]),len]
      · exact ⟨by simpa [before] using len,fun _ => hit⟩
    · have miss : xs.reverse.find? (fun y => key y ≤ n) = none := by
        apply List.find?_eq_none.mpr
        intro y hy
        have := head y (List.mem_reverse.mp hy)
        simp; omega
      simp only [active,ite_false] at len
      by_cases before : lo ≤ n
      · rw [ite_eq_left (show lo < key x by omega)]
        simp only [table,List.map_cons] at len ⊢
        rw [Decision.first _ _ _ (by simp [onValue,accepts,before,active])]
        constructor
        · simp only [Decision.labels,List.filter_cons] at len ⊢
          rw [ite_eq_left (by simp [onValue,accepts,before,active]),List.map_cons,List.length_cons,len,ite_eq_left before]
        · simp [onValue,active,miss,Option.or]
      · split
        · simp only [table,List.map_cons,Decision.labels] at len ⊢
          simp only [List.filter_cons]
          rw [ite_eq_right (by simp [onValue,accepts,before]),len]
          exact ⟨rfl,fun h => False.elim (before h)⟩
        · exact ⟨by simpa [before] using len,fun h => False.elim (before h)⟩

theorem fromThresholds_partitioned (choices : List O)
    (sorted : choices.Pairwise (fun a b => key a ≤ key b)) :
    partitioned (fromThresholds key choices) := by
  apply (partitioned_iff _).mpr
  intro n
  simpa [fromThresholds] using
    (stepRows_spec key choices sorted 0 none (fun _ _ => Nat.zero_le _) n).1

theorem resolve_fromThresholds (choices : List O)
    (sorted : choices.Pairwise (fun a b => key a ≤ key b)) (n : Nat) :
    resolve (fromThresholds key choices) (fromThresholds_partitioned key choices sorted) n =
      choices.reverse.find? (fun x => key x ≤ n) := by
  unfold resolve
  apply (Decision.resolve_eq _ _ _ _).mpr
  have h := (stepRows_spec key choices sorted 0 none (fun _ _ => Nat.zero_le _) n).2 (Nat.zero_le _)
  simpa [fromThresholds] using h

end Steps

/-- Keep the range and label when projecting a rule's output for comparison. -/
def mapOutput {A : Type} (f : O → A) (row : Band O) : Band A :=
  ⟨row.label,row.first,row.stop,f row.output⟩

theorem run_mapOutput {A : Type} (f : O → A) (n : Nat) :
    (table (rows.map (mapOutput f))).run n = ((table rows).run n).map f := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [table,List.map_cons] at ih ⊢
    cases h : r.accepts n with
    | true =>
      rw [Decision.first _ _ _ h,Decision.first _ _ _ h]
      rfl
    | false =>
      rw [Decision.skip _ _ _ h,Decision.skip _ _ _ h]
      exact ih

section Differences

private theorem run_stable (x y : Nat)
    (stable : ∀ n ∈ boundaries rows, n ≤ x ↔ n ≤ y) :
    (table rows).run x = (table rows).run y := by
  have same : ∀ r ∈ rows, r.accepts x = r.accepts y :=
    fun r mem => accepts_stable rows r mem x y stable
  clear stable
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp same
    simp only [table,List.map_cons] at ih ⊢
    cases h : r.accepts y with
    | true =>
      rw [Decision.first _ _ _ (head.trans h),Decision.first _ _ _ h]
      rfl
    | false =>
      rw [Decision.skip _ _ _ (head.trans h),Decision.skip _ _ _ h]
      exact ih tail

section Spans
variable {A : Type} (value : Nat → Option A)

private def emit (first : Nat) (stop : Option Nat) : List (Band A) :=
  (value first).toList.map fun x => ⟨toString first,first,stop,x⟩

private def spans (first : Nat) : List Nat → List (Band A)
  | [] => emit value first none
  | n::ns =>
    if first < n then emit value first (some n) ++ spans n ns else spans first ns

private theorem constant_until (lo hi : Nat) (le : lo ≤ hi)
    (stable : ∀ n, lo < n → n ≤ hi → value (n-1) = value n) : value lo = value hi := by
  induction hi with
  | zero => rw [show lo = 0 by omega]
  | succ hi ih =>
    by_cases h : lo = hi+1
    · rw [h]
    exact (ih (by omega) (fun n a b => stable n a (by omega))).trans
      (stable (hi+1) (by omega) (Nat.le_refl _))

private theorem spans_spec (cuts : List Nat) (sorted : cuts.Pairwise (· ≤ ·))
    (lo : Nat) (cover : ∀ n, lo < n → value (n-1) ≠ value n → n ∈ cuts) (x : Nat) :
    ((spans value lo cuts).filter (·.accepts x)).map Band.output =
      if lo ≤ x then (value x).toList else [] := by
  induction cuts generalizing lo with
  | nil =>
    have eq (le : lo ≤ x) := constant_until value lo x le (fun n a _ =>
      Classical.byContradiction fun ne => List.not_mem_nil (cover n a ne))
    by_cases le : lo ≤ x
    · cases hx : value x <;> simp [hx,spans,emit,eq le,accepts,le]
    · simp [spans,emit,accepts,le]
  | cons n ns ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    have rest (k) (le : n ≤ k) (a : lo ≤ k) :
        ∀ i, k < i → value (i-1) ≠ value i → i ∈ ns := by
      intro i lt ne
      exact (List.mem_cons.mp (cover i (by omega) ne)).resolve_left (by omega)
    rw [spans]
    split
    · rename_i lt
      rw [List.filter_append,List.map_append,ih tail n (rest n (Nat.le_refl _) (by omega))]
      by_cases later : n ≤ x
      · simp [emit,accepts,later,Nat.le_trans (Nat.le_of_lt lt) later]
      by_cases early : lo ≤ x
      · have eq := constant_until value lo x early fun i a b => by
          apply Classical.byContradiction
          intro ne
          rcases List.mem_cons.mp (cover i a ne) with rfl | m
          · omega
          have := head i m
          omega
        cases hx : value x <;> simp [hx,emit,accepts,early,later,eq]
      · simp [emit,accepts,early,later]
    · exact ih tail lo (rest lo (by omega) (Nat.le_refl _))

private theorem spans_endpoints (cuts : List Nat) (lo : Nat)
    (start : lo = 0 ∨ value (lo-1) ≠ value lo)
    (changes : ∀ n ∈ cuts, value (n-1) ≠ value n)
    (r : Band A) (mem : r ∈ spans value lo cuts) :
    r.accepts r.first ∧ (r.first = 0 ∨ value (r.first-1) ≠ value r.first) ∧
      ∀ n ∈ r.stop, value (n-1) ≠ value n := by
  induction cuts generalizing lo with
  | nil =>
    simp only [spans,emit,List.mem_map] at mem
    obtain ⟨x,_,rfl⟩ := mem
    exact ⟨by simp [accepts],start,by simp⟩
  | cons n rest ih =>
    obtain ⟨h,tail⟩ := List.forall_mem_cons.mp changes
    rw [spans] at mem
    split at mem
    · rename_i lt
      rcases List.mem_append.mp mem with m | m
      · obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
        exact ⟨by simp [accepts,lt],start,by simpa using h⟩
      exact ih n (.inr h) tail m
    · exact ih lo start tail mem

end Spans

variable [DecidableEq O] (after : List (Band O))

/-- Compare the first matching outputs. A missing match differs from any output. -/
def differenceAt (n : Nat) : Option (Option O × Option O) :=
  let old := (table rows).run n
  let new := (table after).run n
  if old = new then none else some (old,new)

private def cuts :=
  ((boundaries rows ++ boundaries after).eraseDups.filter fun n =>
    differenceAt rows after (n-1) ≠ differenceAt rows after n).mergeSort (· ≤ ·)

/-- Maximal ranges where the selected outputs differ, including unbounded tails. -/
def diff : List (Band (Option O × Option O)) :=
  spans (differenceAt rows after) 0 (cuts rows after)

theorem diff_spec (n : Nat) :
    ((diff rows after).filter (·.accepts n)).map Band.output =
      (differenceAt rows after n).toList := by
  have order : (cuts rows after).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; intros; omega) (by simp; intros; omega) _).imp (by simp)
  have cover (i : Nat) (pos : 0 < i) (ne : differenceAt rows after (i-1) ≠ differenceAt rows after i) :
      i ∈ cuts rows after := by
    simp only [cuts,List.mem_mergeSort,List.mem_filter,List.mem_eraseDups,List.mem_append,
      decide_eq_true_eq]
    refine ⟨?_,ne⟩
    apply Classical.byContradiction
    intro miss
    have stable (rs : List (Band O)) (absent : i ∉ boundaries rs) :
        (table rs).run (i-1) = (table rs).run i := by
      apply run_stable
      intro k mem
      have : k ≠ i := fun e => absent (e ▸ mem)
      omega
    exact ne (by simp [differenceAt,stable rows (fun m => miss (.inl m)),
      stable after (fun m => miss (.inr m))])
  exact (spans_spec _ _ order 0 cover n).trans (ite_eq_left (Nat.zero_le n))

/-- No returned range is empty. Each finite edge marks a change in the
before/after pair, including transitions to and from agreement. -/
theorem diff_endpoints (r : Band (Option O × Option O)) (mem : r ∈ diff rows after) :
    let value := differenceAt rows after
    r.accepts r.first ∧ (r.first = 0 ∨ value (r.first-1) ≠ value r.first) ∧
      ∀ n ∈ r.stop, value (n-1) ≠ value n := by
  apply spans_endpoints _ _ 0 (.inl rfl) _ r mem
  intro n hn
  simp only [cuts,List.mem_mergeSort,List.mem_filter,decide_eq_true_eq] at hn
  exact hn.2

theorem diff_empty :
    diff rows after = [] ↔ ∀ n, (table rows).run n = (table after).run n := by
  constructor
  · intro empty n
    have h := diff_spec rows after n
    by_cases eq : (table rows).run n = (table after).run n
    · exact eq
    simp [empty,differenceAt,eq] at h
  · intro same
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r mem
    have present := (diff_endpoints rows after r mem).1
    have h := diff_spec rows after r.first
    have m : r.output ∈ (differenceAt rows after r.first).toList :=
      h ▸ List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,present⟩)
    simp [differenceAt,same] at m

end Differences

end Band
end Gamelib
