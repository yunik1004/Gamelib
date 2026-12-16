namespace Gamelib.Threshold

variable (test : Nat → Bool) (P : Nat → Prop)

private def narrow (lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if test mid then narrow lo mid else narrow (mid + 1) hi
  else hi
termination_by hi - lo
decreasing_by all_goals omega

private theorem narrow_spec (check : ∀ n, test n ↔ P n)
    (mono : ∀ {a b}, P a → a ≤ b → P b) (lo hi : Nat)
    (upper : P hi) (lower : ∀ n, P n → lo ≤ n) :
    P (narrow test lo hi) ∧ ∀ n, P n → narrow test lo hi ≤ n := by
  rw [narrow]
  split
  · dsimp only
    split
    · rename_i hit
      exact narrow_spec check mono _ _ ((check _).mp hit) lower
    · rename_i miss
      apply narrow_spec check mono _ _ upper
      intro n ok
      apply Nat.succ_le_of_lt
      exact Nat.lt_of_not_ge fun h => miss ((check _).mpr (mono ok h))
  · rename_i ge
    exact ⟨upper,fun n ok => Nat.le_trans (Nat.le_of_not_lt ge) (lower n ok)⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- Find the first passing value for an upward-closed test with a known passing upper bound. -/
def least (upper : Nat) := narrow test 0 upper

theorem least_spec (check : ∀ n, test n ↔ P n) (mono : ∀ {a b}, P a → a ≤ b → P b)
    (upper : Nat) (ok : P upper) :
    P (least test upper) ∧ ∀ n, P n → least test upper ≤ n :=
  narrow_spec test P check mono 0 upper ok (fun _ _ => Nat.zero_le _)

/-- Check zero first, then search up to an inclusive limit. -/
def find? (limit : Nat) : Option Nat :=
  if test 0 then some 0
  else if limit = 0 then none
  else if test limit then some (narrow test 1 limit) else none

theorem find_spec (check : ∀ n, test n ↔ P n) (mono : ∀ {a b}, P a → a ≤ b → P b)
    (limit : Nat) :
    match find? test limit with
    | none => ∀ n, n ≤ limit → ¬ P n
    | some n => P n ∧ n ≤ limit ∧ ∀ k, P k → n ≤ k := by
  unfold find?
  by_cases zero : test 0
  · rw [ite_eq_left zero]
    exact ⟨(check 0).mp (by assumption),Nat.zero_le _,fun _ _ => Nat.zero_le _⟩
  rw [ite_eq_right zero]
  by_cases empty : limit = 0
  · rw [ite_eq_left empty]
    intro n le ok
    have eq : n = 0 := by omega
    exact zero ((check 0).mpr (eq ▸ ok))
  rw [ite_eq_right empty]
  by_cases yes : test limit
  · rw [ite_eq_left yes]
    have top := (check limit).mp yes
    have result := narrow_spec test P check mono 1 limit top (by
      intro n ok
      cases n with
      | zero => exact (zero ((check _).mpr ok)).elim
      | succ => omega)
    exact ⟨result.1,result.2 limit top,result.2⟩
  · rw [ite_eq_right yes]
    exact fun n le ok => yes ((check _).mpr (mono ok le))

-- Avoid evaluating an expensive cap when a much smaller input already passes.
private def grow (cap n : Nat) : Nat :=
  if n < cap then
    if test n then n else grow cap (max 1 (2*n))
  else cap
termination_by cap - n
decreasing_by omega

private theorem grow_spec (cap n : Nat) :
    grow test cap n ≤ cap ∧ (grow test cap n = cap ∨ test (grow test cap n)) := by
  rw [grow]
  split
  · split
    · exact ⟨by omega,Or.inr (by assumption)⟩
    · exact grow_spec cap _
  · exact ⟨Nat.le_refl _,Or.inl rfl⟩
termination_by cap - n
decreasing_by omega

/-- Search an upward-closed test at zero and powers of two before binary search.
Use this when evaluating the test gets more expensive as the input grows. -/
def findGrowing? (cap : Nat) : Option Nat :=
  let upper := grow test cap 0
  if upper < cap then some (least test upper) else find? test cap

theorem findGrowing_spec (check : ∀ n, test n ↔ P n) (mono : ∀ {a b}, P a → a ≤ b → P b)
    (cap : Nat) :
    match findGrowing? test cap with
    | none => ∀ n, n ≤ cap → ¬ P n
    | some n => P n ∧ n ≤ cap ∧ ∀ k, P k → n ≤ k := by
  obtain ⟨le,bound⟩ := grow_spec test cap 0
  unfold findGrowing?
  dsimp only
  by_cases lt : grow test cap 0 < cap
  · rw [ite_eq_left lt]
    have ok := (check _).mp (bound.resolve_left (Nat.ne_of_lt lt))
    have spec := least_spec test P check mono _ ok
    exact ⟨spec.1,Nat.le_trans (spec.2 _ ok) le,spec.2⟩
  · rw [ite_eq_right lt]
    exact find_spec test P check mono cap

section Witness
variable {α : Type u} (run : Nat → Option α)

private def narrowWith (lo hi : Nat) (best : α) : Nat × α :=
  if lo < hi then
    let mid := (lo + hi) / 2
    match run mid with
    | none => narrowWith (mid + 1) hi best
    | some x => narrowWith lo mid x
  else (hi,best)
termination_by hi - lo
decreasing_by all_goals omega

private theorem narrowWith_eq (lo hi : Nat) (best : α) (hit : run hi = some best) :
    let n := narrow (fun k => (run k).isSome) lo hi
    some (narrowWith run lo hi best) = (run n).map (Prod.mk n) := by
  dsimp only
  rw [narrowWith,narrow]
  by_cases h : lo < hi
  · simp only [ite_eq_left h]
    cases mid : run ((lo + hi) / 2) with
    | none =>
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
      exact narrowWith_eq _ _ _ hit
    | some x =>
      simp only [Option.isSome_some,ite_true]
      exact narrowWith_eq _ _ _ mid
  · simp only [ite_eq_right h,hit,Option.map_some]
termination_by hi - lo
decreasing_by all_goals omega

/-- Keep the result at the least successful input. Success must be upward closed.
Each input is evaluated at most once, including when the limit is zero. -/
def findWith? (limit : Nat) : Option (Nat × α) :=
  match run 0 with
  | some x => some (0,x)
  | none =>
    if limit = 0 then none else
    (run limit).map (narrowWith run 1 limit)

theorem findWith_eq (limit : Nat) :
    findWith? run limit =
      (find? (fun k => (run k).isSome) limit).bind fun n => (run n).map (Prod.mk n) := by
  unfold findWith? find?
  cases zero : run 0 with
  | some x => simp [zero]
  | none =>
    by_cases h : limit = 0
    · simp [h,zero]
    simp only [zero,ite_eq_right h,Option.isSome_none,Bool.false_eq_true,ite_false]
    by_cases ok : (run limit).isSome
    · obtain ⟨x,hi⟩ := Option.isSome_iff_exists.mp ok
      rw [ite_eq_left ok,hi]
      exact narrowWith_eq run 1 limit x hi
    · have hi : run limit = none := by simpa using ok
      simp [hi]

private theorem narrow_boundary (lo hi : Nat) (le : lo ≤ hi) (pos : 0 < lo)
    (miss : ¬ test (lo-1)) (hit : test hi) :
    let n := narrow test lo hi
    lo ≤ n ∧ n ≤ hi ∧ test n ∧ ¬ test (n-1) := by
  rw [narrow]
  split
  · dsimp only
    split
    · rename_i yes
      obtain ⟨a,b,c,d⟩ := narrow_boundary lo ((lo+hi)/2) (by omega) pos miss yes
      exact ⟨a,by omega,c,d⟩
    · rename_i no
      obtain ⟨a,b,c,d⟩ := narrow_boundary ((lo+hi)/2+1) hi (by omega) (by omega)
        (by simpa using no) hit
      exact ⟨by omega,b,c,d⟩
  · have eq : lo = hi := by omega
    subst lo
    exact ⟨le,le,hit,miss⟩
termination_by hi-lo
decreasing_by all_goals omega

/-- Even without monotonicity, a hit is at zero or immediately follows a miss.
A negative result rules out the cap itself. Earlier hits may exist. -/
theorem findWith_boundary (limit : Nat) :
    match findWith? run limit with
    | none => run limit = none
    | some (n,x) => run n = some x ∧ n ≤ limit ∧ (n = 0 ∨ run (n-1) = none) := by
  unfold findWith?
  cases zero : run 0 with
  | some x => exact ⟨zero,Nat.zero_le _,.inl rfl⟩
  | none =>
    by_cases eq : limit = 0
    · subst limit; simpa using zero
    rw [ite_eq_right eq]
    cases hit : run limit with
    | none => rfl
    | some x =>
      have spec := narrow_boundary (fun k => (run k).isSome) 1 limit (by omega)
        (by decide) (by simp [zero]) (by simp [hit])
      obtain ⟨_,bound,ok,prev⟩ := spec
      obtain ⟨y,found⟩ := Option.isSome_iff_exists.mp ok
      have result := narrowWith_eq run 1 limit x hit
      dsimp only at result
      rw [found] at result
      simp only [Option.map_some]
      simp only [Option.map_some,Option.some.injEq] at result
      rw [result]
      exact ⟨found,bound,.inr (by simpa using prev)⟩

theorem findWith_spec (check : ∀ n, (run n).isSome ↔ P n)
    (mono : ∀ {a b}, P a → a ≤ b → P b) (limit : Nat) :
    match findWith? run limit with
    | none => ∀ n, n ≤ limit → ¬ P n
    | some (n,x) => run n = some x ∧ P n ∧ n ≤ limit ∧ ∀ k, P k → n ≤ k := by
  rw [findWith_eq]
  have spec := find_spec _ P check mono limit
  cases h : find? (fun k => (run k).isSome) limit <;> rw [h] at spec
  · exact spec
  · rename_i n
    obtain ⟨x,hit⟩ := Option.isSome_iff_exists.mp ((check n).mpr spec.1)
    simp only [Option.bind_some,hit,Option.map_some]
    exact ⟨trivial,spec⟩

/-- A successful result satisfies the supplied relation at the least feasible input. -/
theorem findWith_valid (limit : Nat)
    (valid : Nat → α → Prop)
    (correct : ∀ w, match run w with
      | none => ∀ ys, ¬ valid w ys
      | some ys => valid w ys)
    (mono : ∀ {a b ys}, valid a ys → a ≤ b → valid b ys) :
    match findWith? run limit with
    | none => ∀ w, w ≤ limit → ¬ ∃ ys, valid w ys
    | some (w,out) => valid w out ∧ w ≤ limit ∧ ∀ k, (∃ ys, valid k ys) → w ≤ k := by
  have check : ∀ w, (run w).isSome ↔ ∃ ys, valid w ys := by
    intro w
    have ok := correct w
    cases h : run w <;> rw [h] at ok
    · exact iff_of_false (by simp) (fun ⟨ys,v⟩ => ok ys v)
    · exact iff_of_true rfl ⟨_,ok⟩
  have spec := findWith_spec _ run check
    (fun ⟨ys,v⟩ le => ⟨ys,mono v le⟩) limit
  cases h : findWith? run limit with
  | none => rw [h] at spec; exact spec
  | some pair =>
    obtain ⟨w,out⟩ := pair
    rw [h] at spec
    have ok := correct w
    rw [spec.1] at ok
    exact ⟨ok,spec.2.2⟩

end Witness

/-- Greatest passing value up to an inclusive limit for a downward-closed test. -/
def greatest? (limit : Nat) : Option Nat :=
  (find? (fun n => test (limit - n)) limit).map (limit - ·)

theorem greatest_spec (check : ∀ n, test n ↔ P n)
    (down : ∀ {a b}, P b → a ≤ b → P a) (limit : Nat) :
    match greatest? test limit with
    | none => ∀ n, n ≤ limit → ¬ P n
    | some n => P n ∧ n ≤ limit ∧ ∀ k, k ≤ limit → P k → k ≤ n := by
  have spec := find_spec (fun n => test (limit - n)) (fun n => P (limit - n))
    (fun _ => check _) (fun h le => down h (by omega)) limit
  unfold greatest?
  cases eq : find? (fun n => test (limit - n)) limit <;> rw [eq] at spec
  · intro n le pass
    exact spec (limit - n) (by omega) (by rwa [show limit - (limit - n) = n by omega])
  · obtain ⟨ok,_,first⟩ := spec
    refine ⟨ok,Nat.sub_le ..,?_⟩
    intro k le pass
    have := first (limit - k) (by rwa [show limit - (limit - k) = k by omega])
    dsimp only
    omega

/-- All inputs through limit that give exactly target under a nondecreasing map. -/
def equalRange? (f : Nat → Nat) (limit target : Nat) : Option (Nat × Nat) := do
  let lo ← find? (fun n => target ≤ f n) limit
  let hi ← greatest? (fun n => f n ≤ target) limit
  if lo ≤ hi then some (lo,hi) else none

theorem equalRange_spec (f : Nat → Nat) (mono : ∀ {a b}, a ≤ b → f a ≤ f b)
    (limit target : Nat) :
    match equalRange? f limit target with
    | none => ∀ n, n ≤ limit → f n ≠ target
    | some (lo,hi) => lo ≤ hi ∧ ∀ n, lo ≤ n ∧ n ≤ hi ↔ n ≤ limit ∧ f n = target := by
  have low := find_spec (fun n => decide (target ≤ f n)) (fun n => target ≤ f n)
    (fun _ => decide_eq_true_iff) (fun h le => Nat.le_trans h (mono le)) limit
  have high := greatest_spec (fun n => decide (f n ≤ target)) (fun n => f n ≤ target)
    (fun _ => decide_eq_true_iff) (fun h le => Nat.le_trans (mono le) h) limit
  unfold equalRange?
  cases a : find? (fun n => target ≤ f n) limit with
  | none =>
    rw [a] at low
    exact fun n le eq => low n le (by omega)
  | some lo =>
    rw [a] at low
    cases b : greatest? (fun n => f n ≤ target) limit with
    | none =>
      rw [b] at high
      exact fun n le eq => high n le (by omega)
    | some hi =>
      rw [b] at high
      have back (n) (le : n ≤ limit) (eq : f n = target) : lo ≤ n ∧ n ≤ hi :=
        ⟨low.2.2 _ (by omega),high.2.2 _ le (by omega)⟩
      by_cases ok : lo ≤ hi
      · simp only [Bind.bind,Option.bind,ite_eq_left ok]
        refine ⟨ok,fun n => ⟨?_,fun h => back n h.1 h.2⟩⟩
        rintro ⟨left,right⟩
        exact ⟨Nat.le_trans right high.2.1,Nat.le_antisymm
          (Nat.le_trans (mono right) high.1) (Nat.le_trans low.1 (mono left))⟩
      · simp only [Bind.bind,Option.bind,ite_eq_right ok]
        intro n le eq
        have := back n le eq
        omega

private def interval? (lo hi : Nat) :=
  (find? (fun i => test (min (lo+i) hi)) (hi-lo)).map (lo + ·)

private def scan (lo hi : Nat) : List Nat → Option Nat
  | [] => interval? test lo hi
  | n :: ns =>
    if n < lo then scan lo hi ns
    else if hi ≤ n then interval? test lo hi
    else match interval? test lo n with
      | some x => some x
      | none => scan (n+1) hi ns

/-- Find the least passing integer in the inclusive range. The test must be
upward closed between breaks. A break at n allows a reset at n+1. -/
def firstBetween? (lo hi : Nat) (breaks : List Nat) :=
  if lo ≤ hi then scan test lo hi (breaks.mergeSort (· ≤ ·)) else none

private def Answer (lo hi : Nat) : Option Nat → Prop
  | none => ∀ k, lo ≤ k → k ≤ hi → ¬ P k
  | some n => lo ≤ n ∧ n ≤ hi ∧ P n ∧ ∀ k, lo ≤ k → k ≤ hi → P k → n ≤ k

private theorem interval_spec (check : ∀ n, test n ↔ P n) (lo hi : Nat) (le : lo ≤ hi)
    (mono : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → P a → P b) :
    Answer P lo hi (interval? test lo hi) := by
  have spec := find_spec (fun i => test (min (lo+i) hi)) (fun i => P (min (lo+i) hi))
    (fun _ => check _) (fun h _ => mono _ _ (by omega) (by omega) (by omega) h) (hi-lo)
  unfold interval?
  split at spec
  · rename_i eq
    rw [eq]
    intro k lk kh ok
    exact spec (k-lo) (by omega) (by rwa [show min (lo+(k-lo)) hi = k by omega])
  · rename_i n eq
    rw [eq]
    obtain ⟨hit,bound,least⟩ := spec
    simp only [Option.map_some,Answer]
    refine ⟨by omega,by omega,by rwa [Nat.min_eq_left (by omega)] at hit,?_⟩
    intro k lk kh ok
    have := least (k-lo) (by rwa [show min (lo+(k-lo)) hi = k by omega])
    omega

private theorem scan_spec (check : ∀ n, test n ↔ P n) (lo hi : Nat) (ns : List Nat)
    (le : lo ≤ hi) (sorted : ns.Pairwise (· ≤ ·))
    (mono : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → (∀ n ∈ ns, n < a ↔ n < b) → P a → P b) :
    Answer P lo hi (scan test lo hi ns) := by
  induction ns generalizing lo with
  | nil => exact interval_spec test P check lo hi le fun a b x y z => mono a b x y z (by simp)
  | cons n ns ih =>
    obtain ⟨after,tail⟩ := List.pairwise_cons.mp sorted
    rw [scan]
    split
    · apply ih _ le tail
      intro a b x y z same
      apply mono a b x y z
      simp only [List.mem_cons]
      grind
    have left : ∀ u, lo ≤ u → u ≤ hi → u ≤ n → Answer P lo u (interval? test lo u) := by
      intro u lu uh un
      apply interval_spec test P check _ _ lu
      intro a b x y z
      apply mono a b x y (by omega)
      intro k mem
      rcases List.mem_cons.mp mem with rfl|m
      · omega
      · have := after k m; omega
    split
    · exact left hi le (Nat.le_refl _) (by omega)
    have result := left n (by omega) (by omega) (Nat.le_refl _)
    split
    · rename_i x eq
      rw [eq] at result
      obtain ⟨lx,xn,ok,least⟩ := result
      refine ⟨lx,by omega,ok,?_⟩
      intro k lk kh pass
      by_cases h : k ≤ n
      · exact least _ lk h pass
      · omega
    · rename_i eq
      rw [eq] at result
      have right := ih (n+1) (by omega) tail (by
        intro a b x y z same
        apply mono a b (by omega) y z
        intro k mem
        rcases List.mem_cons.mp mem with rfl|m
        · omega
        · exact same k m)
      cases e : scan test (n+1) hi ns <;> rw [e] at right <;>
        simp only [Answer] at result right ⊢ <;> grind

theorem firstBetween_spec (check : ∀ n, test n ↔ P n) (lo hi : Nat) (breaks : List Nat)
    (mono : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → (∀ n ∈ breaks, n < a ↔ n < b) → P a → P b) :
    match firstBetween? test lo hi breaks with
    | none => ∀ k, lo ≤ k → k ≤ hi → ¬ P k
    | some n => lo ≤ n ∧ n ≤ hi ∧ P n ∧ ∀ k, lo ≤ k → k ≤ hi → P k → n ≤ k := by
  unfold firstBetween?
  by_cases le : lo ≤ hi
  · rw [ite_eq_left le]
    have sorted : (breaks.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
      (List.pairwise_mergeSort (le := fun a b : Nat => a ≤ b)
        (by simp; intros; omega) (by simp; intros; omega) breaks).imp (by simp)
    have ans := scan_spec test P check lo hi _ (by omega) sorted (by simpa using mono)
    split <;> rename_i eq <;> rw [eq] at ans <;> exact ans
  · rw [ite_eq_right le]
    intro k lk kh
    omega

section Changes
variable {α : Type u} [DecidableEq α] (value : Nat → α)

-- Report changes in (lo, hi]. Pass both endpoint values down so each midpoint
-- is evaluated once, even when both halves contain changes.
private def changes (lo hi : Nat) (left right : α) : List (Nat × α) :=
  if left = right then []
  else if lo + 1 < hi then
    let mid := (lo + hi) / 2
    let v := value mid
    changes lo mid left v ++ changes mid hi v right
  else [(hi,right)]
termination_by hi - lo
decreasing_by all_goals omega

private theorem changes_spec
    (flat : ∀ a b k, a ≤ k → k ≤ b → value a = value b → value k = value a)
    (lo hi : Nat) (le : lo ≤ hi) :
    let xs := changes value lo hi (value lo) (value hi)
    xs.Pairwise (fun x y => x.1 < y.1) ∧
    ∀ x, x ∈ xs ↔ lo < x.1 ∧ x.1 ≤ hi ∧ x.2 = value x.1 ∧ value (x.1-1) ≠ value x.1 := by
  rw [changes]
  split
  · rename_i same
    refine ⟨by simp,fun x => ⟨by simp,?_⟩⟩
    rintro ⟨lt,ub,_,diff⟩
    exact False.elim (diff ((flat lo hi _ (by omega) (by omega) same).trans
      (flat lo hi _ (by omega) ub same).symm))
  · rename_i diff
    split
    · let mid := (lo+hi)/2
      obtain ⟨ls,lm⟩ := changes_spec flat lo mid (by unfold mid; omega)
      obtain ⟨rs,rm⟩ := changes_spec flat mid hi (by unfold mid; omega)
      refine ⟨List.pairwise_append.mpr ⟨ls,rs,?_⟩,?_⟩
      · intro x hx y hy
        exact Nat.lt_of_le_of_lt ((lm x).mp hx).2.1 ((rm y).mp hy).1
      intro x
      rw [List.mem_append,lm,rm]
      have bounds : lo ≤ mid ∧ mid ≤ hi := by unfold mid; omega
      grind
    · have eq : hi = lo + 1 := by
        have ne : lo ≠ hi := fun e => diff (congrArg value e)
        omega
      subst hi
      refine ⟨by simp,?_⟩
      rintro ⟨k,v⟩
      simp only [List.mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨by omega,by omega,rfl,by simpa using diff⟩
      · rintro ⟨lt,ub,rfl,_⟩
        have e : k = lo + 1 := by omega
        exact ⟨e,congrArg value e⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- Return the value at zero and each subsequent change through the inclusive cap.
Equal endpoint values must imply constancy between them. -/
def changePoints (cap : Nat) : List (Nat × α) :=
  let first := value 0
  (0,first) :: (if cap = 0 then [] else changes value 0 cap first (value cap))

theorem changePoints_spec
    (flat : ∀ a b k, a ≤ k → k ≤ b → value a = value b → value k = value a)
    (cap : Nat) :
    (changePoints value cap).Pairwise (fun x y => x.1 < y.1) ∧
    ∀ k v, (k,v) ∈ changePoints value cap ↔
      k ≤ cap ∧ v = value k ∧ (k = 0 ∨ value (k-1) ≠ value k) := by
  have eq : changePoints value cap =
      (0,value 0) :: changes value 0 cap (value 0) (value cap) := by
    by_cases h : cap = 0
    · simp [changePoints,h,changes]
    · simp [changePoints,h]
  obtain ⟨sorted,mem⟩ := changes_spec value flat 0 cap (Nat.zero_le _)
  rw [eq]
  refine ⟨List.pairwise_cons.mpr ⟨fun x h => ((mem x).mp h).1,sorted⟩,?_⟩
  intro k v
  rw [List.mem_cons,mem,Prod.mk.injEq]
  dsimp only
  grind

end Changes

section Pairs
variable (passes : Nat → Nat → Bool)

private def required (cap x : Nat) :=
  (find? (passes x) cap).getD (cap+1)

private def pairsThrough (maxX maxY : Nat) : List (Nat × Nat) :=
  (changePoints (required passes maxY) maxX).filter (fun p => p.2 ≤ maxY)

variable (mono : ∀ {x y a b}, x ≤ a → y ≤ b → passes x y → passes a b)

include mono in
private theorem required_le (cap x y : Nat) (bound : y ≤ cap) :
    required passes cap x ≤ y ↔ passes x y := by
  have spec := find_spec (passes x) (fun k => passes x k) (fun _ => Iff.rfl)
    (fun h le => mono (Nat.le_refl _) le h) cap
  unfold required
  cases h : find? (passes x) cap <;> rw [h] at spec
  · exact iff_of_false (by simp; omega) (spec y bound)
  · exact ⟨fun le => mono (Nat.le_refl _) le spec.1,spec.2.2 y⟩

include mono in
private theorem required_anti (cap : Nat) {x a : Nat} (le : x ≤ a) :
    required passes cap a ≤ required passes cap x := by
  by_cases bound : required passes cap x ≤ cap
  · exact (required_le passes mono cap a _ bound).mpr
      (mono le (Nat.le_refl _) ((required_le passes mono cap x _ bound).mp (Nat.le_refl _)))
  have upper : required passes cap a ≤ cap+1 := by
    have spec := find_spec (passes a) (fun k => passes a k) (fun _ => Iff.rfl)
      (fun h le => mono (Nat.le_refl _) le h) cap
    unfold required
    cases h : find? (passes a) cap <;> rw [h] at spec
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le spec.2.1
  omega

include mono in
private theorem pairsThrough_spec (maxX maxY : Nat) :
    (pairsThrough passes maxX maxY).Pairwise (fun p q => p.1 < q.1) ∧
    ∀ x y, (x,y) ∈ pairsThrough passes maxX maxY ↔
      x ≤ maxX ∧ y ≤ maxY ∧ passes x y ∧
      ∀ a b, a ≤ x → b ≤ y → passes a b → a = x ∧ b = y := by
  have anti := @required_anti passes mono maxY
  obtain ⟨sorted,mem⟩ := changePoints_spec (required passes maxY) (by
    intro a b k lo hi same
    exact Nat.le_antisymm (anti lo) (same.symm ▸ anti hi)) maxX
  refine ⟨sorted.filter _,?_⟩
  intro x y
  simp only [pairsThrough,List.mem_filter,mem,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hx,eq,change⟩,hy⟩
    refine ⟨hx,hy,(required_le passes mono maxY x y hy).mp ?_,?_⟩
    · omega
    intro a b ax by' ok
    have low := (required_le passes mono maxY a b (by omega)).mpr ok
    have rel := anti ax
    by_cases e : a = x
    · exact ⟨e,by omega⟩
    have before := anti (show a ≤ x-1 by omega)
    have after := anti (Nat.sub_le x 1)
    omega
  · rintro ⟨hx,hy,ok,minimal⟩
    have low := (required_le passes mono maxY x y hy).mpr ok
    have eq := (minimal x _ (Nat.le_refl _) low
      ((required_le passes mono maxY x _ (by omega)).mp (Nat.le_refl _))).2
    refine ⟨⟨hx,eq.symm,?_⟩,hy⟩
    by_cases zero : x = 0
    · exact Or.inl zero
    right
    intro same
    have e := (minimal (x-1) y (Nat.sub_le _ _) (Nat.le_refl _)
      ((required_le passes mono maxY _ y hy).mp (by omega))).1
    omega

/-- For an upward-closed test in both coordinates, return every minimal passing
pair within the inclusive bounds. Search the second coordinate by binary search
and skip intervals of the first coordinate with the same minimum. -/
def minimalPairs (maxX maxY : Nat) : List (Nat × Nat) :=
  pairsThrough passes (grow (fun x => passes x 0) maxX 0) maxY

include mono in
theorem minimalPairs_spec (maxX maxY : Nat) :
    (minimalPairs passes maxX maxY).Pairwise (fun p q => p.1 < q.1) ∧
    ∀ x y, (x,y) ∈ minimalPairs passes maxX maxY ↔
      x ≤ maxX ∧ y ≤ maxY ∧ passes x y ∧
      ∀ a b, a ≤ x → b ≤ y → passes a b → a = x ∧ b = y := by
  obtain ⟨le,bound⟩ := grow_spec (fun x => passes x 0) maxX 0
  obtain ⟨sorted,mem⟩ := pairsThrough_spec passes mono (grow (fun x => passes x 0) maxX 0) maxY
  refine ⟨sorted,?_⟩
  intro x y
  rw [minimalPairs,mem]
  constructor
  · exact fun h => ⟨Nat.le_trans h.1 le,h.2⟩
  · intro h
    refine ⟨?_,h.2⟩
    rcases bound with eq|hit
    · exact eq.symm ▸ h.1
    · apply Nat.le_of_not_lt
      intro lt
      exact (Nat.ne_of_lt lt) (h.2.2.2 _ 0 (Nat.le_of_lt lt) (Nat.zero_le _) hit).1

/-- Restrict the second coordinate to [minY, maxY]. Probe at minY first to
avoid testing long horizons when a short one already attains that bound. -/
def minimalPairsFrom (minY maxX maxY : Nat) : List (Nat × Nat) :=
  if minY ≤ maxY then
    (minimalPairs (fun x y => passes x (minY+y)) maxX (maxY-minY)).map
      (fun p => (p.1,minY+p.2))
  else []

include mono in
theorem minimalPairsFrom_spec (minY maxX maxY : Nat) :
    (minimalPairsFrom passes minY maxX maxY).Pairwise (fun p q => p.1 < q.1) ∧
    ∀ x y, (x,y) ∈ minimalPairsFrom passes minY maxX maxY ↔
      x ≤ maxX ∧ minY ≤ y ∧ y ≤ maxY ∧ passes x y ∧
      ∀ a b, a ≤ x → minY ≤ b → b ≤ y → passes a b → a = x ∧ b = y := by
  unfold minimalPairsFrom
  split
  · obtain ⟨order,mem⟩ := minimalPairs_spec (fun x y => passes x (minY+y))
      (fun hx hy => mono hx (Nat.add_le_add_left hy minY)) maxX (maxY-minY)
    refine ⟨List.pairwise_map.mpr order,?_⟩
    intro x y
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨a,b⟩,m,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨ax,by',hit,minimal⟩ := (mem a b).mp m
      refine ⟨ax,by omega,by omega,hit,?_⟩
      intro i j le lo hi ok
      obtain ⟨rfl,e⟩ := minimal i (j-minY) le (by omega) (by rwa [Nat.add_sub_of_le lo])
      exact ⟨rfl,by omega⟩
    · rintro ⟨hx,lo,hi,hit,minimal⟩
      refine ⟨(x,y-minY),(mem _ _).mpr ⟨hx,by omega,by rwa [Nat.add_sub_of_le lo],?_⟩,
        by simp [Nat.add_sub_of_le lo]⟩
      intro a b ax by' ok
      obtain ⟨rfl,e⟩ := minimal a (minY+b) ax (by omega) (by omega) ok
      exact ⟨rfl,by omega⟩
  · refine ⟨by simp,fun x y => ⟨by simp,?_⟩⟩
    rintro ⟨_,lo,hi,_⟩
    omega

end Pairs
/-- Binary search a finite set of candidates for the greatest passing value.
The test must be downward closed on the candidates. The list may be unsorted and contain duplicates. -/
def greatestAmong? (xs : List Nat) : Option Nat :=
  let ys := xs.mergeSort (· ≤ ·)
  (greatest? (fun i => ys[i]?.any test) (ys.length-1)).bind fun i => ys[i]?

theorem greatestAmong_spec (check : ∀ n, test n ↔ P n)
    (xs : List Nat) (down : ∀ {a b}, a ∈ xs → b ∈ xs → P b → a ≤ b → P a) :
    match greatestAmong? test xs with
    | none => ∀ n ∈ xs, ¬ P n
    | some n => n ∈ xs ∧ P n ∧ ∀ k ∈ xs, P k → k ≤ n := by
  let ys := xs.mergeSort (· ≤ ·)
  have order : ys.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; intros; omega) (by simp; intros; omega) xs).imp (by simp)
  have le {i j : Nat} (hi : i < ys.length) (hj : j < ys.length) (h : i ≤ j) : ys[i] ≤ ys[j] := by
    rcases Nat.eq_or_lt_of_le h with rfl | lt
    · exact Nat.le_refl _
    exact List.pairwise_iff_getElem.mp order _ _ hi hj lt
  let ok := fun i => ∃ h : i < ys.length, P ys[i]
  have valid (i : Nat) : ys[i]?.any test ↔ ok i := by
    by_cases hi : i < ys.length
    · simp [ok,hi,check]
    simp [ok,hi]
  have mem (x) : x ∈ ys ↔ x ∈ xs := by simp [ys]
  have mono {i j : Nat} (pass : ok j) (ij : i ≤ j) : ok i := by
    obtain ⟨hj,h⟩ := pass
    have hi : i < ys.length := by omega
    exact ⟨hi,down ((mem _).mp (List.getElem_mem hi))
      ((mem _).mp (List.getElem_mem hj)) h (le hi hj ij)⟩
  have spec := greatest_spec _ ok valid mono (ys.length-1)
  unfold greatestAmong?
  dsimp only
  cases hit : greatest? (fun i => ys[i]?.any test) (ys.length-1) with
  | none =>
    rw [hit] at spec
    intro x hx pass
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ((mem x).mpr hx)
    exact spec i (by omega) ⟨hi,pass⟩
  | some i =>
    rw [hit] at spec
    obtain ⟨⟨hi,pass⟩,_,last⟩ := spec
    simp only [Option.bind_some]
    unfold ys at hi
    rw [List.getElem?_eq_getElem hi]
    refine ⟨(mem _).mp (List.getElem_mem _),pass,?_⟩
    intro x hx px
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ((mem x).mpr hx)
    exact le hj hi (last j (by omega) ⟨hj,px⟩)

end Gamelib.Threshold
