import Gamelib.Core.StableSort

/-! Check chronological input and preserve the order of simultaneous events. -/

namespace Gamelib.TimeOrder

variable {A : Type} (tick : A → Nat)

/-- Check the first timestamp against a lower bound and each later one
against its predecessor. Equal timestamps pass. -/
def checkFrom (low : Nat) : List A → Bool
  | [] => true
  | x :: xs => low ≤ tick x && checkFrom (tick x) xs

theorem checkFrom_iff (low : Nat) (xs : List A) :
    checkFrom tick low xs ↔
      (∀ x ∈ xs, low ≤ tick x) ∧ xs.Pairwise (fun a b => tick a ≤ tick b) := by
  induction xs generalizing low with
  | nil => simp [checkFrom]
  | cons x xs ih =>
    rw [checkFrom,Bool.and_eq_true,decide_eq_true_eq,ih,List.pairwise_cons,List.forall_mem_cons]
    exact ⟨fun ⟨le,tail⟩ => ⟨⟨le,fun y m => Nat.le_trans le (tail.1 y m)⟩,tail⟩,
      fun h => ⟨h.1.1,h.2⟩⟩

/-- Check chronological order in one pass. -/
def check (xs : List A) := checkFrom tick 0 xs

theorem check_iff (xs : List A) :
    check tick xs ↔ xs.Pairwise (fun a b => tick a ≤ tick b) := by
  simp [check,checkFrom_iff]

/-- The first tick below its lower bound. Index zero uses the starting clock.
Every later index uses the preceding tick in source order. -/
structure Violation where
  index : Nat
  earliest : Nat
  actual : Nat
  deriving Repr, DecidableEq

private def scan (index low : Nat) : List A → Option Violation
  | [] => none
  | x :: xs =>
    let t := tick x
    if low ≤ t then scan (index + 1) t xs else some ⟨index,low,t⟩

/-- Stop at the first backward step without sorting or replaying the input. -/
def firstViolation? (low : Nat) (xs : List A) : Option Violation :=
  scan tick 0 low xs

private theorem scan_none (index low : Nat) (xs : List A) :
    scan tick index low xs = none ↔ checkFrom tick low xs := by
  induction xs generalizing index low with
  | nil => simp [scan,checkFrom]
  | cons x xs ih =>
    by_cases h : low ≤ tick x <;> simp [scan,checkFrom,h,ih]

theorem firstViolation_eq_none (low : Nat) (xs : List A) :
    firstViolation? tick low xs = none ↔ checkFrom tick low xs :=
  scan_none tick 0 low xs

private theorem scan_split (index low : Nat) (xs : List A) (v : Violation)
    (hit : scan tick index low xs = some v) :
    ∃ pre x post, xs = pre ++ x :: post ∧ checkFrom tick low pre ∧
      v.index = index + pre.length ∧ v.actual = tick x ∧
      v.earliest = (low :: pre.map tick).getLast (by simp) ∧ v.actual < v.earliest := by
  induction xs generalizing index low with
  | nil => simp [scan] at hit
  | cons x xs ih =>
    by_cases ok : low ≤ tick x
    · simp only [scan,ok,↓reduceIte] at hit
      obtain ⟨pre,y,post,eq,valid,pos,actual,bound,lt⟩ := ih (index+1) (tick x) hit
      exact ⟨x :: pre,y,post,by simp [eq],by simp [checkFrom,ok,valid],
        by simp [pos]; omega,actual,by simpa using bound,lt⟩
    · simp [scan,ok] at hit
      subst v
      exact ⟨[],x,xs,by simp [checkFrom,Nat.lt_of_not_ge ok]⟩

/-- The prefix before the reported row passes. The row itself breaks the
bound set by the last tick of that prefix or the initial clock. -/
theorem firstViolation_split (low : Nat) (xs : List A) (v : Violation)
    (hit : firstViolation? tick low xs = some v) :
    ∃ pre x post, xs = pre ++ x :: post ∧ checkFrom tick low pre ∧
      v.index = pre.length ∧ v.actual = tick x ∧
      v.earliest = (low :: pre.map tick).getLast (by simp) ∧ v.actual < v.earliest := by
  simpa using scan_split tick 0 low xs v hit

/-- Stable chronological order. Compiled code reuses an already ordered input. -/
def sort (xs : List A) := xs.mergeSort fun a b => tick a ≤ tick b

theorem sort_of_ordered {xs : List A} (order : xs.Pairwise fun a b => tick a ≤ tick b) :
    sort tick xs = xs :=
  List.mergeSort_of_pairwise (order.imp (by simp))

theorem sort_ordered (xs : List A) :
    (sort tick xs).Pairwise fun a b => tick a ≤ tick b :=
  (List.pairwise_mergeSort (le := fun a b => tick a ≤ tick b)
    (by simp; intros; omega) (by simp; intros; omega) xs).imp (by simp)

theorem sort_perm (xs : List A) : (sort tick xs).Perm xs :=
  List.mergeSort_perm _ _

@[simp] theorem mem_sort {x : A} {xs : List A} : x ∈ sort tick xs ↔ x ∈ xs :=
  (sort_perm tick xs).mem_iff

/-- A stable timestamp sort keeps the relative order of selected records. -/
theorem filter_sort (keep : A → Bool) (xs : List A) :
    (sort tick xs).filter keep = sort tick (xs.filter keep) :=
  filter_mergeSort (le := fun a b => tick a ≤ tick b)
    (by simp; intros; omega) (by simp; intros; omega) keep xs

/-- All records at one tick occur in their original input order. -/
theorem sort_at_tick (xs : List A) (n : Nat) :
    (sort tick xs).filter (tick · == n) = xs.filter (tick · == n) := by
  rw [filter_sort]
  apply sort_of_ordered
  apply List.pairwise_of_forall_mem_list
  simp
  intros
  omega

/-- On chronological input, the observed prefix ends at the first future tick. -/
theorem takeWhile_eq_filter (xs : List A) (now : Nat)
    (order : xs.Pairwise fun a b => tick a ≤ tick b) :
    xs.takeWhile (fun x => tick x ≤ now) = xs.filter (fun x => tick x ≤ now) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp order
    by_cases seen : tick x ≤ now
    · simp [seen,ih tail]
    · have empty : xs.filter (fun y => tick y ≤ now) = [] := by
        apply List.filter_eq_nil_iff.mpr
        exact fun y mem le => seen (Nat.le_trans (before y mem) (of_decide_eq_true le))
      simp [seen,empty]

/-- Dropping the observed prefix leaves every future event in source order. -/
theorem dropWhile_eq_filter (xs : List A) (now : Nat)
    (order : xs.Pairwise fun a b => tick a ≤ tick b) :
    xs.dropWhile (fun x => tick x ≤ now) = xs.filter (fun x => now < tick x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨before,tail⟩ := List.pairwise_cons.mp order
    by_cases seen : tick x ≤ now
    · simp [seen,Nat.not_lt_of_ge seen,ih tail]
    · have full : xs.filter (fun y => now < tick y) = xs :=
        List.filter_eq_self.mpr fun y m =>
          decide_eq_true (Nat.lt_of_lt_of_le (Nat.lt_of_not_ge seen) (before y m))
      simp [seen,Nat.lt_of_not_ge seen,full]

/-- Partition a chronological list after all events at the cutoff tick. -/
theorem split_through (xs : List A) (now : Nat)
    (order : xs.Pairwise fun a b => tick a ≤ tick b) :
    xs = xs.filter (fun x => tick x ≤ now) ++ xs.filter (fun x => now < tick x) := by
  rw [← takeWhile_eq_filter tick xs now order,← dropWhile_eq_filter tick xs now order,
    List.takeWhile_append_dropWhile]

private def sortFast (xs : List A) :=
  if check tick xs then xs else xs.mergeSort fun a b => tick a ≤ tick b

@[csimp] private theorem sort_fast : @sort = @sortFast := by
  funext A tick xs
  unfold sortFast
  split
  · rename_i ok
    exact sort_of_ordered tick ((check_iff tick xs).mp ok)
  · rfl

end Gamelib.TimeOrder
