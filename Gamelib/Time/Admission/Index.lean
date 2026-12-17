import Gamelib.Time.Schedule.Window

/-! Index stop ticks for the greedy window selector. The compiler switches
from the live prefix scan to the tree above 32 slots. -/

namespace Gamelib.Window.Admission.Internal

variable {A : Type} (slot : A → Window) (limit : Nat)

/-- Insert in descending order of finish time, before any ties. -/
def insertByStop (a : A) : List A → List A
  | [] => [a]
  | x :: xs =>
    if (slot x).stop ≤ (slot a).stop then a :: x :: xs else x :: insertByStop a xs

theorem insertByStop_perm (a : A) (xs : List A) :
    (insertByStop slot a xs).Perm (a :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    rw [insertByStop]
    split
    · exact .refl _
    · exact (ih.cons x).trans (List.Perm.swap a x xs)

/-- Count the live prefix at the current start tick. -/
def live (xs : List A) (t : Nat) :=
  (xs.takeWhile fun x => t < (slot x).stop).length

/-- Consider one arrival and discard the latest finish on overflow. -/
def step (a : A) (xs : List A) :=
  let ys := insertByStop slot a xs
  if limit < live slot ys (slot a).start then ys.tail else ys

/-- Select requests by start tick and retain them in descending finish order. -/
def choose (xs : List A) :=
  ((xs.mergeSort fun a b => (slot a).start ≤ (slot b).start).reverse).foldr (step slot limit) []

-- The left subtree holds later stops. A leaf keeps equal stops newest first,
-- so removing the first row implements the overflow tie rule.
private inductive Index (A : Type) where
  | bucket (tick count : Nat) (items : List A)
  | branch (pivot count : Nat) (left right : Index A)

namespace Index

private def size : Index A → Nat
  | .bucket _ n _ | .branch _ n _ _ => n

private def rows : Index A → List A
  | .bucket _ _ xs => xs
  | .branch _ _ l r => l.rows ++ r.rows

private def join (p : Nat) (l r : Index A) : Index A :=
  .branch p (l.size + r.size) l r

private def Valid : Index A → Prop
  | .bucket t n xs => xs.length = n ∧ ∀ x ∈ xs, (slot x).stop = t
  | .branch p n l r =>
    n = l.size + r.size ∧ Valid l ∧ Valid r ∧
    (∀ x ∈ l.rows, p < (slot x).stop) ∧ (∀ x ∈ r.rows, (slot x).stop ≤ p)

private theorem length {b : Index A} (ok : b.Valid slot) : b.rows.length = b.size := by
  induction b with
  | bucket t n xs => rw [Valid] at ok; exact ok.1
  | branch p n l r il ir =>
    rw [Valid] at ok
    rw [rows,List.length_append,il ok.2.1,ir ok.2.2.1,size,ok.1]

private def put (u : Nat) (a : A) : Index A → Index A
  | .bucket t n xs =>
    if u = t then .bucket t (n+1) (a :: xs)
    else if t < u then join t (.bucket u 1 [a]) (.bucket t n xs)
    else join u (.bucket t n xs) (.bucket u 1 [a])
  | .branch p _ l r =>
    if p < u then join p (put u a l) r else join p l (put u a r)

private theorem insert_before (a : A) (xs ys : List A)
    (h : ∀ y ∈ ys, (slot y).stop ≤ (slot a).stop) :
    insertByStop slot a (xs ++ ys) = insertByStop slot a xs ++ ys := by
  induction xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [insertByStop,h y List.mem_cons_self]
  | cons x xs ih =>
    simp only [List.cons_append,insertByStop]
    split <;> simp [ih]

private theorem insert_after (a : A) (xs ys : List A)
    (h : ∀ x ∈ xs, (slot a).stop < (slot x).stop) :
    insertByStop slot a (xs ++ ys) = xs ++ insertByStop slot a ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,insertByStop,ite_eq_right (Nat.not_le.mpr (h x List.mem_cons_self))]
    exact congrArg (x :: ·) (ih fun y m => h y (List.mem_cons_of_mem x m))

private theorem put_spec (a : A) {b : Index A} (ok : b.Valid slot) :
    (b.put (slot a).stop a).Valid slot ∧ (b.put (slot a).stop a).rows = insertByStop slot a b.rows := by
  induction b with
  | bucket t n xs =>
    rw [Valid] at ok
    simp only [put]
    split
    · rename_i eq
      constructor
      · simp [Valid,ok.1,eq]; exact ok.2
      · simpa [rows,insertByStop] using
          (insert_before slot a [] xs (fun x m => by rw [ok.2 x m,eq]; omega)).symm
    · split
      · rename_i lt
        constructor
        · simp only [join, Valid, rows, true_and, ok, List.length_singleton, List.forall_mem_singleton]
          grind
        · simpa [rows,join,insertByStop] using
            (insert_before slot a [] xs (fun x m => by rw [ok.2 x m]; omega)).symm
      · constructor
        · simp only [join, Valid, rows, true_and, ok,List.length_singleton,List.forall_mem_singleton]
          grind
        · simpa [rows,join,insertByStop] using
            (insert_after slot a xs [] (fun x m => by rw [ok.2 x m]; omega)).symm
  | branch p n l r il ir =>
    rw [Valid] at ok
    obtain ⟨_,vl,vr,high,low⟩ := ok
    rw [put,rows]
    split
    · rename_i gt
      obtain ⟨good,eq⟩ := il vl
      refine ⟨⟨rfl,good,vr,?_,low⟩,?_⟩
      · rw [eq]
        intro x m
        rcases List.mem_cons.mp ((insertByStop_perm slot a l.rows).subset m) with rfl | h
        · exact gt
        · exact high x h
      · rw [join,rows,eq,insert_before slot a _ _ (fun x m => Nat.le_trans (low x m) (Nat.le_of_lt gt))]
    · rename_i lt
      obtain ⟨good,eq⟩ := ir vr
      refine ⟨⟨rfl,vl,good,high,?_⟩,?_⟩
      · rw [eq]
        intro x m
        rcases List.mem_cons.mp ((insertByStop_perm slot a r.rows).subset m) with rfl | h
        · omega
        · exact low x h
      · rw [join,rows,eq,insert_after slot a _ _ (fun x m => Nat.lt_of_le_of_lt (by omega) (high x m))]

private def evict : Index A → Index A
  | .bucket t n xs => .bucket t (n-1) xs.tail
  | .branch p _ l r =>
    if l.size = 0 then join p l r.evict else join p l.evict r

private theorem evict_spec {b : Index A} (ok : b.Valid slot) :
    b.evict.Valid slot ∧ b.evict.rows = b.rows.tail := by
  induction b with
  | bucket t n xs =>
    rw [Valid] at ok
    exact ⟨⟨by simp [ok.1],fun x h => ok.2 x ((List.tail_sublist _).subset h)⟩,rfl⟩
  | branch p n l r il ir =>
    rw [Valid] at ok
    obtain ⟨_,vl,vr,high,low⟩ := ok
    rw [evict,rows]
    split
    · rename_i zero
      obtain ⟨good,eq⟩ := ir vr
      refine ⟨⟨rfl,vl,good,high,?_⟩,?_⟩
      · rw [eq]
        exact fun x m => low x ((List.tail_sublist _).subset m)
      · have empty := List.eq_nil_of_length_eq_zero ((length slot vl).trans zero)
        simp [join,rows,empty,eq]
    · rename_i ne
      obtain ⟨good,eq⟩ := il vl
      refine ⟨⟨rfl,good,vr,?_,low⟩,?_⟩
      · rw [eq]
        exact fun x m => high x ((List.tail_sublist _).subset m)
      · rw [join,rows,eq]
        rw [← length slot vl] at ne
        cases h : l.rows <;> simp_all

private def count (t : Nat) : Index A → Nat
  | .bucket u n _ => if t < u then n else 0
  | .branch p _ l r => if t ≤ p then l.size + r.count t else l.count t

private theorem count_eq (t : Nat) {b : Index A} (ok : b.Valid slot) :
    b.count t = live slot b.rows t := by
  unfold live
  induction b with
  | bucket u n xs =>
    rw [Valid] at ok
    rw [count,rows]
    split
    · rename_i lt
      have all := List.takeWhile_append_of_pos (p := fun a => decide (t < (slot a).stop))
        (l₁ := xs) (l₂ := []) (fun x m => by simp [ok.2 x m,lt])
      simpa [ok.1] using (congrArg List.length all).symm
    · cases xs with
      | nil => rfl
      | cons x xs => simp [ok.2 x List.mem_cons_self, *]
  | branch p n l r il ir =>
    rw [Valid] at ok
    obtain ⟨_,vl,vr,high,low⟩ := ok
    rw [count,rows]
    split
    · rw [List.takeWhile_append_of_pos (fun x m => by have := high x m; simp; omega),
        List.length_append,length slot vl,ir vr]
    · have none : (r.rows.takeWhile fun x => decide (t < (slot x).stop)) = [] := by
        cases h : r.rows with
        | nil => rfl
        | cons x xs =>
          rw [h] at low
          have := low x List.mem_cons_self
          simp [show ¬ t < (slot x).stop by omega]
      rw [List.takeWhile_append,none,il vl]
      split <;> simp_all

-- Split descending stop ticks at the median. Requests with equal stops
-- reach the same bucket even when a split divides a run of duplicates.
private def build (ticks : Array Nat) (lo hi : Nat) : Nat → Index A
  | 0 => .bucket 0 0 []
  | fuel+1 =>
    let first := ticks[lo]?.getD 0
    if hi ≤ lo+1 || first == ticks[hi-1]?.getD 0 then .bucket first 0 []
    else
      let mid := (lo+hi)/2
      join (ticks[mid]?.getD 0) (build ticks lo mid fuel) (build ticks mid hi fuel)

private theorem build_spec (ticks : Array Nat) (lo hi fuel : Nat) :
    let b : Index A := build ticks lo hi fuel
    b.Valid slot ∧ b.rows = [] := by
  induction fuel generalizing lo hi with
  | zero => simp [build,Valid,rows]
  | succ n ih =>
    let mid := (lo+hi)/2
    obtain ⟨vl,hl⟩ := ih lo mid
    obtain ⟨vr,hr⟩ := ih mid hi
    rw [build]
    split <;> simp [join,Valid,rows,← show mid = (lo+hi)/2 from rfl,vl,vr,hl,hr]

private def admit (a : A) (b : Index A) :=
  let next := b.put (slot a).stop a
  if limit < next.count (slot a).start then next.evict else next

private theorem admit_spec (a : A) {b : Index A} (ok : b.Valid slot) :
    (b.admit slot limit a).Valid slot ∧
    (b.admit slot limit a).rows = step slot limit a b.rows := by
  obtain ⟨good,eq⟩ := put_spec slot a ok
  simp only [admit,step,count_eq slot _ good,← eq]
  split
  · exact evict_spec slot good
  · exact ⟨good,rfl⟩

private def collect : Index A → List A → List A
  | .bucket _ _ xs, acc => xs ++ acc
  | .branch _ _ l r, acc => l.collect (r.collect acc)

private theorem collect_eq (b : Index A) (acc : List A) :
    b.collect acc = b.rows ++ acc := by
  induction b generalizing acc with
  | bucket => rfl
  | branch _ _ l r il ir => rw [collect,il,ir,rows,List.append_assoc]

private def scan (xs : List A) : List A :=
  let stops := xs.map fun a => (slot a).stop
  let first := stops.headD 0
  let ticks := if stops.all (· == first) then #[first] else (stops.mergeSort (· ≥ ·)).toArray
  let initial := build ticks 0 ticks.size ticks.size
  (xs.foldr (admit slot limit) initial).collect []

private theorem scan_eq (xs : List A) :
    scan slot limit xs = xs.foldr (step slot limit) [] := by
  have loop (ys : List A) (b : Index A) (ok : b.Valid slot) (empty : b.rows = []) :
      let out := ys.foldr (admit slot limit) b
      out.Valid slot ∧ out.rows = ys.foldr (step slot limit) [] := by
    induction ys with
    | nil => exact ⟨ok,empty⟩
    | cons y ys ih =>
      obtain ⟨good,eq⟩ := admit_spec slot limit y ih.1
      exact ⟨good,by rw [List.foldr_cons,eq,ih.2,List.foldr_cons]⟩
  simp only [scan,collect_eq,List.append_nil]
  exact (loop xs _ (build_spec slot _ _ _ _).1 (build_spec slot _ _ _ _).2).2

end Index

private def chooseIndexed (xs : List A) : List A :=
  let start := ((xs.head?).map fun a => (slot a).start).getD 0
  let ordered := if xs.all (fun a => (slot a).start == start) then xs
    else xs.mergeSort fun a b => (slot a).start ≤ (slot b).start
  -- A short live prefix costs less to scan than building the stop index.
  if limit ≤ 32 then ordered.reverse.foldr (step slot limit) []
  else Index.scan slot limit ordered.reverse

@[csimp] private theorem choose_indexed : @choose = @chooseIndexed := by
  funext A slot limit xs
  simp only [choose,chooseIndexed,Index.scan_eq,ite_self]
  split
  · rename_i same
    have starts := List.all_eq_true.mp same
    rw [List.mergeSort_of_pairwise (List.pairwise_of_forall_mem_list (fun a ha b hb => by
      simp only [decide_eq_true_eq]
      rw [eq_of_beq (starts a ha),eq_of_beq (starts b hb)]; exact Nat.le_refl _))]
  · rfl

end Gamelib.Window.Admission.Internal
