import Std.Data.HashMap

/-! Personal bests, display order, competition ranks and direct player views. -/

namespace Gamelib.Leaderboard

/-- IDs order tied rows without changing their rank. -/
structure Row (I : Type) (V : Type := Int) where
  player : I
  points : V
  rank : Nat
  deriving Repr, DecidableEq

structure View (I : Type) (V : Type := Int) where
  top : List (Row I V)
  me : Option (Row I V)
  deriving Repr, DecidableEq

inductive Direction where
  | higher
  | lower
  deriving Repr, DecidableEq

export Direction (higher lower)

namespace Direction

variable {V I : Type} [LE V] [DecidableLE V] (d : Direction)

/-- The first value is at least as good as the second, including ties. -/
def favors (x y : V) : Bool :=
  match d with
  | .higher => decide (y ≤ x)
  | .lower => decide (x ≤ y)

variable [Std.IsLinearOrder V]

theorem favors_refl (v : V) : d.favors v v := by
  cases d <;> simp [favors,Std.le_refl]

theorem favors_total (x y : V) : d.favors x y ∨ d.favors y x := by
  cases d <;> simp only [favors,decide_eq_true_eq] <;> exact Std.le_total

theorem favors_trans {x y z : V} (a : d.favors x y) (b : d.favors y z) : d.favors x z := by
  cases d <;> simp only [favors,decide_eq_true_eq] at *
  · exact Std.le_trans b a
  · exact Std.le_trans a b

theorem favors_antisymm {x y : V} (a : d.favors x y) (b : d.favors y x) : x = y := by
  cases d <;> simp only [favors,decide_eq_true_eq] at *
  · exact Std.le_antisymm b a
  · exact Std.le_antisymm a b

variable [DecidableEq I] [Hashable I]

private def add (x : I × V) (scores : Std.HashMap I V) :=
  scores.insert x.1 (scores[x.1]?.elim x.2 fun v => if d.favors x.2 v then x.2 else v)

/-- Keep each player’s best submitted value in the original units. -/
def best (xs : List (I × V)) := xs.foldr d.add (∅ : Std.HashMap I V)

omit [Std.IsLinearOrder V] in
theorem best_none_iff (xs : List (I × V)) (i : I) :
    (d.best xs)[i]? = none ↔ ∀ v, (i,v) ∉ xs := by
  induction xs with
  | nil => simp [best]
  | cons x xs ih =>
    obtain ⟨j,n⟩ := x
    change (d.add (j,n) (d.best xs))[i]? = none ↔ _
    by_cases eq : j = i
    · subst j
      simp [add]
      exact ⟨n,by simp⟩
    · rw [add,Std.HashMap.getElem?_insert,ite_eq_right (by simp [eq]),ih]; simp [Ne.symm eq]

theorem best_iff (xs : List (I × V)) (i : I) (v : V) :
    (d.best xs)[i]? = some v ↔ (i,v) ∈ xs ∧ ∀ w, (i,w) ∈ xs → d.favors v w := by
  induction xs generalizing v with
  | nil => simp [best]
  | cons x xs ih =>
    obtain ⟨j,n⟩ := x
    change (d.add (j,n) (d.best xs))[i]? = some v ↔ _
    by_cases eq : j = i
    · subst j
      cases h : (d.best xs)[i]? with
      | none =>
        have miss := (d.best_none_iff xs i).mp h
        simp [add,h,miss]
        rw [eq_comm]
        exact ⟨fun eq => ⟨eq,eq ▸ d.favors_refl _⟩,And.left⟩
      | some m =>
        obtain ⟨mem,upper⟩ := (ih m).mp h
        simp only [add,Std.HashMap.getElem?_insert,beq_self_eq_true,ite_true,h,
          Option.elim_some,Option.some.injEq,List.mem_cons,Prod.mk.injEq,true_and]
        have better (a : V) (ha : a = n ∨ (i,a) ∈ xs) (an : d.favors v n)
            (am : d.favors v m) : d.favors v a := by
          rcases ha with rfl | ha
          · exact an
          · exact d.favors_trans am (upper a ha)
        split
        · rename_i win
          constructor
          · rintro rfl
            exact ⟨.inl rfl,fun a ha => better a ha (d.favors_refl _) win⟩
          · rintro ⟨rfl|hv,le⟩
            · rfl
            exact d.favors_antisymm (d.favors_trans win (upper v hv)) (le n (.inl rfl))
        · rename_i lose
          have win := (d.favors_total n m).resolve_left lose
          constructor
          · rintro rfl
            exact ⟨.inr mem,fun a ha => better a ha win (d.favors_refl _)⟩
          · rintro ⟨hv,le⟩
            apply d.favors_antisymm _ (le m (.inr mem))
            rcases hv with rfl|hv
            · exact win
            · exact upper v hv
    · rw [add,Std.HashMap.getElem?_insert,ite_eq_right (by simp [eq]),ih]; simp [Ne.symm eq]

variable [LE I] [DecidableLE I]

def before (x y : I × V) : Bool :=
  d.favors x.2 y.2 && (!d.favors y.2 x.2 || decide (x.1 ≤ y.1))

def ordered (xs : List (I × V)) := (d.best xs).toList.mergeSort d.before

theorem mem_ordered (xs : List (I × V)) (i : I) (v : V) :
    (i,v) ∈ d.ordered xs ↔ (i,v) ∈ xs ∧ ∀ w, (i,w) ∈ xs → d.favors v w := by
  rw [ordered,(List.mergeSort_perm _ _).mem_iff,Std.HashMap.mem_toList_iff_getElem?_eq_some,
    best_iff]

omit [Std.IsLinearOrder V] in
theorem unique (xs : List (I × V)) : ((d.ordered xs).map Prod.fst).Nodup := by
  rw [ordered,((List.mergeSort_perm _ _).map Prod.fst).nodup_iff]
  apply List.pairwise_map.mpr
  exact Std.HashMap.distinct_keys_toList.imp (by simp)

omit [Std.IsLinearOrder V] in
theorem ordered_nodup (l : List (I × V)) : (d.ordered l).Nodup :=
  List.Pairwise.imp (fun h eq => h (congrArg Prod.fst eq))
    (List.pairwise_map.mp (d.unique l))

variable [Std.IsLinearOrder I]

omit [DecidableEq I] [Hashable I] in
theorem before_antisymm (a b : I × V) (ab : d.before a b) (ba : d.before b a) :
    a = b := by
  simp [before] at ab ba
  apply Prod.ext
  · apply Std.le_antisymm <;> grind
  · exact d.favors_antisymm ab.1 ba.1

omit [DecidableEq I] [Hashable I] in
theorem before_trans (a b c : I × V) :
    d.before a b → d.before b c → d.before a c := by
  simp only [before,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  rintro ⟨ab,i⟩ ⟨bc,j⟩
  refine ⟨d.favors_trans ab bc,?_⟩
  cases rev : d.favors c.2 a.2 with
  | false => exact .inl rfl
  | true =>
    have ba := d.favors_trans bc rev
    have cb := d.favors_trans rev ab
    exact .inr (Std.le_trans (i.resolve_left (by simp [ba])) (j.resolve_left (by simp [cb])))

omit [DecidableEq I] [Hashable I] in
theorem before_total (a b : I × V) :
    (d.before a b || d.before b a) = true := by
  have h : a.1 ≤ b.1 ∨ b.1 ≤ a.1 := Std.le_total
  have := d.favors_total a.2 b.2
  simp only [before,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  grind

theorem sorted (xs : List (I × V)) : (d.ordered xs).Pairwise (fun x y => d.before x y) := by
  apply List.pairwise_mergeSort
  · exact d.before_trans
  · exact d.before_total

/-- Competition ranking skips one place for every player ahead of a tie. -/
def rank (board : List (I × V)) (points : V) :=
  (board.filter fun x => !d.favors points x.2).length + 1

variable [DecidableEq V]

private def number (place : V → Nat) (position : Nat) (acc : List (Row I V)) :
    List (I × V) → List (Row I V)
  | [] => acc.reverse
  | x :: xs =>
    let n := place x.2
    number (fun v => if v = x.2 then n else position+1) (position+1)
      (⟨x.1,x.2,n⟩ :: acc) xs

/-- Assign competition ranks to an already sorted list. Adjacent equal
values share a rank. The caller supplies one row per player in display order. -/
def _root_.Gamelib.Leaderboard.rankSorted (board : List (I × V)) : List (Row I V) :=
  number (fun _ => 1) 1 [] board

/-- Keep one personal best per player and assign ranks in one pass after sorting. -/
def rows (xs : List (I × V)) : List (Row I V) :=
  rankSorted (d.ordered xs)

def scored (board : List (I × V)) (x : I × V) : Row I V :=
  ⟨x.1,x.2,d.rank board x.2⟩

omit [DecidableEq I] [Hashable I] [LE I] [DecidableLE I] [Std.IsLinearOrder I] in
private theorem number_eq (board pre rest : List (I × V)) (place : V → Nat)
    (acc : List (Row I V)) (split : board = pre ++ rest)
    (prior : ∀ x ∈ pre, ∀ y ∈ rest, d.favors x.2 y.2)
    (sorted : rest.Pairwise fun x y => d.favors x.2 y.2)
    (correct : ∀ x ∈ rest, place x.2 = d.rank pre x.2) :
    number place (pre.length+1) acc rest = acc.reverse ++ rest.map (d.scored board) := by
  induction rest generalizing pre place acc with
  | nil => simp [number]
  | cons x xs ih =>
    obtain ⟨top,tail⟩ := List.pairwise_cons.mp sorted
    have eq : board = (pre ++ [x]) ++ xs := by simp [split]
    have before (a) (ha : a ∈ pre ++ [x]) : d.favors a.2 x.2 := by
      rcases List.mem_append.mp ha with h|h
      · exact prior a h x (by simp)
      · simp at h; subst a; exact d.favors_refl _
    have next (a) (ha : a ∈ pre ++ [x]) (b) (hb : b ∈ xs) : d.favors a.2 b.2 :=
      d.favors_trans (before a ha) (top b hb)
    have first : place x.2 = d.rank board x.2 := by
      have none := (List.filter_eq_nil_iff (p := fun a : I × V => !d.favors x.2 a.2)
        (l := xs)).mpr fun a ha => by simp [top a ha]
      rw [correct x (by simp)]
      simp [rank,split,List.filter_append,none,d.favors_refl]
    let f := fun v => if v = x.2 then place x.2 else pre.length+1+1
    have ok (b) (hb : b ∈ xs) : f b.2 = d.rank (pre ++ [x]) b.2 := by
      by_cases tie : b.2 = x.2
      · simp [f,tie,correct x (by simp),rank,List.filter_append,d.favors_refl]
      have lt := top b hb
      have all := (List.filter_eq_self (p := fun a : I × V => !d.favors b.2 a.2)
        (l := pre ++ [x])).mpr fun a ha => by
          simp only [Bool.not_eq_true']
          exact Bool.eq_false_iff.mpr fun bad => tie (d.favors_antisymm (d.favors_trans bad (before a ha)) lt)
      rw [rank,all]
      simp [f,tie]
    rw [number]
    have step := ih (pre ++ [x]) f (⟨x.1,x.2,place x.2⟩ :: acc) eq next tail ok
    simp [f,scored,first] at step ⊢
    exact step

omit [DecidableEq I] [Hashable I] [LE I] [DecidableLE I] [Std.IsLinearOrder I] in
theorem rankSorted_eq (board : List (I × V))
    (sorted : board.Pairwise fun x y => d.favors x.2 y.2) :
    rankSorted board = board.map (d.scored board) :=
  d.number_eq _ [] _ (fun _ => 1) [] (by simp) (by simp) sorted (by simp [rank])

theorem rows_eq (xs : List (I × V)) :
    d.rows xs = (d.ordered xs).map (d.scored (d.ordered xs)) := by
  have weak := (d.sorted xs).imp (S := fun x y => d.favors x.2 y.2) (by
    intro a b h
    simp [before] at h
    exact h.1)
  exact d.rankSorted_eq _ weak

theorem rows_perm {xs ys : List (I × V)} (perm : xs.Perm ys) : d.rows xs = d.rows ys := by
  have same : (d.ordered xs).Perm (d.ordered ys) := by
    apply (List.perm_ext_iff_of_nodup (d.ordered_nodup _) (d.ordered_nodup _)).mpr
    rintro ⟨i,v⟩
    simp only [d.mem_ordered,perm.mem_iff]
  have eq := same.eq_of_pairwise (le := fun x y => d.before x y = true)
    (fun a b _ _ => d.before_antisymm a b) (d.sorted xs) (d.sorted ys)
  rw [d.rows_eq,d.rows_eq,eq]

theorem mem_rows (xs : List (I × V)) (r : Row I V) :
    r ∈ d.rows xs ↔ (r.player,r.points) ∈ d.ordered xs ∧ r.rank = d.rank (d.ordered xs) r.points := by
  rw [d.rows_eq]
  cases r
  simp [scored,eq_comm]
  grind

/-- The row limit may cut a tie. Look up the player on the full board. -/
def view (xs : List (I × V)) (limit : Nat) (player : I) : View I V :=
  let board := d.rows xs
  ⟨board.take limit,board.find? fun r => r.player == player⟩

theorem me_none (xs : List (I × V)) (limit : Nat) (i : I) :
    (d.view xs limit i).me = none ↔ ∀ v, (i,v) ∉ xs := by
  rw [← d.best_none_iff]
  simp only [view,List.find?_eq_none,beq_iff_eq,d.rows_eq,List.forall_mem_map,scored]
  cases h : (d.best xs)[i]? with
  | none =>
    simp
    intro j v mem eq
    subst j
    have hh := (List.mergeSort_perm _ _).mem_iff.mp mem
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some,h] at hh
    contradiction
  | some v =>
    have mem : (i,v) ∈ d.ordered xs :=
      (List.mergeSort_perm _ _).mem_iff.mpr (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h)
    simp
    exact ⟨v,mem⟩

theorem me_some {xs : List (I × V)} {limit : Nat} {i : I} {r : Row I V}
    (h : (d.view xs limit i).me = some r) :
    r.player = i ∧ (d.best xs)[i]? = some r.points ∧ r.rank = d.rank (d.ordered xs) r.points := by
  change (d.rows xs).find? (fun a => a.player == i) = some r at h
  have id := List.find?_some h
  have eq : r.player = i := eq_of_beq id
  obtain ⟨mem,pos⟩ := (d.mem_rows xs r).mp (List.mem_of_find?_eq_some h)
  rw [eq,d.mem_ordered] at mem
  exact ⟨eq,(d.best_iff _ _ _).mpr mem,pos⟩

end Direction

-- Integer point totals default to higher scores first.
variable {I : Type} [DecidableEq I] [Hashable I]

abbrev best (xs : List (I × Int)) := higher.best xs

theorem best_iff (xs : List (I × Int)) (i : I) (v : Int) :
    (best xs)[i]? = some v ↔ (i,v) ∈ xs ∧ ∀ w, (i,w) ∈ xs → w ≤ v := by
  simpa [Direction.favors] using higher.best_iff xs i v

variable [LE I] [DecidableLE I]

abbrev before (x y : I × Int) := higher.before x y
abbrev ordered (xs : List (I × Int)) := higher.ordered xs

theorem mem_ordered (xs : List (I × Int)) (i : I) (v : Int) :
    (i,v) ∈ ordered xs ↔ (i,v) ∈ xs ∧ ∀ w, (i,w) ∈ xs → w ≤ v := by
  simpa [Direction.favors] using higher.mem_ordered xs i v

theorem unique (xs : List (I × Int)) : ((ordered xs).map Prod.fst).Nodup := higher.unique xs

variable [Std.IsLinearOrder I]

theorem sorted (xs : List (I × Int)) : (ordered xs).Pairwise (fun x y => before x y) :=
  higher.sorted xs

abbrev rank (board : List (I × Int)) (points : Int) := higher.rank board points
abbrev scored (board : List (I × Int)) (x : I × Int) := higher.scored board x
abbrev rows (xs : List (I × Int)) := higher.rows xs
abbrev view (xs : List (I × Int)) (limit : Nat) (player : I) := higher.view xs limit player

theorem rows_eq (xs : List (I × Int)) :
    rows xs = (ordered xs).map (scored (ordered xs)) := higher.rows_eq xs

theorem rows_perm {xs ys : List (I × Int)} (perm : xs.Perm ys) : rows xs = rows ys :=
  higher.rows_perm perm

theorem mem_rows (xs : List (I × Int)) (r : Row I) :
    r ∈ rows xs ↔ (r.player,r.points) ∈ ordered xs ∧ r.rank = rank (ordered xs) r.points :=
  higher.mem_rows xs r

theorem me_none (xs : List (I × Int)) (limit : Nat) (i : I) :
    (view xs limit i).me = none ↔ ∀ v, (i,v) ∉ xs := higher.me_none xs limit i

theorem me_some {xs : List (I × Int)} {limit : Nat} {i : I} {r : Row I}
    (h : (view xs limit i).me = some r) :
    r.player = i ∧ (best xs)[i]? = some r.points ∧ r.rank = rank (ordered xs) r.points :=
  higher.me_some h

namespace Direction
variable {J W : Type} [LE W] [DecidableLE W] [Std.IsLinearOrder W] (d : Direction)

theorem rank_mono (board : List (J × W)) {x y : W} (better : d.favors x y) :
    d.rank board x ≤ d.rank board y := by
  let ahead := fun (v : W) (r : J × W) => !d.favors v r.2
  have eq : (board.filter (ahead y)).filter (ahead x) = board.filter (ahead x) := by
    rw [List.filter_filter]
    congr 1
    funext r
    unfold ahead
    cases h : d.favors y r.2 with
    | false => simp
    | true => simp [d.favors_trans better h]
  have le := List.length_filter_le (ahead x) (board.filter (ahead y))
  rw [eq] at le
  exact Nat.add_le_add_right le 1

variable [DecidableEq W] [DecidableEq J] [Hashable J] [LE J] [DecidableLE J]
  [Std.IsLinearOrder J]

theorem sorted_ranks (xs : List (J × W)) :
    (d.rows xs).Pairwise (fun a b => a.rank ≤ b.rank) := by
  rw [d.rows_eq]
  exact (d.sorted xs).map _ fun _ _ h => d.rank_mono _ (Bool.and_eq_true_iff.mp h).1

end Direction

end Gamelib.Leaderboard
