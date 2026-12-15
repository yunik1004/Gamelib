import Gamelib.Core.Threshold
import Std.Data.HashMap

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

private theorem refl (v : V) : d.favors v v := by
  cases d <;> simp [favors,Std.le_refl]

private theorem total (x y : V) : d.favors x y ∨ d.favors y x := by
  cases d <;> simp only [favors,decide_eq_true_eq] <;> exact Std.le_total

private theorem trans {x y z : V} (a : d.favors x y) (b : d.favors y z) : d.favors x z := by
  cases d <;> simp only [favors,decide_eq_true_eq] at *
  · exact Std.le_trans b a
  · exact Std.le_trans a b

private theorem antisymm {x y : V} (a : d.favors x y) (b : d.favors y x) : x = y := by
  cases d <;> simp only [favors,decide_eq_true_eq] at *
  · exact Std.le_antisymm b a
  · exact Std.le_antisymm a b

variable [DecidableEq I] [Hashable I]

private def add (x : I × V) (scores : Std.HashMap I V) :=
  scores.insert x.1 (scores[x.1]?.elim x.2 fun v => if d.favors x.2 v then x.2 else v)

/-- Keep each player’s best submitted value in the original units. -/
def best (xs : List (I × V)) := xs.foldr d.add (∅ : Std.HashMap I V)

omit [Std.IsLinearOrder V] in
private theorem absent (xs : List (I × V)) (i : I) :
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
        have miss := (d.absent xs i).mp h
        simp [add,h,miss]
        rw [eq_comm]
        exact ⟨fun eq => ⟨eq,eq ▸ d.refl _⟩,And.left⟩
      | some m =>
        obtain ⟨mem,upper⟩ := (ih m).mp h
        simp only [add,Std.HashMap.getElem?_insert,beq_self_eq_true,ite_true,h,
          Option.elim_some,Option.some.injEq,List.mem_cons,Prod.mk.injEq,true_and]
        have better (a : V) (ha : a = n ∨ (i,a) ∈ xs) (an : d.favors v n)
            (am : d.favors v m) : d.favors v a := by
          rcases ha with rfl | ha
          · exact an
          · exact d.trans am (upper a ha)
        split
        · rename_i win
          constructor
          · rintro rfl
            exact ⟨.inl rfl,fun a ha => better a ha (d.refl _) win⟩
          · rintro ⟨rfl|hv,le⟩
            · rfl
            exact d.antisymm (d.trans win (upper v hv)) (le n (.inl rfl))
        · rename_i lose
          have win := (d.total n m).resolve_left lose
          constructor
          · rintro rfl
            exact ⟨.inr mem,fun a ha => better a ha win (d.refl _)⟩
          · rintro ⟨hv,le⟩
            apply d.antisymm _ (le m (.inr mem))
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
private theorem ordered_nodup (l : List (I × V)) : (d.ordered l).Nodup :=
  List.Pairwise.imp (fun h eq => h (congrArg Prod.fst eq))
    (List.pairwise_map.mp (d.unique l))

variable [Std.IsLinearOrder I]

omit [DecidableEq I] [Hashable I] in
private theorem before_antisymm (a b : I × V) (ab : d.before a b) (ba : d.before b a) :
    a = b := by
  simp [before] at ab ba
  apply Prod.ext
  · apply Std.le_antisymm <;> grind
  · exact d.antisymm ab.1 ba.1

omit [DecidableEq I] [Hashable I] in
private theorem before_trans (a b c : I × V) :
    d.before a b → d.before b c → d.before a c := by
  simp only [before,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  rintro ⟨ab,i⟩ ⟨bc,j⟩
  refine ⟨d.trans ab bc,?_⟩
  cases rev : d.favors c.2 a.2 with
  | false => exact .inl rfl
  | true =>
    have ba := d.trans bc rev
    have cb := d.trans rev ab
    exact .inr (Std.le_trans (i.resolve_left (by simp [ba])) (j.resolve_left (by simp [cb])))

omit [DecidableEq I] [Hashable I] in
private theorem before_total (a b : I × V) :
    (d.before a b || d.before b a) = true := by
  have h : a.1 ≤ b.1 ∨ b.1 ≤ a.1 := Std.le_total
  have := d.total a.2 b.2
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

/-- Keep one personal best per player and assign ranks in one pass after sorting. -/
def rows (xs : List (I × V)) : List (Row I V) :=
  number (fun _ => 1) 1 [] (d.ordered xs)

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
      · simp at h; subst a; exact d.refl _
    have next (a) (ha : a ∈ pre ++ [x]) (b) (hb : b ∈ xs) : d.favors a.2 b.2 :=
      d.trans (before a ha) (top b hb)
    have first : place x.2 = d.rank board x.2 := by
      have none := (List.filter_eq_nil_iff (p := fun a : I × V => !d.favors x.2 a.2)
        (l := xs)).mpr fun a ha => by simp [top a ha]
      rw [correct x (by simp)]
      simp [rank,split,List.filter_append,none,d.refl]
    let f := fun v => if v = x.2 then place x.2 else pre.length+1+1
    have ok (b) (hb : b ∈ xs) : f b.2 = d.rank (pre ++ [x]) b.2 := by
      by_cases tie : b.2 = x.2
      · simp [f,tie,correct x (by simp),rank,List.filter_append,d.refl]
      have lt := top b hb
      have all := (List.filter_eq_self (p := fun a : I × V => !d.favors b.2 a.2)
        (l := pre ++ [x])).mpr fun a ha => by
          simp only [Bool.not_eq_true']
          exact Bool.eq_false_iff.mpr fun bad => tie (d.antisymm (d.trans bad (before a ha)) lt)
      rw [rank,all]
      simp [f,tie]
    rw [number]
    have step := ih (pre ++ [x]) f (⟨x.1,x.2,place x.2⟩ :: acc) eq next tail ok
    simp [f,scored,first] at step ⊢
    exact step

theorem rows_eq (xs : List (I × V)) :
    d.rows xs = (d.ordered xs).map (d.scored (d.ordered xs)) := by
  have weak := (d.sorted xs).imp (S := fun x y => d.favors x.2 y.2) (by
    intro a b h
    simp [before] at h
    exact h.1)
  exact d.number_eq _ [] _ (fun _ => 1) [] (by simp) (by simp) weak (by simp [rank])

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
  rw [← d.absent]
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

/-- A fixed board indexed by player ID. Offsets are zero-based display
positions, which can differ from competition ranks even for adjacent rows. -/
structure Index (I : Type) (V : Type := Int) where
  private mk ::
  direction : Direction
  board : Array (Row I V)
  position : I → Option Nat
  correct : ∀ [DecidableEq I] (i : I),
    position i = board.toList.findIdx? (fun r => r.player == i)

namespace Index

variable {I V : Type} [DecidableEq I] [Hashable I]

private def offsets (xs : List (Row I V)) (start : Nat) :=
  (xs.zipIdx start).foldr (fun x m => m.insert x.1.player x.2) (∅ : Std.HashMap I Nat)

private theorem offsets_eq (xs : List (Row I V)) (start : Nat) (i : I) :
    (offsets xs start)[i]? =
      (xs.findIdx? fun r => r.player == i).map (start + ·) := by
  induction xs generalizing start with
  | nil => simp [offsets]
  | cons x xs ih =>
    rw [List.findIdx?_cons]
    change ((offsets xs (start+1)).insert x.player start)[i]? = _
    rw [Std.HashMap.getElem?_insert,ih]
    split
    · simp
    · simp only [Option.map_map,Function.comp_def]
      congr 1
      funext j
      omega

/-- Take up to count rows, starting at offset. Keep the global ranks. -/
def page (idx : Index I V) (offset count : Nat) :=
  (idx.board.extract offset (offset+count)).toList

omit [DecidableEq I] [Hashable I] in
theorem page_eq (idx : Index I V) (offset count : Nat) :
    idx.page offset count = (idx.board.toList.drop offset).take count := by
  simp [page,Array.toList_extract]

def lookup (idx : Index I V) (i : I) :=
  (idx.position i).bind fun pos => idx.board[pos]?

omit [Hashable I] in
theorem lookup_eq (idx : Index I V) (i : I) :
    idx.lookup i = idx.board.toList.find? (fun r => r.player == i) := by
  rw [lookup,idx.correct,List.find?_eq_bind_findIdx?_getElem?]
  simp

def view (idx : Index I V) (limit : Nat) (i : I) : View I V :=
  ⟨idx.page 0 limit,idx.lookup i⟩

/-- Return the player and up to radius rows on either side. Clip both
ends independently. An absent player has no window. -/
def around (idx : Index I V) (i : I) (radius : Nat) :=
  (idx.position i).map fun pos => idx.page (pos-radius) (min pos radius + 1 + radius)

omit [Hashable I] in
theorem around_player (idx : Index I V) (i : I) (radius pos : Nat)
    (atPos : idx.position i = some pos) :
    ∃ window row, idx.around i radius = some window ∧
      window[min pos radius]? = some row ∧ row.player = i ∧ idx.lookup i = some row := by
  have found := atPos
  rw [idx.correct,List.findIdx?_eq_some_iff_getElem] at found
  obtain ⟨bound,hit,_⟩ := found
  refine ⟨_,idx.board.toList[pos],by rw [around,atPos]; rfl,?_,eq_of_beq hit,?_⟩
  · dsimp only
    rw [page_eq,List.getElem?_take_of_lt (by omega),List.getElem?_drop,
      show pos - radius + min pos radius = pos by omega,List.getElem?_eq_getElem bound]
  · rw [lookup,atPos,Option.bind_some,← Array.getElem?_toList,List.getElem?_eq_getElem bound]

end Index

namespace Direction
variable {I V : Type} [idEq : DecidableEq I] [Hashable I] [LE I] [DecidableLE I]
  [LE V] [DecidableLE V] [DecidableEq V] (d : Direction)

private def fromRows (board : List (Row I V)) : Index I V :=
  let table := Index.offsets board 0
  { direction := d
    board := board.toArray
    position := fun i => table[i]?
    correct := by
      intro dec i
      have eq : dec = idEq := Subsingleton.elim _ _
      subst dec
      simp [table,Index.offsets_eq] }

/-- Build the sorted rows and player offsets once for a batch of queries. -/
def index (xs : List (I × V)) := d.fromRows (d.rows xs)

theorem view_eq (xs : List (I × V)) (limit : Nat) (i : I) :
    (d.index xs).view limit i = d.view xs limit i := by
  simp [Index.view,Index.lookup_eq,Index.page_eq,index,fromRows,view]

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
abbrev index (xs : List (I × Int)) := higher.index xs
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
variable {I V : Type} [DecidableEq I] [Hashable I] [LE I] [DecidableLE I]
  [LE V] [DecidableLE V] [DecidableEq V] (d : Direction)

private def keep (other : I → Option V) (x : I × V) :=
  (other x.1).elim true (fun v => d.favors x.2 v)

private def improves (old : I → Option V) (x : I × V) :=
  (old x.1).elim true (fun v => !d.favors v x.2)

variable [Std.IsLinearOrder V] [Std.IsLinearOrder I]

omit [LE I] [DecidableLE I] [Std.IsLinearOrder I] [DecidableEq V] in
private theorem keep_iff (ys : List (I × V)) (i : I) (v : V) :
    d.keep (fun j => (d.best ys)[j]?) (i,v) ↔ ∀ w, (i,w) ∈ ys → d.favors v w := by
  simp only [keep]
  cases h : (d.best ys)[i]? with
  | none => simp [(d.absent ys i).mp h]
  | some m =>
    obtain ⟨mem,win⟩ := (d.best_iff ys i m).mp h
    exact ⟨fun best w hw => d.trans best (win w hw),fun all => all m mem⟩

omit [LE I] [DecidableLE I] [Std.IsLinearOrder I] [DecidableEq V] in
private theorem improves_iff (xs : List (I × V)) (i : I) (v : V) :
    d.improves (fun j => (d.best xs)[j]?) (i,v) ↔ ∀ w, (i,w) ∈ xs → ¬d.favors w v := by
  simp only [improves]
  cases h : (d.best xs)[i]? with
  | none => simp [(d.absent xs i).mp h]
  | some m =>
    obtain ⟨mem,win⟩ := (d.best_iff xs i m).mp h
    simp only [Option.elim_some,Bool.not_eq_true',← Bool.not_eq_true]
    exact ⟨fun no w hw le => no (d.trans (win w hw) le),fun all => all m mem⟩

private theorem lookup_best (xs : List (I × V)) :
    (fun i => ((d.index xs).lookup i).map Row.points) = (fun i => (d.best xs)[i]?) := by
  funext i
  have same : (d.index xs).lookup i = (d.view xs 0 i).me :=
    congrArg View.me (d.view_eq xs 0 i)
  rw [same]
  cases h : (d.view xs 0 i).me with
  | none => exact ((d.absent xs i).mpr ((d.me_none _ _ _).mp h)).symm
  | some r => exact (d.me_some h).2.1.symm

omit [Std.IsLinearOrder I] in
private theorem selected (xs ys : List (I × V)) (i : I) (v : V) :
    ((i,v) ∈ d.ordered xs ∧ d.keep (fun j => (d.best ys)[j]?) (i,v)) ∨
    ((i,v) ∈ d.ordered ys ∧ d.improves (fun j => (d.best xs)[j]?) (i,v)) ↔
    (i,v) ∈ d.ordered (xs ++ ys) := by
  simp only [mem_ordered,keep_iff,improves_iff,List.mem_append]
  constructor
  · rintro (⟨⟨mem,old⟩,other⟩|⟨⟨mem,new⟩,strict⟩)
    · exact ⟨.inl mem,fun w hw => hw.elim (old w) (other w)⟩
    · exact ⟨.inr mem,fun w hw => hw.elim
        (fun prev => (d.total v w).resolve_right (strict w prev)) (new w)⟩
  · rintro ⟨mem,win⟩
    by_cases earlier : (i,v) ∈ xs
    · exact .inl ⟨⟨earlier,fun w hw => win w (.inl hw)⟩,fun w hw => win w (.inr hw)⟩
    · refine .inr ⟨⟨mem.resolve_left earlier,fun w hw => win w (.inr hw)⟩,?_⟩
      intro w hw better
      have eq := d.antisymm better (win w (.inl hw))
      exact earlier (eq ▸ hw)

private theorem merged (xs ys : List (I × V)) :
    ((d.ordered xs).filter (d.keep (fun j => (d.best ys)[j]?))).merge
      ((d.ordered ys).filter (d.improves (fun j => (d.best xs)[j]?))) d.before =
      d.ordered (xs ++ ys) := by
  refine List.Perm.eq_of_pairwise (le := fun x y => d.before x y = true) ?_ ?_
    (d.sorted (xs ++ ys)) ?_
  · exact fun a b _ _ => d.before_antisymm a b
  · exact List.pairwise_merge d.before_trans d.before_total _ _
      ((d.sorted xs).filter _) ((d.sorted ys).filter _)
  · apply (List.merge_perm_append _).trans
    apply (List.perm_ext_iff_of_nodup _ (d.ordered_nodup _)).mpr
    · rintro ⟨i,v⟩
      simp only [List.mem_append,List.mem_filter]
      exact d.selected xs ys i v
    · apply List.nodup_append.mpr
      refine ⟨(d.ordered_nodup xs).sublist List.filter_sublist,
        (d.ordered_nodup ys).sublist List.filter_sublist,?_⟩
      rintro ⟨i,v⟩ a _ b rfl
      have mem := ((d.mem_ordered xs i v).mp (List.mem_filter.mp a).1).1
      exact (d.improves_iff xs i v).mp (List.mem_filter.mp b).2 v mem (d.refl v)

end Direction

section Update
variable {P V : Type} [DecidableEq P] [Hashable P] [LE P] [DecidableLE P]
  [LE V] [DecidableLE V] [DecidableEq V]

/-- Merge new personal bests into the current order. Return the existing
index when the batch contains no new player or strict improvement. -/
def Index.update (idx : Index P V) (batch : List (P × V)) : Index P V :=
  let d := idx.direction
  let bests := d.best batch
  let fresh := (bests.toList.mergeSort d.before).filter
    (d.improves fun i => (idx.lookup i).map Row.points)
  if fresh.isEmpty then idx
  else
    let old := idx.board.toList.map fun r => (r.player,r.points)
    let retained := old.filter (d.keep fun i => bests[i]?)
    d.fromRows (Direction.number (fun _ => 1) 1 [] (retained.merge fresh d.before))

variable [Std.IsLinearOrder P] [Std.IsLinearOrder V] (d : Direction)

private theorem unchanged_order (xs ys : List (P × V))
    (same : ((d.ordered ys).filter (d.improves fun i => (d.best xs)[i]?)).isEmpty) :
    d.ordered (xs ++ ys) = d.ordered xs := by
  have empty := List.isEmpty_iff.mp same
  have right (l : List (P × V)) : l.merge [] d.before = l := by simp
  rw [← d.merged xs ys,empty,right]
  apply List.filter_eq_self.mpr
  rintro ⟨i,v⟩ mem
  have win := (d.mem_ordered xs i v).mp mem
  simp only [Direction.keep]
  cases h : (d.best ys)[i]? with
  | none => rfl
  | some m =>
    have submit := (d.best_iff ys i m).mp h
    have bad := List.filter_eq_nil_iff.mp empty (i,m) ((d.mem_ordered ys i m).mpr submit)
    have prev := (d.best_iff xs i v).mpr win
    simpa [Direction.improves,prev] using bad

/-- All indexed queries after an update agree with rebuilding from the full history. -/
theorem Direction.update_eq (xs ys : List (P × V)) :
    (d.index xs).update ys = d.index (xs ++ ys) := by
  have old : (d.index xs).board.toList.map (fun r => (r.player,r.points)) = d.ordered xs := by
    simp [index,fromRows,d.rows_eq,List.map_map,scored,Function.comp_def]
  unfold Index.update
  change (if ((d.ordered ys).filter (d.improves fun i =>
    ((d.index xs).lookup i).map Row.points)).isEmpty then _ else _) = _
  simp only [show (d.index xs).direction = d from rfl,d.lookup_best,old,
    show (d.best ys).toList.mergeSort d.before = d.ordered ys from rfl,d.merged]
  split
  · rename_i same
    unfold index rows
    rw [unchanged_order d xs ys same]
  · rfl

end Update

section RankRange
variable {J W : Type}

namespace Index

/-- Offset of the first row with rank at least n, or the board size. -/
def rankOffset (idx : Index J W) (n : Nat) :=
  Threshold.least (fun i => if h : i < idx.board.size then decide (n ≤ idx.board[i].rank)
    else true) idx.board.size

/-- Inclusive competition ranks. Both boundaries keep entire ties. -/
def ranks (idx : Index J W) (lo hi : Nat) :=
  let start := idx.rankOffset lo
  idx.page start (idx.rankOffset (hi+1) - start)

private theorem offset_spec (idx : Index J W)
    (sorted : idx.board.toList.Pairwise (fun a b => a.rank ≤ b.rank)) (n : Nat) :
    idx.rankOffset n ≤ idx.board.toList.length ∧
    ∀ i (hi : i < idx.board.toList.length),
      idx.rankOffset n ≤ i ↔ n ≤ idx.board.toList[i].rank := by
  let P := fun j => ∀ h : j < idx.board.toList.length, n ≤ idx.board.toList[j].rank
  have mono : ∀ {a b}, P a → a ≤ b → P b := by
    intro a b ha ab hb
    rcases Nat.eq_or_lt_of_le ab with rfl | lt
    · exact ha hb
    · exact Nat.le_trans (ha (by omega))
        (List.pairwise_iff_getElem.mp sorted a b (by omega) hb lt)
  unfold rankOffset
  have spec := Threshold.least_spec
    (fun i => if h : i < idx.board.size then decide (n ≤ idx.board[i].rank) else true)
    P (by
      intro j
      simp only [P,Array.length_toList,Array.getElem_toList]
      split
      · rename_i h
        exact ⟨fun pass _ => of_decide_eq_true pass,fun pass => decide_eq_true (pass h)⟩
      · rename_i h
        exact ⟨fun _ lt => (h lt).elim,fun _ => rfl⟩) mono idx.board.size
    (by simp [P])
  refine ⟨spec.2 _ (by simp [P]),fun i hi => ?_⟩
  exact ⟨fun h => mono spec.1 h hi, fun h => spec.2 i (fun _ => h)⟩

private theorem filter_cut {α : Type} (l : List α) (p : α → Bool) (n : Nat)
    (cut : ∀ i (h : i < l.length), p l[i] ↔ i < n) :
    l.filter p = l.take n := by
  have left : (l.take n).filter p = l.take n := by
    apply List.filter_eq_self.mpr
    intro a mem
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp mem
    rw [List.getElem_take,cut]
    simp at h
    omega
  have right : (l.drop n).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a mem
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp mem
    rw [List.getElem_drop,cut]
    omega
  calc
    _ = (l.take n ++ l.drop n).filter p := by rw [List.take_append_drop]
    _ = _ := by rw [List.filter_append,left,right,List.append_nil]

theorem rankOffset_eq (idx : Index J W)
    (sorted : idx.board.toList.Pairwise (fun a b => a.rank ≤ b.rank)) (n : Nat) :
    idx.rankOffset n = (idx.board.toList.filter fun r => r.rank < n).length := by
  obtain ⟨bound,cut⟩ := idx.offset_spec sorted n
  rw [filter_cut _ _ (idx.rankOffset n),List.length_take,Nat.min_eq_left bound]
  intro i hi
  simp only [decide_eq_true_eq,← Nat.not_le,cut i hi]

theorem ranks_eq (idx : Index J W)
    (sorted : idx.board.toList.Pairwise (fun a b => a.rank ≤ b.rank)) (lo hi : Nat) :
    idx.ranks lo hi = idx.board.toList.filter (fun r => lo ≤ r.rank && r.rank ≤ hi) := by
  let l := idx.board.toList
  let p := fun r : Row J W => decide (lo ≤ r.rank)
  have low : l.filter p = l.drop (idx.rankOffset lo) := by
    have left : (l.take (idx.rankOffset lo)).filter p = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a mem
      obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp mem
      rw [List.getElem_take]
      simp only [l,p,decide_eq_true_eq,← (idx.offset_spec sorted lo).2]
      simp at h
      omega
    have right : (l.drop (idx.rankOffset lo)).filter p = l.drop (idx.rankOffset lo) := by
      apply List.filter_eq_self.mpr
      intro a mem
      obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp mem
      rw [List.getElem_drop]
      simp only [l,p,decide_eq_true_eq,← (idx.offset_spec sorted lo).2]
      omega
    conv => lhs; rw [← List.take_append_drop (idx.rankOffset lo) l,List.filter_append,left,right]
    rfl
  unfold ranks
  rw [page_eq,← filter_cut _ (fun r => decide (r.rank ≤ hi))]
  · rw [← low,List.filter_filter]
    simp [p,l,Bool.and_comm]
  · intro i h
    rw [List.getElem_drop,decide_eq_true_eq]
    have upper := (idx.offset_spec sorted (hi+1)).2 (idx.rankOffset lo+i) (by
      simp only [List.length_drop] at h
      omega)
    omega

end Index

namespace Direction
variable [LE W] [DecidableLE W] [Std.IsLinearOrder W] (d : Direction)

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
    | true => simp [d.trans better h]
  have le := List.length_filter_le (ahead x) (board.filter (ahead y))
  rw [eq] at le
  exact Nat.add_le_add_right le 1

variable [DecidableEq W] [DecidableEq J] [Hashable J] [LE J] [DecidableLE J]
  [Std.IsLinearOrder J]

theorem sorted_ranks (xs : List (J × W)) :
    (d.rows xs).Pairwise (fun a b => a.rank ≤ b.rank) := by
  rw [d.rows_eq]
  exact (d.sorted xs).map _ fun _ _ h => d.rank_mono _ (Bool.and_eq_true_iff.mp h).1

theorem ranks_eq (xs : List (J × W)) (lo hi : Nat) :
    (d.index xs).ranks lo hi = (d.rows xs).filter (fun r => lo ≤ r.rank && r.rank ≤ hi) := by
  have board : (d.index xs).board.toList = d.rows xs := by simp [index,fromRows]
  rw [Index.ranks_eq _ (board.symm ▸ d.sorted_ranks xs),board]

end Direction
end RankRange
end Gamelib.Leaderboard
