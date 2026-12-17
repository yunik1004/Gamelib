import Gamelib.Logic.Leaderboard.Basic
import Gamelib.Core.Grouping.Memo

/-! Indexed lookups, neighboring pages and incremental score updates. -/

namespace Gamelib.Leaderboard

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
  firstByKey (fun x => x.1.player) Prod.snd (xs.zipIdx start)

private theorem offsets_eq (xs : List (Row I V)) (start : Nat) (i : I) :
    (offsets xs start)[i]? =
      (xs.findIdx? fun r => r.player == i).map (start + ·) := by
  induction xs generalizing start with
  | nil => simp [offsets,firstByKey]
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

theorem index_board (xs : List (I × V)) :
    (d.index xs).board.toList = d.rows xs := by
  simp [index,fromRows]

theorem index_sorted [Std.IsLinearOrder I] [Std.IsLinearOrder V] (xs : List (I × V)) :
    (d.index xs).board.toList.Pairwise (fun a b => a.rank ≤ b.rank) := by
  rw [d.index_board]
  exact d.sorted_ranks xs

theorem view_eq (xs : List (I × V)) (limit : Nat) (i : I) :
    (d.index xs).view limit i = d.view xs limit i := by
  simp [Index.view,Index.lookup_eq,Index.page_eq,index,fromRows,view]

end Direction

variable {I : Type} [DecidableEq I] [Hashable I] [LE I] [DecidableLE I]

abbrev index (xs : List (I × Int)) := higher.index xs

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
  | none => simp [(d.best_none_iff ys i).mp h]
  | some m =>
    obtain ⟨mem,win⟩ := (d.best_iff ys i m).mp h
    exact ⟨fun best w hw => d.favors_trans best (win w hw),fun all => all m mem⟩

omit [LE I] [DecidableLE I] [Std.IsLinearOrder I] [DecidableEq V] in
private theorem improves_iff (xs : List (I × V)) (i : I) (v : V) :
    d.improves (fun j => (d.best xs)[j]?) (i,v) ↔ ∀ w, (i,w) ∈ xs → ¬d.favors w v := by
  simp only [improves]
  cases h : (d.best xs)[i]? with
  | none => simp [(d.best_none_iff xs i).mp h]
  | some m =>
    obtain ⟨mem,win⟩ := (d.best_iff xs i m).mp h
    simp only [Option.elim_some,Bool.not_eq_true',← Bool.not_eq_true]
    exact ⟨fun no w hw le => no (d.favors_trans (win w hw) le),fun all => all m mem⟩

private theorem lookup_best (xs : List (I × V)) :
    (fun i => ((d.index xs).lookup i).map Row.points) = (fun i => (d.best xs)[i]?) := by
  funext i
  have same : (d.index xs).lookup i = (d.view xs 0 i).me :=
    congrArg View.me (d.view_eq xs 0 i)
  rw [same]
  cases h : (d.view xs 0 i).me with
  | none => exact ((d.best_none_iff xs i).mpr ((d.me_none _ _ _).mp h)).symm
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
        (fun prev => (d.favors_total v w).resolve_right (strict w prev)) (new w)⟩
  · rintro ⟨mem,win⟩
    by_cases earlier : (i,v) ∈ xs
    · exact .inl ⟨⟨earlier,fun w hw => win w (.inl hw)⟩,fun w hw => win w (.inr hw)⟩
    · refine .inr ⟨⟨mem.resolve_left earlier,fun w hw => win w (.inr hw)⟩,?_⟩
      intro w hw better
      have eq := d.favors_antisymm better (win w (.inl hw))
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
      exact (d.improves_iff xs i v).mp (List.mem_filter.mp b).2 v mem (d.favors_refl v)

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
    d.fromRows (rankSorted (retained.merge fresh d.before))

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
    simp [d.index_board,d.rows_eq,List.map_map,scored,Function.comp_def]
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

end Gamelib.Leaderboard
