import Gamelib.Core.Threshold.Basic
import Gamelib.Logic.Leaderboard.Index

/-! Binary search for inclusive rank ranges that keep ties together. -/

namespace Gamelib.Leaderboard

section RankRange
variable {J W : Type}

namespace Index

/-- Offset of the first row with rank at least n, or the board size. -/
def rankOffset (idx : Index J W) (n : Nat) :=
  Threshold.least (fun i => if h : i < idx.board.size then decide (n ≤ idx.board[i].rank)
    else true) idx.board.size

/-- Count players in an inclusive rank interval without copying the rows.
Reversed intervals and intervals containing only skipped ranks return zero. -/
def rankCount (idx : Index J W) (lo hi : Nat) :=
  idx.rankOffset (hi+1) - idx.rankOffset lo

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

theorem rankCount_eq (idx : Index J W)
    (sorted : idx.board.toList.Pairwise (fun a b => a.rank ≤ b.rank)) (lo hi : Nat) :
    idx.rankCount lo hi = (idx.ranks lo hi).length := by
  simp only [rankCount,ranks,page_eq,List.length_take,List.length_drop]
  have bound := (idx.offset_spec sorted (hi+1)).1
  omega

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
variable [DecidableEq W] [DecidableEq J] [Hashable J] [LE J] [DecidableLE J]
  [Std.IsLinearOrder J]

theorem ranks_eq (xs : List (J × W)) (lo hi : Nat) :
    (d.index xs).ranks lo hi = (d.rows xs).filter (fun r => lo ≤ r.rank && r.rank ≤ hi) := by
  rw [Index.ranks_eq _ (d.index_sorted xs),d.index_board]

theorem rankCount_eq (xs : List (J × W)) (lo hi : Nat) :
    (d.index xs).rankCount lo hi =
      ((d.rows xs).filter (fun r => lo ≤ r.rank && r.rank ≤ hi)).length := by
  rw [Index.rankCount_eq _ (d.index_sorted xs),d.ranks_eq]

end Direction
end RankRange

end Gamelib.Leaderboard
