import Gamelib.Logic.Bands
import Gamelib.Logic.Leaderboard

namespace Gamelib.Leaderboard

variable {I V R : Type}

/-- Grant each matching reward in table order, visiting players in board order. -/
def grants (rows : List (Row I V)) (rules : List (Band R)) :=
  rows.flatMap fun r =>
    (rules.filter fun b => b.accepts r.rank).map fun b => (r.player,b.output)

theorem mem_grants (rows : List (Row I V)) (rules : List (Band R)) (player : I) (reward : R) :
    (player,reward) ∈ grants rows rules ↔
      ∃ r ∈ rows, r.player = player ∧ ∃ b ∈ rules, b.accepts r.rank ∧ b.output = reward := by
  simp only [grants,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq]
  grind

namespace Index
variable (idx : Index I V)

/-- Count qualifying players without materializing rows. A missing stop includes the tail. -/
def rewardCount (rule : Band R) :=
  (rule.stop.map (fun n => idx.rankOffset (max n rule.first))).getD idx.board.size - idx.rankOffset rule.first

/-- Sum the cost of every matching reward, including overlapping bonuses. -/
def rewardBudget (rules : List (Band R)) (cost : R → Nat) :=
  (rules.map fun b => idx.rewardCount b * cost b.output).sum

private def upper (b : Band R) (r : Row I V) :=
  match b.stop with
  | none => true
  | some n => decide (r.rank < max n b.first)

private theorem count_split (rows : List (Row I V)) (b : Band R) :
    (rows.filter (upper b)).length =
      (rows.filter (fun r => r.rank < b.first)).length +
      (rows.filter (fun r => b.accepts r.rank)).length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.filter_cons,decide_eq_true_eq]
    have cut : upper b r ↔ r.rank < b.first ∨ b.accepts r.rank := by
      cases h : b.stop <;> simp [upper,Band.accepts,h] <;> omega
    have excl : r.rank < b.first → ¬b.accepts r.rank := by
      simp [Band.accepts]
      omega
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> grind

theorem rewardCount_eq (sorted : idx.board.toList.Pairwise (fun a b => a.rank ≤ b.rank))
    (b : Band R) :
    idx.rewardCount b = (idx.board.toList.filter fun r => b.accepts r.rank).length := by
  have upper_eq : (b.stop.map (fun n => idx.rankOffset (max n b.first))).getD idx.board.size =
      (idx.board.toList.filter (upper b)).length := by
    cases h : b.stop with
    | none =>
      have all : idx.board.toList.filter (upper b) = idx.board.toList :=
        List.filter_eq_self.mpr fun _ _ => by simp [upper,h]
      simp [all]
    | some n => unfold upper; simp [rankOffset_eq idx sorted,h]
  rw [rewardCount,upper_eq,count_split,rankOffset_eq idx sorted,Nat.add_sub_cancel_left]

private theorem grants_cons (rows : List (Row I V)) (b : Band R) (rules : List (Band R))
    (cost : R → Nat) :
    ((grants rows (b :: rules)).map (fun g => cost g.2)).sum =
      (rows.filter fun r => b.accepts r.rank).length * cost b.output +
      ((grants rows rules).map (fun g => cost g.2)).sum := by
  unfold grants
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,ih]
    cases h : b.accepts r.rank <;>
      simp only [List.filter_cons,h,
        Bool.false_eq_true,ite_false,ite_true,List.length_cons,List.map_cons,List.sum_cons,
        Nat.succ_mul] <;> omega

theorem rewardBudget_eq (sorted : idx.board.toList.Pairwise (fun a b => a.rank ≤ b.rank))
    (rules : List (Band R)) (cost : R → Nat) :
    idx.rewardBudget rules cost =
      ((grants idx.board.toList rules).map (fun g => cost g.2)).sum := by
  induction rules with
  | nil =>
    simp [rewardBudget,grants]
    induction idx.board.toList <;> simp_all
  | cons b rules ih =>
    rw [grants_cons,← ih,← idx.rewardCount_eq sorted b]
    rfl

end Index

namespace Direction
variable [DecidableEq I] [Hashable I] [LE I] [DecidableLE I] [Std.IsLinearOrder I]
  [LE V] [DecidableLE V] [DecidableEq V] [Std.IsLinearOrder V] (d : Direction)

/-- The indexed budget equals the total cost of all grants in the ranked results. -/
theorem rewardBudget_eq (xs : List (I × V)) (rules : List (Band R)) (cost : R → Nat) :
    (d.index xs).rewardBudget rules cost =
      ((grants (d.rows xs) rules).map (fun g => cost g.2)).sum := by
  have board : (d.index xs).board.toList = d.rows xs := by
    change (d.rows xs).toArray.toList = _
    simp
  rw [Index.rewardBudget_eq _ (board.symm ▸ d.sorted_ranks xs),board]

end Direction

private def rewardsAt (rules : List (Band R)) (row : Option (Row I V)) :=
  match row with
  | none => []
  | some r => (rules.filter fun (b : Band R) => b.accepts r.rank).map Band.output

/-- Look up one player's awards in table order, including repeated outputs. -/
def Index.rewards [DecidableEq I] (idx : Index I V) (rules : List (Band R)) (player : I) :=
  rewardsAt rules (idx.lookup player)

private theorem rewardsAt_eq [DecidableEq I] (rows : List (Row I V))
    (unique : (rows.map Row.player).Nodup) (rules : List (Band R)) (player : I) :
    rewardsAt rules (rows.find? fun r => r.player == player) =
      ((grants rows rules).filter fun g => g.1 == player).map Prod.snd := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    have head : grants (r :: rs) rules =
        ((rules.filter fun b => b.accepts r.rank).map fun b => (r.player,b.output)) ++
          grants rs rules := rfl
    rw [head,List.filter_append,List.map_append,List.find?_cons,List.filter_map]
    by_cases eq : r.player = player
    · subst player
      have absent : (grants rs rules).filter (fun g => g.1 == r.player) = [] := by
        apply List.filter_eq_nil_iff.mpr
        rintro ⟨i,reward⟩ mem equal
        obtain ⟨x,hx,h,_⟩ := (mem_grants ..).mp mem
        exact unique.1 (List.mem_map.mpr ⟨x,hx,h.trans (eq_of_beq equal)⟩)
      rw [absent,List.filter_eq_self.mpr (by intro b _; simp)]
      simp [rewardsAt,List.map_map,Function.comp_def]
    · rw [List.filter_eq_nil_iff.mpr (by intro b _; simp [eq])]
      simpa [show (r.player == player) = false by simp [eq]] using ih unique.2

theorem Direction.rewards_eq [DecidableEq I] [Hashable I] [LE I] [DecidableLE I]
    [Std.IsLinearOrder I] [LE V] [DecidableLE V] [DecidableEq V] [Std.IsLinearOrder V]
    (d : Direction) (xs : List (I × V)) (rules : List (Band R)) (player : I) :
    (d.index xs).rewards rules player =
      ((grants (d.rows xs) rules).filter fun g => g.1 == player).map Prod.snd := by
  have board : (d.index xs).board.toList = d.rows xs := by
    change (d.rows xs).toArray.toList = _
    simp
  rw [Index.rewards,Index.lookup_eq,board]
  apply rewardsAt_eq
  simpa [d.rows_eq,List.map_map,Function.comp_def,Direction.scored] using d.unique xs

end Gamelib.Leaderboard
