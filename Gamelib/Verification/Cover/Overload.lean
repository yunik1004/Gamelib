import Gamelib.Verification.Cover.Basic
import Gamelib.Verification.Cover.Capacity
import Gamelib.Verification.Matching.Solve

namespace Gamelib.Cover
variable {C I : Type} [DecidableEq C]

variable (allowed : I → List (List C))

private def demand (zone : List C) (rows : List (List (List C))) : Nat :=
  (rows.map fun row =>
    (row.map fun p => (p.filter zone.contains).length).min?.getD 0).sum

-- Split a piece into as many independent requests as its smallest footprint.
-- A failed matching proposes a region. Only the footprint check can reject it.
private def combinedRegion (board : List C) (rows : List (List (List C))) : List C :=
  let requests := rows.flatMap fun row =>
    let count := (row.map List.length).min?.getD 0
    let cells := row.flatten
    let bins := board.zipIdx.filterMap fun (c,i) => if cells.contains c then some i else none
    List.replicate count bins
  let problem : Matching := ⟨requests,List.replicate board.length ⟨0,1,by decide⟩⟩
  match problem.solve with
  | .overload bins => bins.filterMap fun i => board[i]?
  | _ => []

private def checkRegion (board : List C) (rows : List (List (List C))) (region : List C) :
    Option (List C × Nat) :=
  let zone := board.filter region.contains
  if zone.isEmpty || zone.length == board.length then none else
  let need := demand zone rows
  if zone.length < need then some (zone,need) else none

/-- Check individual reachable regions in item order, then try a combined
region from matching. Skip the whole board. The report lists cells in board
order and the sum of the minimum occupancies of the individual pieces. -/
def overload? (board : List C) (items : List I) : Option (List C × Nat) :=
  let rows := items.map (choicesOn allowed board)
  let zones := (rows.map fun row => board.filter row.flatten.contains).eraseDups
  (zones.findSome? (checkRegion board rows)).orElse fun _ =>
    if zones.length < 2 then none else checkRegion board rows (combinedRegion board rows)

theorem overload_region {board cells : List C} {items : List I} {need : Nat}
    (hit : overload? allowed board items = some (cells,need)) :
    cells.Sublist board ∧ cells ≠ [] ∧ cells.length < board.length ∧ cells.length < need := by
  let rows := items.map (choicesOn allowed board)
  have region (xs : List C) (found : checkRegion board rows xs = some (cells,need)) :
      cells.Sublist board ∧ cells ≠ [] ∧ cells.length < board.length ∧ cells.length < need := by
    unfold checkRegion at found
    dsimp only at found
    split at found
    · contradiction
    · rename_i proper
      split at found
      · rename_i lt
        cases found
        simp only [Bool.or_eq_true,List.isEmpty_iff,beq_iff_eq,not_or] at proper
        have sub : (board.filter xs.contains).Sublist board := List.filter_sublist
        exact ⟨sub,proper.1,Nat.lt_of_le_of_ne sub.length_le proper.2,lt⟩
      · contradiction
  unfold overload? at hit
  dsimp only at hit
  generalize h : List.findSome? _ _ = result at hit
  cases result with
  | none =>
    rw [Option.orElse_none] at hit
    split at hit
    · contradiction
    · exact region _ hit
  | some r =>
    obtain ⟨_,xs,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp h
    cases hit
    exact region xs found

private theorem demand_le (zone board : List C) (items : List I) (ps : List (List C))
    (valid : legal allowed items ps) (fits : ∀ cells ∈ ps, (removeCells? board cells).isSome) :
    demand zone (items.map (choicesOn allowed board)) ≤ (ps.flatten.filter zone.contains).length := by
  induction items generalizing ps with
  | nil => simp [demand]
  | cons i rest ih =>
    cases ps with
    | nil => contradiction
    | cons p tail =>
      obtain ⟨ne,mem,ok⟩ := valid
      have hit : p ∈ choicesOn allowed board i :=
        List.mem_filter.mpr ⟨mem,by simp [ne,fits p (by simp)]⟩
      simp only [demand,List.map_cons,List.sum_cons,List.flatten_cons,List.filter_append,
        List.length_append]
      refine Nat.add_le_add ?_ (ih tail ok (fun c m => fits c (by simp [m])))
      cases eq : ((choicesOn allowed board i).map fun p => (p.filter zone.contains).length).min? with
      | none => exact Nat.zero_le _
      | some n => exact (List.min?_eq_some_iff.mp eq).2 _ (List.mem_map_of_mem hit)

private theorem checkRegion_none (board : List C) (items : List I) (ps : List (List C))
    (free : List C) (valid : legal allowed items ps) (perm : board.Perm (ps.flatten ++ free))
    (region : List C) :
    checkRegion board (items.map (choicesOn allowed board)) region = none := by
  let zone := board.filter region.contains
  have small := demand_le allowed zone board items ps valid (removable board ps free perm)
  have size := (perm.filter zone.contains).length_eq
  rw [List.filter_append,List.length_append] at size
  have eq : board.filter zone.contains = zone := by
    apply List.filter_congr
    intro c h
    simp [zone,h]
  rw [eq] at size
  have no : ¬ zone.length < demand zone (items.map (choicesOn allowed board)) := by omega
  unfold checkRegion
  dsimp only
  rw [ite_eq_right no]
  simp

theorem no_overload (board : List C) (items : List I) (ps : List (List C))
    (free : List C) (valid : legal allowed items ps) (perm : board.Perm (ps.flatten ++ free)) :
    overload? allowed board items = none := by
  have ok := checkRegion_none allowed board items ps free valid perm
  unfold overload?
  dsimp only
  rw [List.findSome?_eq_none_iff.mpr (fun x _ => ok x)]
  simp [ok]

variable (spare : C → Bool)

theorem overload_sound (board : List C) (items : List I)
    (blocked : (overload? allowed board items).isSome) :
    ∀ r, ¬ Fits allowed spare board items r := by
  rintro r ⟨_,valid,perm,_⟩
  simp [no_overload allowed board items r.footprints r.free valid perm] at blocked

end Gamelib.Cover
