import Gamelib.Core.Threshold.Basic
import Gamelib.Presentation.Feedback.LagReport

/-! Count violations across two response rules without enumerating their pairs. -/

namespace Gamelib.CueRule

-- A negative cut and a cut at tick zero both have rank zero.
private def rank (ticks : Array Nat) (cut : Int) :=
  Threshold.least (fun i => ticks[i]?.all (cut.toNat ≤ ·)) ticks.size

private theorem rank_boundary (xs : List Nat) (sorted : xs.Pairwise (· ≤ ·)) (cut : Nat) (i : Nat) :
    xs[i]?.all (cut ≤ ·) ↔ xs.countP (· < cut) ≤ i := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    by_cases h : x < cut
    · cases i <;> simp [h,ih tail] <;> omega
    · have zero : xs.countP (· < cut) = 0 :=
        List.countP_eq_zero.mpr fun y m => by have := head y m; simp; omega
      cases i <;> simp [h,ih tail,zero] <;> omega

private def indexTicks (xs : List Nat) := (xs.mergeSort (· ≤ ·)).toArray

private theorem rank_eq (xs : List Nat) (cut : Int) :
    rank (indexTicks xs) cut = xs.countP (· < cut.toNat) := by
  let sorted := xs.mergeSort (· ≤ ·)
  have order : sorted.Pairwise (· ≤ ·) := by
    simpa [sorted] using List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; intros; omega) (by simp; intros; omega) xs
  let n := xs.countP (· < cut.toNat)
  have check (i : Nat) : (indexTicks xs)[i]?.all (cut.toNat ≤ ·) ↔ n ≤ i := by
    rw [indexTicks,List.getElem?_toArray,rank_boundary _ order,
      (List.mergeSort_perm _ _).countP_eq]
  have spec := Threshold.least_spec _ (fun i => n ≤ i) check (fun a b => Nat.le_trans a b)
    (indexTicks xs).size (by simp [indexTicks,n,List.countP_le_length])
  exact Nat.le_antisymm (spec.2 n (Nat.le_refl _)) spec.1

private def countOutside (ticks : Array Nat) (lag : Interval Int) (t : Nat) :=
  rank ticks (t + lag.first) + (ticks.size - rank ticks (t + lag.last + 1))

private theorem outside_eq (xs : List Nat) (lag : Interval Int) (t : Nat) :
    countOutside (indexTicks xs) lag t =
      xs.countP (fun u : Nat => decide (¬lag.contains ((u : Int) - t))) := by
  rw [countOutside,rank_eq,rank_eq,indexTicks,List.size_toArray,List.length_mergeSort]
  unfold Interval.contains
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have bound := List.countP_le_length (l := xs)
      (p := fun u => decide (u < ((t : Int) + lag.last + 1).toNat))
    have := lag.ordered
    simp only [List.length_cons,List.countP_cons,decide_eq_true_eq]
    split <;> split <;> split <;> omega

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (source target : CueRule E C I) (trace : Timeline Nat (Cue E C I)) (lag : Interval Int)

/-- Count all accepted pairs outside the closed signed lag interval, including
duplicates and self-pairs. Sort matching target ticks once and use two binary
searches per accepted source. An absent source or target gives zero. -/
def lagIssueCount : Nat :=
  let ticks := indexTicks ((trace.filter target.accepts).map Timed.atTime)
  trace.foldl (fun n a =>
    if source.accepts a then n + countOutside ticks lag a.atTime else n) 0

private abbrev Row (E C I : Type) := Timed Nat (Cue E C I) × Nat

omit [DecidableEq E] [DecidableEq C] [DecidableEq I] in
private theorem count_row (rows : List (Row E C I)) (t i : Nat) :
    countOutside (indexTicks (rows.map (·.1.atTime))) lag t =
      (rows.filterMap fun (b,j) =>
        let actual := (b.atTime : Int) - t
        if lag.contains actual then none else some (LagIssue.mk i j actual)).length := by
  rw [outside_eq,List.countP_map]
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨b,j⟩ := row
    by_cases h : lag.contains ((b.atTime : Int) - t) <;>
      simpa [h,Function.comp_def] using ih

theorem lagIssueCount_eq :
    source.lagIssueCount target trace lag = (source.lagIssues target trace lag).length := by
  have ticks : (trace.filter target.accepts).map Timed.atTime =
      (trace.zipIdx.filter fun (b,_) => target.accepts b).map (·.1.atTime) := by
    calc
      _ = ((trace.zipIdx.map Prod.fst).filter target.accepts).map Timed.atTime := by simp
      _ = _ := by rw [List.filter_map,List.map_map]; rfl
  unfold lagIssueCount lagIssues
  dsimp only
  rw [ticks]
  generalize trace.zipIdx.filter (fun (b,_) => target.accepts b) = targets
  conv => lhs; arg 3; rw [← List.zipIdx_map_fst 0 trace]
  rw [List.foldl_map]
  generalize trace.zipIdx = rows
  suffices ∀ n, rows.foldl (fun n a =>
        if source.accepts a.1 then n + countOutside (indexTicks (targets.map (·.1.atTime))) lag a.1.atTime
        else n) n = n + ((rows.filter fun (a,_) => source.accepts a).flatMap fun (a,i) =>
          targets.filterMap fun (b,j) =>
            let actual := (b.atTime : Int) - a.atTime
            if lag.contains actual then none else some (LagIssue.mk i j actual)).length by
    simpa only [Nat.zero_add] using this 0
  induction rows with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨a,i⟩ := row
    intro n
    cases h : source.accepts a <;> simp [h,ih,count_row lag targets a.atTime i,Nat.add_assoc]

end Gamelib.CueRule
