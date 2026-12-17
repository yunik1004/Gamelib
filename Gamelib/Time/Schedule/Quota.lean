import Gamelib.Core.Foundation.Types

/-! Check event counts in rolling windows or consecutive blocks. -/

namespace Gamelib

/-- Constrain event counts in every complete block of consecutive observations. -/
structure Quota where
  width : Nat
  allowed : Interval Nat
  positive : 0 < width := by decide

namespace Quota
variable {A : Type} (q : Quota) (hit : A → Bool) (xs : List A)

/-- Zero-based starts of violating blocks. A shorter trace has no complete block. -/
def violations : List Nat :=
  (List.range (xs.length + 1 - q.width)).filter fun i =>
    !decide (q.allowed.contains (((xs.drop i).take q.width).countP hit))

/-- Reset the counter after each complete block, starting at index zero. -/
def blocks : List Nat :=
  (q.violations hit xs).filter (fun i => i % q.width == 0)

theorem violation_iff (i : Nat) : i ∈ q.violations hit xs ↔
    i + q.width ≤ xs.length ∧
    ¬ q.allowed.contains (((xs.drop i).take q.width).countP hit) := by
  simp only [violations, List.mem_filter, List.mem_range, Bool.not_eq_true',
    decide_eq_false_iff_not]
  exact and_congr (by omega) Iff.rfl

/-- A disjoint block starts at a multiple of the width and fits in the trace. -/
theorem block_iff (i : Nat) : i ∈ q.blocks hit xs ↔
    i % q.width = 0 ∧ i + q.width ≤ xs.length ∧
    ¬ q.allowed.contains (((xs.drop i).take q.width).countP hit) := by
  simp only [blocks,List.mem_filter,beq_iff_eq,violation_iff]
  exact and_comm

-- The right cursor leads the left by width - 1. The count excludes the
-- incoming item. Add it before checking the window, then remove the outgoing item.
private def scan (keep : Nat → Bool) (i n : Nat) (acc : List Nat) : List A → List A → List Nat
  | x :: rest, y :: more =>
    let total := n + if hit y then 1 else 0
    let out := if keep i && !decide (q.allowed.contains total) then i :: acc else acc
    scan keep (i+1) (total - if hit x then 1 else 0) out rest more
  | _, _ => acc.reverse

private def rejected (i : Nat) (j : Nat) : Bool :=
  !decide (q.allowed.contains (((xs.drop (j-i)).take q.width).countP hit))

private theorem scan_eq (keep : Nat → Bool) (i : Nat) (acc : List Nat) (ys : List A)
    (lead : xs.drop (q.width-1) = ys) :
    q.scan hit keep i ((xs.take (q.width-1)).countP hit) acc xs ys =
      acc.reverse ++ (((List.range' i ys.length).filter (q.rejected hit xs i)).filter keep) := by
  induction xs generalizing i acc ys with
  | nil => simp at lead; subst ys; simp [scan]
  | cons x xs ih =>
    cases ys with
    | nil => simp [scan]
    | cons y ys =>
      have w : q.width-1+1 = q.width := Nat.sub_add_cancel q.positive
      have tail : xs.drop (q.width-1) = ys := by
        have eq := congrArg (List.drop 1) lead
        rwa [List.drop_drop,List.drop_succ_cons,List.drop_succ_cons] at eq
      have total :
          ((x::xs).take (q.width-1)).countP hit + (if hit y then 1 else 0) =
            ((x::xs).take q.width).countP hit := by
        have get := congrArg List.head? lead
        rw [List.head?_drop,List.head?_cons] at get
        have extend := List.take_add_one (l := x :: xs) (i := q.width-1)
        rw [w,get] at extend
        rw [extend,List.countP_append]
        simp
      have next :
          ((x::xs).take q.width).countP hit - (if hit x then 1 else 0) =
            (xs.take (q.width-1)).countP hit := by
        conv => lhs; rw [← w,List.take_succ_cons,List.countP_cons]
        exact Nat.add_sub_cancel _ _
      have same :
          (List.range' (i+1) ys.length).filter (q.rejected hit (x::xs) i) =
          (List.range' (i+1) ys.length).filter (q.rejected hit xs (i+1)) := by
        apply List.filter_congr
        intro j hj
        rw [List.mem_range'_1] at hj
        unfold rejected
        rw [show j-i = j-(i+1)+1 by omega,List.drop_succ_cons]
      rw [scan]
      rw [total,next,ih _ _ _ tail,List.length_cons,List.range'_succ,List.filter_cons,same]
      by_cases ok : q.allowed.contains (((x::xs).take q.width).countP hit) <;>
        cases h : keep i <;> simp [rejected,h,ok]

private def rolling (keep : Nat → Bool) :=
  q.scan hit keep 0 ((xs.take (q.width-1)).countP hit) [] xs (xs.drop (q.width-1))

private theorem rolling_eq (keep : Nat → Bool) :
    q.rolling hit xs keep = (q.violations hit xs).filter keep := by
  have w := q.positive
  simp only [rolling,scan_eq q hit xs keep 0 [] _ rfl,List.reverse_nil,List.nil_append,
    List.length_drop,show xs.length - (q.width-1) = xs.length+1-q.width by omega,
    violations,List.range_eq_range']
  rfl

private def violationsFast := q.rolling hit xs (fun _ => true)
private def blocksFast := q.rolling hit xs (fun i => i % q.width == 0)

@[csimp] private theorem violations_fast : @violations = @violationsFast := by
  funext A q hit xs
  simp only [violationsFast,rolling_eq]
  exact (List.filter_eq_self.mpr (by simp)).symm

@[csimp] private theorem blocks_fast : @blocks = @blocksFast := by
  funext A q hit xs
  exact (q.rolling_eq hit xs _).symm

end Quota
end Gamelib
