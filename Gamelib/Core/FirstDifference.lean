/-! Compare two sequences through projections into a common type. -/

namespace Gamelib

variable {A B K : Type} [DecidableEq K] (left : A → K) (right : B → K)

/-- First zero-based index with different projected values or a missing item.
Return none if the projected lists agree, including their lengths. -/
def firstDifferenceBy? : List A → List B → Option Nat
  | [], [] => none
  | x :: xs, y :: ys =>
    if left x = right y then (firstDifferenceBy? xs ys).map Nat.succ else some 0
  | _, _ => some 0

theorem firstDifferenceBy?_eq_none (xs : List A) (ys : List B) :
    firstDifferenceBy? left right xs ys = none ↔ xs.map left = ys.map right := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [firstDifferenceBy?]
  | cons x xs ih =>
    cases ys with
    | nil => simp [firstDifferenceBy?]
    | cons y ys => by_cases h : left x = right y <;> simp [firstDifferenceBy?,h,ih]

theorem firstDifferenceBy?_spec {xs : List A} {ys : List B} {i : Nat}
    (found : firstDifferenceBy? left right xs ys = some i) :
    (∀ j < i, xs[j]?.map left = ys[j]?.map right) ∧ xs[i]?.map left ≠ ys[i]?.map right := by
  induction xs generalizing ys i with
  | nil => cases ys <;> simp [firstDifferenceBy?] at found; subst i; simp
  | cons x xs ih =>
    cases ys with
    | nil => simp [firstDifferenceBy?] at found; subst i; simp
    | cons y ys =>
      by_cases h : left x = right y
      · simp [firstDifferenceBy?,h] at found
        obtain ⟨k,hit,rfl⟩ := found
        obtain ⟨prior,ne⟩ := ih hit
        refine ⟨?_,by simpa using ne⟩
        intro j lt
        cases j with
        | zero => simp [h]
        | succ j => simpa using prior j (by omega)
      · simp [firstDifferenceBy?,h] at found
        subst i
        simp [h]

private def scan (i : Nat) : List A → List B → Option Nat
  | [], [] => none
  | x :: xs, y :: ys => if left x = right y then scan (i+1) xs ys else some i
  | _, _ => some i

private theorem scan_eq (i : Nat) (xs : List A) (ys : List B) :
    scan left right i xs ys = (firstDifferenceBy? left right xs ys).map (i + ·) := by
  induction xs generalizing ys i with
  | nil => cases ys <;> simp [scan,firstDifferenceBy?]
  | cons x xs ih =>
    cases ys with
    | nil => simp [scan,firstDifferenceBy?]
    | cons y ys =>
      by_cases h : left x = right y
      · simp only [scan,firstDifferenceBy?,h,ite_true,ih]
        cases firstDifferenceBy? left right xs ys <;> simp <;> omega
      · simp [scan,firstDifferenceBy?,h]

private def firstDifferenceFast := scan left right 0

@[csimp] private theorem firstDifference_fast : @firstDifferenceBy? = @firstDifferenceFast := by
  funext A B K inst left right xs ys
  simp [firstDifferenceFast,scan_eq]

end Gamelib
