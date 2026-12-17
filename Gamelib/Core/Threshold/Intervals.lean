import Gamelib.Core.Threshold.Basic

namespace Gamelib.Threshold

variable (test : Nat → Bool) (P : Nat → Prop)

/-- All inputs through limit that give exactly target under a nondecreasing map. -/
def equalRange? (f : Nat → Nat) (limit target : Nat) : Option (Nat × Nat) := do
  let lo ← find? (fun n => target ≤ f n) limit
  let hi ← greatest? (fun n => f n ≤ target) limit
  if lo ≤ hi then some (lo,hi) else none

theorem equalRange_spec (f : Nat → Nat) (mono : ∀ {a b}, a ≤ b → f a ≤ f b)
    (limit target : Nat) :
    match equalRange? f limit target with
    | none => ∀ n, n ≤ limit → f n ≠ target
    | some (lo,hi) => lo ≤ hi ∧ ∀ n, lo ≤ n ∧ n ≤ hi ↔ n ≤ limit ∧ f n = target := by
  have low := find_spec (fun n => decide (target ≤ f n)) (fun n => target ≤ f n)
    (fun _ => decide_eq_true_iff) (fun h le => Nat.le_trans h (mono le)) limit
  have high := greatest_spec (fun n => decide (f n ≤ target)) (fun n => f n ≤ target)
    (fun _ => decide_eq_true_iff) (fun h le => Nat.le_trans (mono le) h) limit
  unfold equalRange?
  cases a : find? (fun n => target ≤ f n) limit with
  | none =>
    rw [a] at low
    exact fun n le eq => low n le (by omega)
  | some lo =>
    rw [a] at low
    cases b : greatest? (fun n => f n ≤ target) limit with
    | none =>
      rw [b] at high
      exact fun n le eq => high n le (by omega)
    | some hi =>
      rw [b] at high
      have back (n) (le : n ≤ limit) (eq : f n = target) : lo ≤ n ∧ n ≤ hi :=
        ⟨low.2.2 _ (by omega),high.2.2 _ le (by omega)⟩
      by_cases ok : lo ≤ hi
      · simp only [Bind.bind,Option.bind,ite_eq_left ok]
        refine ⟨ok,fun n => ⟨?_,fun h => back n h.1 h.2⟩⟩
        rintro ⟨left,right⟩
        exact ⟨Nat.le_trans right high.2.1,Nat.le_antisymm
          (Nat.le_trans (mono right) high.1) (Nat.le_trans low.1 (mono left))⟩
      · simp only [Bind.bind,Option.bind,ite_eq_right ok]
        intro n le eq
        have := back n le eq
        omega

private def interval? (lo hi : Nat) :=
  (find? (fun i => test (min (lo+i) hi)) (hi-lo)).map (lo + ·)

private def scan (lo hi : Nat) : List Nat → Option Nat
  | [] => interval? test lo hi
  | n :: ns =>
    if n < lo then scan lo hi ns
    else if hi ≤ n then interval? test lo hi
    else match interval? test lo n with
      | some x => some x
      | none => scan (n+1) hi ns

/-- Find the least passing integer in the inclusive range. The test must be
upward closed between breaks. A break at n allows a reset at n+1. -/
def firstBetween? (lo hi : Nat) (breaks : List Nat) :=
  if lo ≤ hi then scan test lo hi (breaks.mergeSort (· ≤ ·)) else none

private def Answer (lo hi : Nat) : Option Nat → Prop
  | none => ∀ k, lo ≤ k → k ≤ hi → ¬ P k
  | some n => lo ≤ n ∧ n ≤ hi ∧ P n ∧ ∀ k, lo ≤ k → k ≤ hi → P k → n ≤ k

private theorem interval_spec (check : ∀ n, test n ↔ P n) (lo hi : Nat) (le : lo ≤ hi)
    (mono : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → P a → P b) :
    Answer P lo hi (interval? test lo hi) := by
  have spec := find_spec (fun i => test (min (lo+i) hi)) (fun i => P (min (lo+i) hi))
    (fun _ => check _) (fun h _ => mono _ _ (by omega) (by omega) (by omega) h) (hi-lo)
  unfold interval?
  split at spec
  · rename_i eq
    rw [eq]
    intro k lk kh ok
    exact spec (k-lo) (by omega) (by rwa [show min (lo+(k-lo)) hi = k by omega])
  · rename_i n eq
    rw [eq]
    obtain ⟨hit,bound,least⟩ := spec
    simp only [Option.map_some,Answer]
    refine ⟨by omega,by omega,by rwa [Nat.min_eq_left (by omega)] at hit,?_⟩
    intro k lk kh ok
    have := least (k-lo) (by rwa [show min (lo+(k-lo)) hi = k by omega])
    omega

private theorem scan_spec (check : ∀ n, test n ↔ P n) (lo hi : Nat) (ns : List Nat)
    (le : lo ≤ hi) (sorted : ns.Pairwise (· ≤ ·))
    (mono : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → (∀ n ∈ ns, n < a ↔ n < b) → P a → P b) :
    Answer P lo hi (scan test lo hi ns) := by
  induction ns generalizing lo with
  | nil => exact interval_spec test P check lo hi le fun a b x y z => mono a b x y z (by simp)
  | cons n ns ih =>
    obtain ⟨after,tail⟩ := List.pairwise_cons.mp sorted
    rw [scan]
    split
    · apply ih _ le tail
      intro a b x y z same
      apply mono a b x y z
      simp only [List.mem_cons]
      grind
    have left : ∀ u, lo ≤ u → u ≤ hi → u ≤ n → Answer P lo u (interval? test lo u) := by
      intro u lu uh un
      apply interval_spec test P check _ _ lu
      intro a b x y z
      apply mono a b x y (by omega)
      intro k mem
      rcases List.mem_cons.mp mem with rfl|m
      · omega
      · have := after k m; omega
    split
    · exact left hi le (Nat.le_refl _) (by omega)
    have result := left n (by omega) (by omega) (Nat.le_refl _)
    split
    · rename_i x eq
      rw [eq] at result
      obtain ⟨lx,xn,ok,least⟩ := result
      refine ⟨lx,by omega,ok,?_⟩
      intro k lk kh pass
      by_cases h : k ≤ n
      · exact least _ lk h pass
      · omega
    · rename_i eq
      rw [eq] at result
      have right := ih (n+1) (by omega) tail (by
        intro a b x y z same
        apply mono a b (by omega) y z
        intro k mem
        rcases List.mem_cons.mp mem with rfl|m
        · omega
        · exact same k m)
      cases e : scan test (n+1) hi ns <;> rw [e] at right <;>
        simp only [Answer] at result right ⊢ <;> grind

theorem firstBetween_spec (check : ∀ n, test n ↔ P n) (lo hi : Nat) (breaks : List Nat)
    (mono : ∀ a b, lo ≤ a → a ≤ b → b ≤ hi → (∀ n ∈ breaks, n < a ↔ n < b) → P a → P b) :
    match firstBetween? test lo hi breaks with
    | none => ∀ k, lo ≤ k → k ≤ hi → ¬ P k
    | some n => lo ≤ n ∧ n ≤ hi ∧ P n ∧ ∀ k, lo ≤ k → k ≤ hi → P k → n ≤ k := by
  unfold firstBetween?
  by_cases le : lo ≤ hi
  · rw [ite_eq_left le]
    have sorted : (breaks.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
      (List.pairwise_mergeSort (le := fun a b : Nat => a ≤ b)
        (by simp; intros; omega) (by simp; intros; omega) breaks).imp (by simp)
    have ans := scan_spec test P check lo hi _ (by omega) sorted (by simpa using mono)
    split <;> rename_i eq <;> rw [eq] at ans <;> exact ans
  · rw [ite_eq_right le]
    intro k lk kh
    omega

end Gamelib.Threshold
