import Gamelib.Core.Foundation.Types
import Gamelib.Verification.Assignment.Picks

namespace Gamelib.Assignment

variable {A : Type}

/-- Count selected entries satisfying a predicate. Each row contributes at most one. -/
structure CountRule (A : Type) where
  test : A → Bool
  count : Interval Nat

def CountRule.accepts (rule : CountRule A) (xs : List A) :=
  decide (rule.count.contains (xs.countP rule.test))

/-- Number of additional hits needed to reach the inclusive minimum. -/
def CountRule.shortage (rule : CountRule A) (xs : List A) :=
  rule.count.first - xs.countP rule.test

/-- Number of hits above the inclusive maximum. -/
def CountRule.excess (rule : CountRule A) (xs : List A) :=
  xs.countP rule.test - rule.count.last

theorem CountRule.accepts_iff (rule : CountRule A) (xs : List A) :
    rule.accepts xs ↔ rule.shortage xs = 0 ∧ rule.excess xs = 0 := by
  simp only [accepts,decide_eq_true_eq,Interval.contains,shortage,excess]
  omega

/-- Check whether each required interval intersects the range of counts still
possible after a prefix. A passing check does not guarantee a joint solution. -/
def countsPossible (rules : List (CountRule A)) (rev : List A) (rows : List (List A)) :=
  rules.all fun r =>
    let n := rev.countP r.test
    n + rows.countP (fun row => row.all r.test) ≤ r.count.last &&
      r.count.first ≤ n + rows.countP (fun row => row.any r.test)

theorem Picks.count_bounds (test : A → Bool) {rows : List (List A)} {xs : List A}
    (picks : Picks rows xs) :
    rows.countP (fun row => row.all test) ≤ xs.countP test ∧
    xs.countP test ≤ rows.countP (fun row => row.any test) := by
  induction rows generalizing xs with
  | nil => cases xs <;> simp_all [Picks]
  | cons row rest ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨mem,tail⟩ := picks
      have bounds := ih tail
      have forced : row.all test → test x := fun h => List.all_eq_true.mp h x mem
      have can : test x → row.any test := fun h => List.any_eq_true.mpr ⟨x,mem,h⟩
      simp only [List.countP_cons]
      grind

theorem countsPossible_of_picks {rules : List (CountRule A)} {rev xs : List A}
    {rows : List (List A)} (picks : Picks rows xs)
    (pass : rules.all fun r => r.accepts (rev ++ xs)) : countsPossible rules rev rows := by
  apply List.all_eq_true.mpr
  intro r mem
  have ok := List.all_eq_true.mp pass r mem
  have bounds := Picks.count_bounds r.test picks
  simp only [CountRule.accepts,decide_eq_true_eq,Interval.contains,List.countP_append] at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

-- A change of predicate can lose at most one hit per row with a candidate
-- that passes the first test but fails the second.
private def losses (rows : List (List A)) (p q : A → Bool) :=
  rows.countP fun row => row.any fun x => p x && !q x

-- A row in which every choice switches from a miss to a hit offsets one loss.
private def gains (rows : List (List A)) (p q : A → Bool) :=
  rows.countP fun row => row.all fun x => !p x && q x

private theorem loss_bound (p q : A → Bool) {rows : List (List A)} {xs : List A}
    (picks : Picks rows xs) :
    xs.countP p + gains rows p q ≤ xs.countP q + losses rows p q := by
  unfold losses gains
  induction rows generalizing xs with
  | nil => cases xs <;> simp_all [Picks]
  | cons row rows ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨mem,tail⟩ := picks
      have step := ih tail
      have lost : p x → ¬q x → row.any (fun y => p y && !q y) :=
        fun hp hq => List.any_eq_true.mpr ⟨x,mem,by simp [hp,hq]⟩
      have gain : row.all (fun y => !p y && q y) → (!p x && q x) :=
        fun all => List.all_eq_true.mp all x mem
      simp only [List.countP_cons]
      grind

/-- Certify a count from rows and required counts. Each bound can use a
different rule or its complement. True also covers impossible premises.
False leaves the question open when several rules interact. -/
def CountRule.impliedBy (target : CountRule A) (rows : List (List A))
    (rules : List (CountRule A)) : Bool :=
  ((target.count.first ≤ rows.countP (fun row => row.all target.test) ||
    rules.any fun r =>
      let inv := fun x => decide (¬r.test x)
      target.count.first + losses rows r.test target.test ≤
        r.count.first + gains rows r.test target.test ||
      target.count.first + losses rows inv target.test + r.count.last ≤
        rows.length + gains rows inv target.test) &&
  (rows.countP (fun row => row.any target.test) ≤ target.count.last ||
    rules.any fun r =>
      let inv := fun x => decide (¬r.test x)
      r.count.last + losses rows target.test r.test ≤
        target.count.last + gains rows target.test r.test ||
      rows.length + losses rows target.test inv ≤
        target.count.last + gains rows target.test inv + r.count.first)) ||
  rows.any List.isEmpty || !countsPossible rules [] rows

theorem CountRule.accepts_of_impliedBy (target : CountRule A) {rows : List (List A)}
    {rules : List (CountRule A)} {xs : List A} (cert : target.impliedBy rows rules)
    (picks : Picks rows xs) (ok : ∀ r ∈ rules, r.accepts xs) : target.accepts xs := by
  have direct := Picks.count_bounds target.test picks
  have feasible : countsPossible rules [] rows :=
    countsPossible_of_picks picks (by simpa [List.all_eq_true] using ok)
  have nonempty : ¬rows.any List.isEmpty := by
    intro empty
    obtain ⟨row,mem,h⟩ := List.any_eq_true.mp empty
    have bound := (Picks.count_bounds (fun _ => false) picks).1
    simp only [List.countP_false,Function.const,Nat.le_zero_eq,List.countP_eq_zero] at bound
    exact bound row mem (by simp [List.isEmpty_iff.mp h])
  simp only [impliedBy,feasible,nonempty,Bool.not_true,Bool.or_false,
    Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at cert
  simp only [accepts,decide_eq_true_eq,Interval.contains] at ok ⊢
  constructor
  · rcases cert.1 with bound | ⟨r,mem,bound⟩
    · exact Nat.le_trans bound direct.1
    · have limits := ok r mem
      have len := List.length_eq_countP_add_countP r.test (l := xs)
      rw [picks.length_eq] at len
      have diff := loss_bound r.test target.test picks
      have inv := loss_bound (fun x => decide (¬r.test x)) target.test picks
      omega
  · rcases cert.2 with bound | ⟨r,mem,bound⟩
    · exact Nat.le_trans direct.2 bound
    · have limits := ok r mem
      have len := List.length_eq_countP_add_countP r.test (l := xs)
      rw [picks.length_eq] at len
      have diff := loss_bound target.test r.test picks
      have inv := loss_bound target.test (fun x => decide (¬r.test x)) picks
      omega

end Gamelib.Assignment
