import Init

namespace Gamelib

/-- Display nonnegative game counters. The scientific mantissa has one leading
digit and `places` fractional digits. Empty grouping disables separators. -/
structure CounterFormat where
  fullDigits : Nat
  places : Nat := 3
  groupMark : String := ","
  decimalMark : String := "."
  exponentMark : String := "e+"
  deriving Repr, DecidableEq

namespace CounterFormat

variable (fmt : CounterFormat)

private def groups (sep : List Char) : List Char → List Char
  | a :: b :: c :: d :: rest => a :: b :: c :: (sep ++ groups sep (d :: rest))
  | xs => xs

/-- Keep an exact, grouped representation for detail views. -/
def detail (n : Nat) : String :=
  String.ofList (groups fmt.groupMark.toList.reverse n.repr.toList.reverse).reverse

private theorem groups_length (sep xs : List Char) :
    (groups sep xs).length = xs.length + (xs.length - 1) / 3 * sep.length := by
  induction xs using groups.induct with
  | case1 a b c d rest ih =>
    simp only [groups,List.length_cons,List.length_append,ih]
    rw [show (rest.length+1+1+1+1-1)/3 = rest.length/3+1 by omega,Nat.add_mul]
    simp
    omega
  | case2 xs h =>
    have short : xs.length ≤ 3 := by
      match xs with
      | [] | [_] | [_,_] | [_,_,_] => simp
      | a :: b :: c :: d :: rest => exact (h a b c d rest rfl).elim
    rw [show (xs.length-1)/3 = 0 by omega, Nat.zero_mul,Nat.add_zero]
    unfold groups
    split <;> simp_all

theorem detail_length (n : Nat) :
    (fmt.detail n).length = n.repr.length + (n.repr.length-1)/3 * fmt.groupMark.length := by
  simp only [detail,String.length_ofList,List.length_reverse,groups_length,String.length_toList]

private theorem groups_digits (sep xs : List Char) (clean : sep.filter Char.isDigit = []) :
    (groups sep xs).filter Char.isDigit = xs.filter Char.isDigit := by
  induction xs using groups.induct with
  | case1 a b c d rest ih =>
    simp only [groups,List.filter_cons,List.filter_append,clean,List.nil_append,ih]
  | case2 xs h =>
    unfold groups
    split
    · exact (h _ _ _ _ _ rfl).elim
    · rfl

/-- Keeping only decimal digits recovers the balance when the grouping
separator contains no digits. -/
theorem detail_value (n : Nat) (clean : fmt.groupMark.toList.filter Char.isDigit = []) :
    Nat.ofDigitChars 10 ((fmt.detail n).toList.filter Char.isDigit) 0 = n := by
  have digits : (Nat.toDigits 10 n).filter Char.isDigit = Nat.toDigits 10 n :=
    List.filter_eq_self.mpr fun _ mem => Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem
  simp only [detail,String.toList_ofList,List.filter_reverse,
    groups_digits _ _ (show fmt.groupMark.toList.reverse.filter Char.isDigit = [] by
      rw [List.filter_reverse,clean]; rfl),Nat.repr_eq_ofList_toDigits,digits,
    List.reverse_reverse,Nat.ofDigitChars_ten_toDigits]

/-- Divide by a positive unit and round ties up. Use `nearest?` if the unit might be zero. -/
def nearest (n unit : Nat) := n / unit + if 2 * (n % unit) < unit then 0 else 1

theorem nearest_spec (n unit : Nat) (pos : 0 < unit) :
    2 * n < 2 * (nearest n unit * unit) + unit ∧
    2 * (nearest n unit * unit) ≤ 2 * n + unit := by
  have := Nat.div_add_mod' n unit
  have := Nat.mod_lt n pos
  unfold nearest
  split <;> simp [Nat.add_mul] <;> omega

/-- Return the rounded quotient or none for a zero unit. -/
def nearest? (n unit : Nat) : Option Nat :=
  if 0 < unit then some (nearest n unit) else none

@[simp] theorem nearest?_eq_none (n unit : Nat) :
    nearest? n unit = none ↔ unit = 0 := by
  simp [nearest?]

theorem nearest?_eq_some_iff (n unit q : Nat) :
    nearest? n unit = some q ↔ 0 < unit ∧ nearest n unit = q := by
  by_cases h : 0 < unit <;> simp [nearest?,h]

theorem nearest?_spec {n unit q : Nat} (ok : nearest? n unit = some q) :
    2 * n < 2 * (q * unit) + unit ∧ 2 * (q * unit) ≤ 2 * n + unit := by
  obtain ⟨pos,rfl⟩ := (nearest?_eq_some_iff n unit q).mp ok
  exact nearest_spec n unit pos

structure Scientific where
  coefficient : Nat
  exponent : Nat
  deriving Repr, DecidableEq

/-- Number of decimal positions discarded before rounding. -/
def shift (n : Nat) := n.repr.length - (fmt.places + 1)

/-- Compute the coefficient and exponent when `fmt.compact n` holds.
Use `scientific?` to check this condition before interpreting the coefficient. -/
def scientific (n : Nat) : Scientific :=
  let q := nearest n (10 ^ fmt.shift n)
  if q = 10 ^ (fmt.places + 1) then ⟨10 ^ fmt.places, n.repr.length⟩
  else ⟨q,n.repr.length-1⟩

/-- Use full digits when scientific notation would require extra precision. -/
def compact (n : Nat) := max fmt.fullDigits fmt.places < n.repr.length && n != 0

/-- Return the scientific form only when the formatter would display it.
Zero and values shown in full return none. -/
def scientific? (n : Nat) : Option Scientific :=
  if fmt.compact n then some (fmt.scientific n) else none

@[simp] theorem scientific?_eq_none (n : Nat) :
    fmt.scientific? n = none ↔ fmt.compact n = false := by
  cases h : fmt.compact n <;> simp [scientific?,h]

theorem scientific?_eq_some_iff (n : Nat) (v : Scientific) :
    fmt.scientific? n = some v ↔ fmt.compact n ∧ fmt.scientific n = v := by
  cases h : fmt.compact n <;> simp [scientific?,h]

def render (n : Nat) : String :=
  if fmt.compact n then
    let v := fmt.scientific n
    let digits := v.coefficient.repr.toList
    String.ofList (digits.take 1) ++
      (if fmt.places = 0 then "" else fmt.decimalMark ++ String.ofList (digits.drop 1)) ++
      fmt.exponentMark ++ v.exponent.repr
  else fmt.detail n

private theorem digit_bounds (n : Nat) (nz : n ≠ 0) :
    10 ^ (n.repr.length-1) ≤ n ∧ n < 10 ^ n.repr.length := by
  have pos := Nat.length_repr_pos (n := n)
  refine ⟨?_,(Nat.length_repr_le_iff pos).mp (Nat.le_refl _)⟩
  by_cases one : n.repr.length = 1
  · simp [one]; omega
  exact Nat.le_of_not_lt fun lt => by
    have := (Nat.length_repr_le_iff (by omega)).mpr lt
    omega

/-- Decode the displayed coefficient and exponent as a whole number. -/
def represented (n : Nat) :=
  if fmt.compact n then
    let v := fmt.scientific n
    v.coefficient * 10 ^ (v.exponent - fmt.places)
  else n

theorem scientific_spec (n : Nat) (small : fmt.compact n) :
    let v := fmt.scientific n
    v.coefficient.repr.length = fmt.places+1 ∧
    (v.exponent = n.repr.length-1 ∨ v.exponent = n.repr.length) ∧
    fmt.represented n = nearest n (10 ^ fmt.shift n) * 10 ^ fmt.shift n := by
  have h := small
  simp [compact] at h
  obtain ⟨lo,hi⟩ := digit_bounds n h.2
  let unit := 10 ^ fmt.shift n
  have pos : 0 < unit := Nat.pow_pos (by decide)
  have low : 10 ^ fmt.places ≤ n / unit := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    unfold unit
    rw [← Nat.pow_add,show fmt.places + fmt.shift n = n.repr.length-1 by unfold shift; omega]
    exact lo
  have high : n / unit < 10 ^ (fmt.places+1) := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    unfold unit
    rw [← Nat.pow_add,show fmt.places+1 + fmt.shift n = n.repr.length by unfold shift; omega]
    exact hi
  have bounds : 10 ^ fmt.places ≤ nearest n unit ∧ nearest n unit ≤ 10 ^ (fmt.places+1) := by
    unfold nearest
    split <;> omega
  have len (q : Nat) (l : 10 ^ fmt.places ≤ q) (u : q < 10 ^ (fmt.places+1)) :
      q.repr.length = fmt.places+1 := by
    have := (Nat.length_repr_le_iff (by omega)).mpr u
    have := Nat.length_repr_pos (n := q)
    by_cases p : 0 < fmt.places
    · have : ¬ q.repr.length ≤ fmt.places :=
        fun le => Nat.not_lt.mpr l ((Nat.length_repr_le_iff p).mp le)
      omega
    omega
  simp only [represented,small,ite_true,scientific]
  split
  · rename_i carry
    have lt : 10 ^ fmt.places < 10 ^ (fmt.places+1) := by
      rw [Nat.pow_succ]
      have := Nat.pow_pos (n := fmt.places) (a := 10) (by decide)
      omega
    refine ⟨len _ (Nat.le_refl _) lt,.inr rfl,?_⟩
    rw [carry,← Nat.pow_add,← Nat.pow_add]
    congr 1
    dsimp only
    unfold shift
    omega
  · rename_i no
    refine ⟨len _ bounds.1 (Nat.lt_of_le_of_ne bounds.2 no),.inl rfl,?_⟩
    rw [show n.repr.length-1-fmt.places = fmt.shift n by unfold shift; omega]

theorem scientific?_spec {n : Nat} {v : Scientific} (ok : fmt.scientific? n = some v) :
    v.coefficient.repr.length = fmt.places+1 ∧
    (v.exponent = n.repr.length-1 ∨ v.exponent = n.repr.length) ∧
    fmt.represented n = nearest n (10 ^ fmt.shift n) * 10 ^ fmt.shift n := by
  obtain ⟨compact,rfl⟩ := (fmt.scientific?_eq_some_iff n v).mp ok
  exact fmt.scientific_spec n compact

theorem error_bound (n : Nat) :
    let unit := 10 ^ fmt.shift n
    2 * n < 2 * fmt.represented n + unit ∧ 2 * fmt.represented n ≤ 2*n + unit := by
  have pos : 0 < 10 ^ fmt.shift n := Nat.pow_pos (by decide)
  by_cases small : fmt.compact n
  · rw [(fmt.scientific_spec n small).2.2]
    exact nearest_spec _ _ pos
  simp only [represented,ite_eq_right small]
  omega

def mantissaLength := 1 + if fmt.places = 0 then 0 else fmt.decimalMark.length + fmt.places

theorem render_length (n : Nat) :
    (fmt.render n).length = if fmt.compact n then
      fmt.mantissaLength + fmt.exponentMark.length + (fmt.scientific n).exponent.repr.length
    else (fmt.detail n).length := by
  unfold render
  split
  · rename_i h
    have len := (fmt.scientific_spec n h).1
    simp only [String.length_append,String.length_ofList,List.length_take,
      String.length_toList,len,mantissaLength]
    split
    · simp
    · simp only [String.length_append,String.length_ofList,List.length_drop,
      String.length_toList,len]
      simp
  · rfl

private theorem digits_mono {a b : Nat} (le : a ≤ b) : a.repr.length ≤ b.repr.length := by
  have iff := Nat.length_repr_le_iff (Nat.length_repr_pos (n := b)) (n := b)
  exact (Nat.length_repr_le_iff Nat.length_repr_pos).mpr
    (Nat.lt_of_le_of_lt le (iff.mp (Nat.le_refl _)))

/-- A character budget for every balance through the supplied maximum.
Allow for both grouped text and a carry into a longer exponent. -/
def budget (maximum : Nat) :=
  let digits := maximum.repr.length
  let full := min digits (max 1 (max fmt.fullDigits fmt.places))
  let exactWidth := full + (full-1)/3 * fmt.groupMark.length
  if digits ≤ max fmt.fullDigits fmt.places then exactWidth
  else max exactWidth (fmt.mantissaLength + fmt.exponentMark.length + digits.repr.length)

theorem render_le_budget {n maximum : Nat} (le : n ≤ maximum) :
    (fmt.render n).length ≤ fmt.budget maximum := by
  have digits := digits_mono le
  rw [render_length]
  unfold budget
  dsimp only
  split
  · rename_i small
    have high : (fmt.scientific n).exponent ≤ maximum.repr.length := by
      have := (fmt.scientific_spec n small).2.1
      omega
    have := digits_mono high
    simp [compact] at small
    split <;> omega
  · rename_i big
    rw [detail_length]
    have bound : n.repr.length ≤ min maximum.repr.length (max 1 (max fmt.fullDigits fmt.places)) := by
      simp [compact] at big
      by_cases h : n = 0
      · have : n.repr.length = 1 := by rw [h]; decide
        omega
      omega
    have := Nat.mul_le_mul_right fmt.groupMark.length (Nat.div_le_div_right
      (Nat.sub_le_sub_right bound 1) (c := 3))
    split <;> omega

end CounterFormat
end Gamelib
