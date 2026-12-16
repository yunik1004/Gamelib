namespace Gamelib.Series

/-- Sum the first n terms, starting at index zero. -/
def sum (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

theorem sum_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    sum n f = sum n g :=
  congrArg List.sum (List.map_congr_left fun i hi => h i (List.mem_range.mp hi))

theorem sum_succ (n : Nat) (f : Nat → Nat) : sum (n+1) f = sum n f + f n := by
  simp [sum, List.range_succ, List.sum_append]

theorem sum_split (n k : Nat) (f : Nat → Nat) :
    sum (n+k) f = sum n f + sum k (fun i => f (n+i)) := by
  simp [sum, List.range_add, List.sum_append, Function.comp_def]

theorem sum_const (n a : Nat) : sum n (fun _ => a) = n*a := by
  simp [sum, List.map_const', List.sum_replicate_nat]

theorem sum_add (n : Nat) (f g : Nat → Nat) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_succ, ih, sum_succ n f, sum_succ n g]; omega

theorem sum_mul (n a : Nat) (f : Nat → Nat) :
    sum n (fun i => a * f i) = a * sum n f := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum_succ, ih, sum_succ, Nat.mul_add]

theorem sum_sub {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, g i ≤ f i) :
    sum n (fun i => f i - g i) = sum n f - sum n g := by
  have eq : sum n (fun i => f i - g i) + sum n g = sum n f := by
    rw [← sum_add]
    exact sum_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

theorem sum_rev (n : Nat) (f : Nat → Nat) :
    sum n f = sum n (fun i => f (n-1-i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_succ, ih, Nat.add_comm n 1, sum_split 1 n]
    have one (g : Nat → Nat) : sum 1 g = g 0 := by simp [sum]
    rw [one, Nat.add_comm (sum n _)]
    congr 1
    · simp
    · apply sum_congr
      intro i _
      congr 1
      omega

private theorem swap (n k : Nat) (f : Nat → Nat → Nat) :
    sum n (fun i => sum k (f i)) = sum k (fun j => sum n (fun i => f i j)) := by
  induction n with
  | zero => simp [show ∀ g, sum 0 g = 0 from fun _ => rfl, sum_const]
  | succ n ih =>
    rw [sum_succ, ih]
    simp only [sum_succ, sum_add]

private theorem tally (n v : Nat) (le : v ≤ n) :
    sum n (fun i => if i < v then 1 else 0) = v := by
  induction n with
  | zero => simp [sum, show v = 0 by omega]
  | succ n ih =>
    rw [sum_succ]
    by_cases h : v ≤ n
    · rw [ih h, ite_eq_right (by omega), Nat.add_zero]
    · rw [sum_congr (g := fun _ => 1) (fun i hi => ite_eq_left (by omega)),
        sum_const, ite_eq_left (by omega)]
      omega

private theorem flipped (n v : Nat) (le : v ≤ n) :
    sum n (fun i => if n-i ≤ v then 1 else 0) = v := by
  rw [sum_rev]
  refine Eq.trans (sum_congr ?_) (tally n v le)
  intro i hi
  split <;> split <;> omega

-- Count the same lattice points by columns, starting at the opposite corner.
private theorem transpose (n a b m : Nat) (ha : 0 < a) (hb : b < m) :
    sum n (fun i => (a*i+b)/m) =
      sum ((a*n+b)/m) (fun j => (m*j+(a*n+b)%m)/a) := by
  let y := (a*n+b)/m
  let r := (a*n+b)%m
  have hm : 0 < m := by omega
  have id : r + m*y = a*n+b := Nat.mod_add_div _ _
  rw [sum_rev n]
  let test := fun i j => if y-j ≤ (a*(n-1-i)+b)/m then 1 else 0
  have row : ∀ i < n, (a*(n-1-i)+b)/m = sum y (test i) := by
    intro i _
    exact (flipped _ _ (Nat.div_le_div_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left a (by omega)) b))).symm
  rw [sum_congr row, swap n y test]
  apply sum_congr
  intro j hj
  change j < y at hj
  have bound : (m*j+r)/a ≤ n := by
    have lt := Nat.mul_le_mul_left m hj
    rw [Nat.mul_succ] at lt
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul ha, Nat.succ_mul, Nat.mul_comm n a]
    omega
  refine Eq.trans (sum_congr ?_) (tally _ _ bound)
  intro i hi
  have le : m*j ≤ m*y := Nat.mul_le_mul_left m (by omega)
  have eq : a*(n-1-i) + a*(i+1) = a*n := by rw [← Nat.mul_add, show n-1-i+(i+1)=n by omega]
  unfold test
  have same : y-j ≤ (a*(n-1-i)+b)/m ↔ i < (m*j+r)/a := by
    rw [Nat.le_div_iff_mul_le hm, Nat.mul_comm (y-j), Nat.mul_sub,
      Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le ha, Nat.mul_comm (i+1)]
    omega
  simp only [same]
  rfl

private theorem triangle (n : Nat) : sum n (fun i => i) = n*(n-1)/2 := by
  have twice : sum n (fun i => i) * 2 = n*(n-1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum_succ, Nat.add_mul, ih]
      cases n with
      | zero => rfl
      | succ k =>
        simp only [Nat.succ_sub_one]
        rw [Nat.succ_mul (k+1), Nat.mul_succ (k+1) k]
        omega
  rw [← twice, Nat.mul_div_cancel _ (by decide)]

/-- Sum (step*i + base)/denom for 0 ≤ i < n, rounding each term down.
The recursion follows the Euclidean algorithm. A zero denominator gives zero
as in natural number division. -/
def floorSum (n step base denom : Nat) : Nat :=
  if _h : 0 < denom then
    let a := step % denom
    let b := base % denom
    let whole := (step/denom) * (n*(n-1)/2) + n*(base/denom)
    if a*n+b < denom then whole else
      whole + floorSum ((a*n+b)/denom) denom ((a*n+b)%denom) a
  else 0
termination_by denom
decreasing_by exact Nat.mod_lt _ _h

private theorem decompose (a b m i : Nat) (hm : 0 < m) :
    (a*i+b)/m = (a/m)*i + b/m + (a%m*i+b%m)/m := by
  have eq : a*i+b = a%m*i+b%m + m*((a/m)*i+b/m) := by
    have ha := congrArg (· * i) (Nat.mod_add_div a m)
    rw [Nat.add_mul, Nat.mul_assoc] at ha
    rw [Nat.mul_add]
    have hb := Nat.mod_add_div b m
    omega
  rw [eq, Nat.add_mul_div_left _ _ hm, Nat.add_comm]

theorem floorSum_eq (n step base denom : Nat) :
    floorSum n step base denom = sum n (fun i => (step*i+base)/denom) := by
  rw [floorSum]
  by_cases hm : 0 < denom
  · rw [dite_eq_left hm, sum_congr (fun i _ => decompose step base denom i hm),
      sum_add, sum_add, sum_mul, triangle, sum_const]
    dsimp only
    split
    · rename_i small
      have zero (i : Nat) (hi : i < n) : (step%denom*i+base%denom)/denom = 0 := by
        have := Nat.mul_le_mul_left (step%denom) (Nat.le_of_lt hi)
        exact Nat.div_eq_of_lt (by omega)
      rw [sum_congr zero, sum_const, Nat.mul_zero, Nat.add_zero]
    · rename_i large
      have pos : 0 < step%denom := by
        apply Nat.pos_of_ne_zero
        intro zero
        rw [zero, Nat.zero_mul, Nat.zero_add] at large
        exact large (Nat.mod_lt _ hm)
      rw [transpose _ _ _ _ pos (Nat.mod_lt base hm), floorSum_eq]
  · simp [show denom = 0 by omega, sum_const]
termination_by denom
decreasing_by exact Nat.mod_lt _ hm

end Gamelib.Series
