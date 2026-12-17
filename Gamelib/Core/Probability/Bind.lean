import Gamelib.Core.Probability.Expectation

/-! Combine dependent or independent draws and compute their expectations. -/

namespace Gamelib.Distribution

variable {A B : Type}

private def scale (k : Nat) (xs : List (B × Nat)) := xs.map fun (x,n) => (x,k*n)

private theorem scale_sum (k : Nat) (xs : List (B × Nat)) :
    ((scale k xs).map Prod.snd).sum = k * (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp [scale]
  | cons x xs ih =>
    change (scale k (x :: xs) |>.map Prod.snd).sum = _
    simp [scale,Nat.left_distrib] at ih ⊢
    exact ih

/-- Track the product before and after each branch. Scale each outcome once,
preserving the original ticket order and denominator. -/
private def combine (f : A → Distribution B) (prior : Nat) :
    List (A × Nat) → Nat × List (B × Nat)
  | [] => (1,[])
  | (a,n) :: xs =>
    let branch := f a
    let total := (branch.entries.map Prod.snd).sum
    let (den,rest) := combine f (prior * total) xs
    (total * den, scale (n * prior * den) branch.entries ++ rest)

-- Save the prefix factor for each branch. Unwind in reverse order once
-- the denominator of each suffix is known.
private structure Pending (B : Type) where
  factor : Nat
  total : Nat
  rows : List (B × Nat)

private def prependBranch (acc : Nat × List (B × Nat)) (p : Pending B) :=
  (p.total * acc.1, scale (p.factor * acc.1) p.rows ++ acc.2)

private def collect (f : A → Distribution B) (prior : Nat) (pending : List (Pending B)) :
    List (A × Nat) → Nat × List (B × Nat)
  | [] => pending.foldl prependBranch (1,[])
  | (a,n) :: xs =>
    let rows := (f a).entries
    let total := rows.foldl (fun s row => s + row.2) 0
    if xs.isEmpty then pending.foldl prependBranch (total, scale (n * prior) rows)
    else collect f (prior * total) (⟨n * prior,total,rows⟩ :: pending) xs

private def combineTR (f : A → Distribution B) (prior : Nat) (xs : List (A × Nat)) :=
  collect f prior [] xs

@[csimp] private theorem combine_eq : @combine = @combineTR := by
  funext A B f prior xs
  suffices ∀ pending, collect f prior pending xs =
      pending.foldl prependBranch (combine f prior xs) from (this []).symm
  induction xs generalizing prior with
  | nil => intro pending; rfl
  | cons row xs ih =>
    obtain ⟨a,n⟩ := row
    intro pending
    rw [collect, combine, List.sum_eq_foldl, List.foldl_map]
    split
    · rename_i h
      obtain rfl := List.isEmpty_iff.mp h
      simp [combine]
    · rw [ih, List.foldl_cons]
      rfl

private theorem mass (f : A → Distribution B) (prior : Nat) (xs : List (A × Nat)) :
    0 < (combine f prior xs).1 ∧ ((combine f prior xs).2.map Prod.snd).sum =
      (xs.map Prod.snd).sum * prior * (combine f prior xs).1 := by
  induction xs generalizing prior with
  | nil => simp [combine]
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    specialize ih (prior * ((f a).entries.map Prod.snd).sum)
    simp only [combine,List.map_append,List.sum_append,scale_sum,ih.2,List.map_cons,List.sum_cons]
    exact ⟨Nat.mul_pos (f a).positive ih.1,by rw [Nat.add_mul,Nat.add_mul]; ac_rfl⟩

def bind (d : Distribution A) (f : A → Distribution B) : Distribution B :=
  ⟨(combine f 1 d.entries).2,by
    rw [(mass f 1 d.entries).2,Nat.mul_one]
    exact Nat.mul_pos d.positive (mass f 1 d.entries).1⟩

def map (d : Distribution A) (f : A → B) : Distribution B :=
  ⟨d.entries.map (fun (a,n) => (f a,n)),by simpa [List.map_map,Function.comp_def] using d.positive⟩

private theorem product_total {C : Type} (other : Distribution B) (f : A → B → C)
    (xs : List (A × Nat)) :
    ((xs.flatMap fun (a,n) => scale n ((other.map (f a)).entries)).map Prod.snd).sum =
      (xs.map Prod.snd).sum * (other.entries.map Prod.snd).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    simp only [List.flatMap_cons,List.map_append,List.sum_append,scale_sum,ih,
      List.map_cons,List.sum_cons,Nat.add_mul]
    simp [map,List.map_map,Function.comp_def]

/-- Apply a function to independent draws. Each pair of tickets counts once,
with the right table varying fastest. -/
def productWith {C : Type} (d : Distribution A) (other : Distribution B) (f : A → B → C) :
    Distribution C :=
  ⟨d.entries.flatMap fun (a,n) => scale n ((other.map (f a)).entries),by
    rw [product_total]
    exact Nat.mul_pos d.positive other.positive⟩

local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem weighted_scale (score : A → Rat) (xs : List (A × Nat)) (k : Nat) :
    weightedSum (scale k xs) score = weightedSum xs score * k := by
  induction xs with
  | nil => simp [weightedSum,scale]
  | cons x xs ih =>
    simp only [weightedSum,scale,List.map_cons,List.sum_cons,Rat.natCast_mul,Rat.add_mul] at ih ⊢
    rw [ih]
    congr 1 <;> ac_rfl

private theorem weighted_append (score : A → Rat) (xs ys : List (A × Nat)) :
    weightedSum (xs ++ ys) score = weightedSum xs score + weightedSum ys score := by
  simp [weightedSum,List.sum_append]

private theorem weighted_combine (f : A → Distribution B) (score : B → Rat)
    (prior : Nat) (xs : List (A × Nat)) :
    weightedSum (combine f prior xs).2 score =
      weightedSum xs (fun a => (f a).expectation score) * prior * (combine f prior xs).1 := by
  induction xs generalizing prior with
  | nil => simp [combine,weightedSum]
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    simp only [combine,weighted_append,weighted_scale,ih,Rat.natCast_mul]
    rw [← expectation_total (f a) score]
    rw [weightedSum_cons,Rat.add_mul,Rat.add_mul]
    congr 1 <;> ac_rfl

private theorem expectation_scaled (d : Distribution A) (other : Distribution B)
    (score : A → Rat) (value : B → Rat) (factor : Nat)
    (total : (d.entries.map Prod.snd).sum = (other.entries.map Prod.snd).sum * factor)
    (eq : weightedSum d.entries score = weightedSum other.entries value * factor) :
    d.expectation score = other.expectation value := by
  have nz := Rat.ne_of_gt (Rat.natCast_pos.mpr d.positive)
  rw [← Rat.mul_div_cancel (a := other.expectation value) nz]
  change weightedSum d.entries score / _ = _
  congr 1
  rw [total,Rat.natCast_mul,← Rat.mul_assoc,expectation_total,eq]

/-- Average the conditional expectations using the first table's weights. -/
theorem expectation_bind (d : Distribution A) (f : A → Distribution B) (score : B → Rat) :
    (d.bind f).expectation score = d.expectation fun a => (f a).expectation score := by
  apply expectation_scaled _ _ _ _ (combine f 1 d.entries).1
  · simpa [bind] using (mass f 1 d.entries).2
  · simpa [bind] using weighted_combine f score 1 d.entries

theorem probability_bind (d : Distribution A) (f : A → Distribution B) (event : B → Bool) :
    (d.bind f).probability event = d.expectation fun a => (f a).probability event :=
  expectation_bind _ _ _

theorem expectation_map (d : Distribution A) (f : A → B) (score : B → Rat) :
    (d.map f).expectation score = d.expectation fun a => score (f a) := by
  simp [map,expectation,List.map_map,Function.comp_def]

theorem expectation_productWith {C : Type} (d : Distribution A) (other : Distribution B)
    (f : A → B → C) (score : C → Rat) :
    (d.productWith other f).expectation score =
      d.expectation fun a => other.expectation fun b => score (f a b) := by
  apply expectation_scaled _ _ _ _ (other.entries.map Prod.snd).sum
  · exact product_total other f d.entries
  · change weightedSum (d.entries.flatMap fun (a,n) => scale n ((other.map (f a)).entries)) score = _
    generalize d.entries = xs
    induction xs with
    | nil => simp [weightedSum]
    | cons x xs ih =>
      obtain ⟨a,n⟩ := x
      rw [List.flatMap_cons,weighted_append,weighted_scale,ih,← expectation_total,expectation_map]
      rw [weightedSum_cons,Rat.add_mul]
      simp only [map,List.map_map,Function.comp_def]
      congr 1 <;> ac_rfl

theorem probability_productWith {C : Type} (d : Distribution A) (other : Distribution B)
    (f : A → B → C) (event : C → Bool) :
    (d.productWith other f).probability event =
      d.expectation fun a => other.probability fun b => event (f a b) :=
  expectation_productWith _ _ _ _

theorem bind_mem (d : Distribution A) (f : A → Distribution B) {y : B}
    (mem : y ∈ (d.bind f).entries.map Prod.fst) :
    ∃ x ∈ d.entries.map Prod.fst, y ∈ (f x).entries.map Prod.fst := by
  suffices ∀ (xs : List (A × Nat)) (k : Nat), y ∈ (combine f k xs).2.map Prod.fst →
      ∃ x ∈ xs.map Prod.fst, y ∈ (f x).entries.map Prod.fst from this d.entries 1 mem
  intro xs
  induction xs with
  | nil => simp [combine]
  | cons x xs ih =>
    rintro k h
    obtain ⟨a,n⟩ := x
    simp only [combine,List.map_append,List.mem_append] at h
    rcases h with h|h
    · exact ⟨a,by simp,by simpa [scale,List.map_map,Function.comp_def] using h⟩
    · obtain ⟨v,hv,hy⟩ := ih _ h
      exact ⟨v,List.mem_cons_of_mem _ hv,hy⟩

end Gamelib.Distribution
