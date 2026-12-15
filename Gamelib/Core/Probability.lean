import Gamelib.Core.Scale
import Gamelib.Core.Tickets

namespace Gamelib.Distribution
variable {A B : Type}

def certain (x : A) : Distribution A := ⟨[(x,1)],by simp⟩

/-- Percent tables require an exact total. Ordinary distributions accept relative weights. -/
def percent (xs : List (A × Nat)) (total : (xs.map Prod.snd).sum = 100 := by decide) :
    Distribution A := ⟨xs,by omega⟩

def variance (d : Distribution A) (value : A → Rat) :=
  let mean := d.expectation value
  d.expectation fun a => (value a - mean) ^ 2

def given (d : Distribution A) (event : A → Bool) : Option (Distribution A) :=
  let xs := d.entries.filter fun x => event x.1
  if h : 0 < (xs.map Prod.snd).sum then some ⟨xs,h⟩ else none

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

private def addWeight [DecidableEq A] (a : A) (n : Nat) : List (A × Nat) → List (A × Nat)
  | [] => [(a,n)]
  | (b,m) :: xs => if a = b then (b,n+m)::xs else (b,m)::addWeight a n xs

private def merged [DecidableEq A] (xs : List (A × Nat)) :=
  xs.foldl (fun acc (a,n) => addWeight a n acc) []

private def divisor (xs : List (A × Nat)) :=
  xs.foldl (fun g x => Nat.gcd g x.2) 0

private def reduceWeights (g : Nat) (xs : List (A × Nat)) :=
  xs.filterMap fun (a,n) => if n == 0 then none else some (a,n / g)

private def weighted (score : A → Rat) (xs : List (A × Nat)) :=
  (xs.map fun (a,n) => score a * (n : Rat)).sum

local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

private theorem weighted_cons (score : A → Rat) (a : A) (n : Nat) (xs : List (A × Nat)) :
    weighted score ((a,n)::xs) = score a * n + weighted score xs := by
  simp [weighted]

private theorem weighted_scale (score : A → Rat) (xs : List (A × Nat)) (k : Nat) :
    weighted score (scale k xs) = weighted score xs * k := by
  induction xs with
  | nil => simp [weighted,scale]
  | cons x xs ih =>
    simp only [weighted,scale,List.map_cons,List.sum_cons,Rat.natCast_mul,Rat.add_mul] at ih ⊢
    rw [ih]
    congr 1 <;> ac_rfl

private theorem weighted_append (score : A → Rat) (xs ys : List (A × Nat)) :
    weighted score (xs ++ ys) = weighted score xs + weighted score ys := by
  simp [weighted,List.sum_append]

private theorem expectation_total (d : Distribution A) (score : A → Rat) :
    d.expectation score * ((d.entries.map Prod.snd).sum : Rat) = weighted score d.entries :=
  Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr d.positive))

private theorem filter_mass (event : A → Bool) (d : Distribution A) :
    ((d.entries.filter fun x => event x.1).map Prod.snd).sum = d.matchingTickets event := by
  unfold matchingTickets
  generalize d.entries = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases ok : event x.1 <;> simp [ok,ih]

theorem given_isSome (d : Distribution A) (event : A → Bool) :
    (d.given event).isSome ↔ 0 < d.probability event := by
  rw [probability_pos_iff_ticketFor,ticketFor_isSome,← filter_mass]
  unfold given
  dsimp only
  split <;> simp_all

theorem given_entries {d selected : Distribution A} {event : A → Bool}
    (ok : d.given event = some selected) :
    selected.entries = d.entries.filter fun x => event x.1 := by
  simp only [given] at ok
  split at ok
  · cases ok; rfl
  · contradiction

theorem draw?_given {d selected : Distribution A} {event : A → Bool}
    (ok : d.given event = some selected) (rank : Nat) :
    selected.draw? rank = (d.ticketFor event rank).bind d.draw? :=
  draw?_filter event d selected (given_entries ok) rank

private theorem weighted_filter (event : A → Bool) (score : A → Rat) (xs : List (A × Nat)) :
    weighted score (xs.filter fun x => event x.1) =
      weighted (fun a => if event a then score a else 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,w⟩ := x
    by_cases ok : event a <;> simp [ok,weighted_cons,ih,Rat.zero_add]

theorem expectation_given {d selected : Distribution A} {event : A → Bool}
    (ok : d.given event = some selected) (score : A → Rat) :
    selected.expectation score =
      (d.expectation fun a => if event a then score a else 0) / d.probability event := by
  have pos := (given_isSome d event).mp (by simp [ok])
  have nz := Rat.ne_of_gt (Rat.natCast_pos.mpr d.positive)
  rw [← Rat.mul_div_cancel (a := selected.expectation score) (Rat.ne_of_gt pos)]
  congr 1
  rw [← Rat.mul_div_cancel (a := selected.expectation score * d.probability event) nz]
  change _ = weighted (fun a => if event a then score a else 0) d.entries / ((d.entries.map Prod.snd).sum : Rat)
  congr 1
  rw [Rat.mul_assoc,probability_eq_tickets,Rat.div_mul_cancel nz]
  have total : d.matchingTickets event = (selected.entries.map Prod.snd).sum := by
    rw [given_entries ok,filter_mass]
  rw [total,expectation_total,given_entries ok,weighted_filter]

theorem probability_given {d selected : Distribution A} {event : A → Bool}
    (ok : d.given event = some selected) (test : A → Bool) :
    selected.probability test =
      (d.probability fun a => event a && test a) / d.probability event := by
  unfold probability
  rw [expectation_given ok]
  congr 2
  funext a
  by_cases h : event a <;> simp [h]

/-- Reverse the conditioning event using its probability in the original table. -/
theorem bayes {d left right : Distribution A} {p q : A → Bool}
    (hp : d.given p = some left) (hq : d.given q = some right) :
    left.probability q = right.probability p * d.probability q / d.probability p := by
  have pos := (given_isSome d q).mp (by simp [hq])
  rw [probability_given hp,probability_given hq,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  congr 2
  funext a
  exact Bool.and_comm _ _

/-- Applying two filters preserves the row order of their intersection. -/
theorem given_given (d : Distribution A) (p q : A → Bool) :
    (d.given p).bind (fun sub => sub.given q) = d.given (fun a => p a && q a) := by
  cases h : d.given p with
  | some sub =>
    rw [Option.bind_some]
    unfold given
    simp only [given_entries h,List.filter_filter,Bool.and_comm]
  | none =>
    have no : ¬ (d.given p).isSome := by simp [h]
    rw [given_isSome,probability_pos_iff_draw] at no
    cases h' : d.given (fun a => p a && q a) with
    | none => rfl
    | some sub =>
      have pos := (given_isSome d (fun a => p a && q a)).mp (by simp [h'])
      obtain ⟨t,both⟩ := (probability_pos_iff_draw _ d).mp pos
      apply False.elim
      apply no
      exact ⟨t,by cases ht : d.draw? t <;> simp_all⟩

private theorem weighted_combine (f : A → Distribution B) (score : B → Rat)
    (prior : Nat) (xs : List (A × Nat)) :
    weighted score (combine f prior xs).2 =
      weighted (fun a => (f a).expectation score) xs * prior * (combine f prior xs).1 := by
  induction xs generalizing prior with
  | nil => simp [combine,weighted]
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    simp only [combine,weighted_append,weighted_scale,ih,Rat.natCast_mul]
    rw [← expectation_total (f a) score]
    rw [weighted_cons,Rat.add_mul,Rat.add_mul]
    congr 1 <;> ac_rfl

private theorem expectation_scaled (d : Distribution A) (other : Distribution B)
    (score : A → Rat) (value : B → Rat) (factor : Nat)
    (total : (d.entries.map Prod.snd).sum = (other.entries.map Prod.snd).sum * factor)
    (eq : weighted score d.entries = weighted value other.entries * factor) :
    d.expectation score = other.expectation value := by
  have nz := Rat.ne_of_gt (Rat.natCast_pos.mpr d.positive)
  rw [← Rat.mul_div_cancel (a := other.expectation value) nz]
  change weighted score d.entries / _ = _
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
  · change weighted score (d.entries.flatMap fun (a,n) => scale n ((other.map (f a)).entries)) = _
    generalize d.entries = xs
    induction xs with
    | nil => simp [weighted]
    | cons x xs ih =>
      obtain ⟨a,n⟩ := x
      rw [List.flatMap_cons,weighted_append,weighted_scale,ih,← expectation_total,expectation_map]
      rw [weighted_cons,Rat.add_mul]
      simp only [map,List.map_map,Function.comp_def]
      congr 1 <;> ac_rfl

theorem probability_productWith {C : Type} (d : Distribution A) (other : Distribution B)
    (f : A → B → C) (event : C → Bool) :
    (d.productWith other f).probability event =
      d.expectation fun a => other.probability fun b => event (f a b) :=
  expectation_productWith _ _ _ _

private theorem weighted_one (xs : List (A × Nat)) :
    weighted (fun _ => 1) xs = ((xs.map Prod.snd).sum : Rat) := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih => simp [weighted,Rat.natCast_add] at ih ⊢; rw [ih]

private theorem weighted_addWeight [DecidableEq A] (score : A → Rat) (a : A) (n : Nat)
    (xs : List (A × Nat)) :
    weighted score (addWeight a n xs) = score a * n + weighted score xs := by
  induction xs with
  | nil => simp [weighted,addWeight]
  | cons x xs ih =>
    obtain ⟨b,m⟩ := x
    by_cases eq : a = b
    · subst a
      simp [weighted,addWeight,Rat.natCast_add,Rat.mul_add,Rat.add_assoc]
    · simp only [addWeight,ite_eq_right eq,weighted,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      ac_rfl

private theorem weighted_merged [DecidableEq A] (score : A → Rat) (xs : List (A × Nat)) :
    weighted score (merged xs) = weighted score xs := by
  suffices ∀ acc, weighted score (xs.foldl (fun ys (a,n) => addWeight a n ys) acc) =
      weighted score xs + weighted score acc by
    simpa [merged,weighted,Rat.add_zero] using this []
  induction xs with
  | nil => simp [weighted,Rat.zero_add]
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    intro acc
    rw [List.foldl_cons,ih,weighted_addWeight]
    simp only [weighted,List.map_cons,List.sum_cons]
    ac_rfl

private theorem divides (xs : List (A × Nat)) :
    ∀ x ∈ xs, divisor xs ∣ x.2 := by
  suffices ∀ g, let d := xs.foldl (fun g x => Nat.gcd g x.2) g
                d ∣ g ∧ ∀ x ∈ xs, d ∣ x.2 from (this 0).2
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro g
    obtain ⟨dvd,rest⟩ := ih (Nat.gcd g x.2)
    simp only [List.foldl_cons,List.forall_mem_cons]
    exact ⟨Nat.dvd_trans dvd (Nat.gcd_dvd_left _ _),
      Nat.dvd_trans dvd (Nat.gcd_dvd_right _ _),rest⟩

private theorem weighted_reduce (score : A → Rat) (xs : List (A × Nat)) (g : Nat)
    (dvd : ∀ x ∈ xs, g ∣ x.2) :
    weighted score (reduceWeights g xs) * g = weighted score xs := by
  induction xs with
  | nil => simp [weighted,reduceWeights]
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    rw [List.forall_mem_cons] at dvd
    specialize ih dvd.2
    have eq : ((n/g : Nat) : Rat) * g = n := by
      rw [← Rat.natCast_mul,Nat.div_mul_cancel dvd.1]
    by_cases zero : n = 0
    · subst n
      simpa [weighted,reduceWeights,Rat.zero_add] using ih
    · simp [weighted,reduceWeights,zero,Rat.add_mul,Rat.mul_assoc,eq] at ih ⊢
      rw [ih]

private theorem scaled_weight [DecidableEq A] (score : A → Rat) (xs : List (A × Nat)) :
    weighted score (reduceWeights (divisor (merged xs)) (merged xs)) * divisor (merged xs) =
      weighted score xs := by
  rw [weighted_reduce _ _ _ (divides _),weighted_merged]

private theorem scaled_total [DecidableEq A] (xs : List (A × Nat)) :
    ((reduceWeights (divisor (merged xs)) (merged xs)).map Prod.snd).sum *
      divisor (merged xs) = (xs.map Prod.snd).sum := by
  have eq := scaled_weight (fun _ => 1) xs
  rw [weighted_one,weighted_one,← Rat.natCast_mul] at eq
  exact Rat.natCast_inj.mp eq

/-- Merge equal outcomes in first occurrence order, drop zero weights and
divide the remaining weights by their greatest common divisor. -/
def compact [DecidableEq A] (d : Distribution A) : Distribution A :=
  let xs := merged d.entries
  ⟨reduceWeights (divisor xs) xs,by
    have pos := d.positive
    rw [← scaled_total d.entries] at pos
    exact Nat.pos_of_mul_pos_right pos⟩

private theorem addWeight_keys [DecidableEq A] (a : A) (n : Nat) (xs : List (A × Nat)) :
    (addWeight a n xs).map Prod.fst =
      if a ∈ xs.map Prod.fst then xs.map Prod.fst else xs.map Prod.fst ++ [a] := by
  induction xs with
  | nil => simp [addWeight]
  | cons x xs ih =>
    obtain ⟨b,m⟩ := x
    by_cases eq : a = b
    · simp [addWeight,eq]
    · simp only [addWeight,ite_eq_right eq,List.map_cons,ih,List.mem_cons]
      split <;> simp_all

private theorem merged_nodup [DecidableEq A] (xs : List (A × Nat)) :
    ((merged xs).map Prod.fst).Nodup := by
  suffices ∀ acc : List (A × Nat), (acc.map Prod.fst).Nodup →
      ((xs.foldl (fun ys (a,n) => addWeight a n ys) acc).map Prod.fst).Nodup from
    this [] (by simp)
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro acc h
    apply ih
    rw [addWeight_keys]
    split
    · exact h
    · simp_all [List.nodup_append]
      rintro _ m mem rfl
      exact ‹∀ m, ¬(x.1,m) ∈ acc› m mem

private theorem reduced_keys (xs : List (A × Nat)) (g : Nat) :
    ((reduceWeights g xs).map Prod.fst).Sublist (xs.map Prod.fst) := by
  induction xs with
  | nil => simp [reduceWeights]
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    by_cases zero : n = 0
    · simpa [reduceWeights,zero] using ih.cons a
    · simpa [reduceWeights,zero] using ih.cons_cons a

theorem compact_nodup [DecidableEq A] (d : Distribution A) :
    (d.compact.entries.map Prod.fst).Nodup :=
  (merged_nodup d.entries).sublist (reduced_keys _ _)

theorem compact_positive [DecidableEq A] (d : Distribution A) :
    ∀ x ∈ d.compact.entries, 0 < x.2 := by
  intro x hx
  obtain ⟨⟨a,n⟩,mem,eq⟩ := List.mem_filterMap.mp hx
  by_cases zero : n = 0
  · simp [zero] at eq
  · simp [zero] at eq
    subst x
    have cancel := Nat.div_mul_cancel (divides (merged d.entries) (a,n) mem)
    apply Nat.pos_of_mul_pos_right (b := divisor (merged d.entries))
    rw [cancel]
    exact Nat.pos_of_ne_zero zero

theorem expectation_compact [DecidableEq A] (d : Distribution A) (score : A → Rat) :
    d.compact.expectation score = d.expectation score := by
  have pos := Rat.ne_of_gt (Rat.natCast_pos.mpr d.positive)
  have reduced := Rat.ne_of_gt (Rat.natCast_pos.mpr d.compact.positive)
  change weighted score d.compact.entries / _ = weighted score d.entries / _
  rw [← Rat.mul_div_cancel (a := weighted score d.compact.entries / _) pos]
  congr 1
  have eq : ((d.entries.map Prod.snd).sum : Rat) =
      ((d.compact.entries.map Prod.snd).sum : Rat) * divisor (merged d.entries) := by
    rw [← Rat.natCast_mul]
    exact congrArg Nat.cast (scaled_total d.entries).symm
  rw [eq,← Rat.mul_assoc,Rat.div_mul_cancel reduced]
  exact scaled_weight score d.entries

theorem probability_compact [DecidableEq A] (d : Distribution A) (event : A → Bool) :
    d.compact.probability event = d.probability event :=
  expectation_compact _ _

theorem variance_compact [DecidableEq A] (d : Distribution A) (score : A → Rat) :
    d.compact.variance score = d.variance score := by
  simp only [variance,expectation_compact]

def evolve [DecidableEq A] (d : Distribution A) (step : A → Distribution A) (ticks : Nat) :=
  Nat.repeat (fun current : Distribution A => (current.bind step).compact) ticks d

/-- Raising the score of every listed outcome cannot lower the mean. -/
theorem expectation_mono (d : Distribution A) {f g : A → Rat}
    (le : ∀ x ∈ d.entries.map Prod.fst, f x ≤ g x) : d.expectation f ≤ d.expectation g := by
  have pos := Rat.natCast_pos.mpr d.positive
  apply Rat.not_lt.mp
  unfold expectation
  rw [Rat.div_lt_iff pos,Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  apply Rat.not_lt.mpr
  generalize d.entries = xs at le ⊢
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Rat.le_trans (Rat.add_le_add_right.mpr
      (Rat.mul_le_mul_of_nonneg_right (le x.1 (by simp)) Rat.natCast_nonneg))
      (Rat.add_le_add_left.mpr (ih fun y mem => le y (List.mem_cons_of_mem _ mem)))

theorem expectation_add_const (d : Distribution A) (c : Rat) (f : A → Rat) :
    d.expectation (fun x => c + f x) = c + d.expectation f := by
  have nz := Rat.ne_of_gt (Rat.natCast_pos.mpr d.positive)
  rw [← Rat.mul_div_cancel (a := c + d.expectation f) nz]
  change weighted (fun x => c + f x) d.entries / ((d.entries.map Prod.snd).sum : Rat) = _
  congr 1
  rw [Rat.add_mul,expectation_total]
  generalize d.entries = xs
  induction xs with
  | nil => simp [weighted,Rat.add_zero]
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    rw [weighted_cons,weighted_cons,ih,List.map_cons,List.sum_cons,Rat.natCast_add,
      Rat.mul_add,Rat.add_mul,Rat.add_assoc,Rat.add_assoc,← Rat.add_assoc (f a * n),
      Rat.add_comm (f a * n),Rat.add_assoc]

/-- When pointwise improvements leave the mean unchanged, a secondary comparison
on tied outcomes holds in expectation. Zero-weight entries need no special premise. -/
theorem expectation_mono_on_ties (d : Distribution A) {f g u v : A → Rat}
    (le : ∀ x, f x ≤ g x) (tie : ∀ x, f x = g x → u x ≤ v x)
    (eq : d.expectation f = d.expectation g) : d.expectation u ≤ d.expectation v := by
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr d.positive)
  have same := congrArg (fun x : Rat => x * ((d.entries.map Prod.snd).sum : Rat)) eq
  simp only [expectation_total] at same ⊢
  suffices ∀ xs, weighted f xs ≤ weighted g xs ∧
      (weighted f xs = weighted g xs → weighted u xs ≤ weighted v xs) from
    (this _).2 same
  intro xs
  induction xs with
  | nil => exact ⟨Rat.le_refl,fun _ => Rat.le_refl⟩
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    simp only [weighted_cons]
    have head := Rat.mul_le_mul_of_nonneg_right (le a) (Rat.natCast_nonneg (a := n))
    refine ⟨Rat.le_trans (Rat.add_le_add_right.mpr head) (Rat.add_le_add_left.mpr ih.1),?_⟩
    intro h
    have tail := Rat.le_antisymm ih.1 (Rat.add_le_add_left.mp
      (Rat.le_trans (Rat.add_le_add_right.mpr head) (by rw [h]; exact Rat.le_refl)))
    rw [tail] at h
    refine Rat.le_trans (Rat.add_le_add_right.mpr ?_) (Rat.add_le_add_left.mpr (ih.2 tail))
    by_cases z : n = 0
    · simp [z]
    have rev : g a * n ≤ f a * n := (Rat.add_le_add_right (c := weighted g xs)).mp (by rw [h]; exact Rat.le_refl)
    exact Rat.mul_le_mul_of_nonneg_right (tie a (Rat.le_antisymm (le a)
      (Rat.le_of_mul_le_mul_right rev (Rat.natCast_pos.mpr (by omega))))) Rat.natCast_nonneg

theorem expectation_certain (x : A) (score : A → Rat) :
    (certain x).expectation score = score x := by
  have nz : (1 : Rat) ≠ 0 := by decide
  simpa [certain,expectation,Rat.add_zero] using (Rat.mul_div_cancel (a := score x) nz)

theorem expectation_zero (d : Distribution A) : d.expectation (fun _ => 0) = 0 := by
  have h : (d.entries.map fun _ => (0 : Rat)).sum = 0 := by
    induction d.entries with
    | nil => rfl
    | cons x xs ih => simp [ih,Rat.add_zero]
  simp [expectation,h,Rat.div_def,Rat.zero_mul]

/-- Compaction cannot introduce a new outcome. -/
theorem compact_subset [DecidableEq A] (d : Distribution A) :
    d.compact.entries.map Prod.fst ⊆ d.entries.map Prod.fst := by
  apply List.Subset.trans (reduced_keys (merged d.entries) _).subset
  suffices ∀ xs acc : List (A × Nat),
      ((xs.foldl (fun ys (a,n) => addWeight a n ys) acc).map Prod.fst) ⊆
        acc.map Prod.fst ++ xs.map Prod.fst by simpa [merged] using this d.entries []
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro acc a mem
    have h := ih (addWeight x.1 x.2 acc) mem
    rw [addWeight_keys] at h
    split at h <;> simp only [List.mem_append,List.map_cons,List.mem_cons,List.not_mem_nil] at h ⊢ <;>
      grind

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

/-- Propagate an invariant that may depend on the number of transitions taken. -/
theorem evolve_preserves [DecidableEq A] (d : Distribution A) (step : A → Distribution A)
    (inv : Nat → A → Prop) (start : ∀ x ∈ d.entries.map Prod.fst, inv 0 x)
    (next : ∀ n x, inv n x → ∀ y ∈ (step x).entries.map Prod.fst, inv (n+1) y)
    (ticks : Nat) : ∀ y ∈ (d.evolve step ticks).entries.map Prod.fst, inv ticks y := by
  induction ticks with
  | zero => exact start
  | succ n ih =>
    intro y mem
    rw [evolve,Nat.repeat.eq_2] at mem
    obtain ⟨x,hx,hy⟩ := bind_mem _ step (compact_subset _ mem)
    exact next n x (ih x hx) y hy

/-- Evaluate a terminal score by averaging it one transition at a time. -/
theorem expectation_evolve [DecidableEq A] (d : Distribution A) (step : A → Distribution A)
    (ticks : Nat) (score : A → Rat) :
    (d.evolve step ticks).expectation score =
      d.expectation (Nat.repeat (fun value a => (step a).expectation value) ticks score) := by
  let back := fun (value : A → Rat) a => (step a).expectation value
  have shift (n : Nat) : ∀ s, Nat.repeat back n (back s) = back (Nat.repeat back n s) := by
    induction n with
    | zero => intro s; rfl
    | succ n ih => intro s; rw [Nat.repeat.eq_2,ih,Nat.repeat.eq_2]
  unfold evolve
  induction ticks generalizing score with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat.eq_2,expectation_compact,expectation_bind,ih,shift,Nat.repeat.eq_2 back]

/-- A score preserved in expectation by each step keeps its initial mean
after any fixed number of transitions. -/
theorem expectation_evolve_of_step [DecidableEq A] (d : Distribution A)
    (step : A → Distribution A) (score : A → Rat)
    (preserves : ∀ a, (step a).expectation score = score a) (ticks : Nat) :
    (d.evolve step ticks).expectation score = d.expectation score := by
  rw [expectation_evolve]
  congr 1
  induction ticks with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat.eq_2,ih]
    exact funext preserves

end Gamelib.Distribution
