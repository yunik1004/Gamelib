import Gamelib.Core.Scale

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

/-- Merge equal outcomes before expanding another stochastic step. -/
def compact [DecidableEq A] (d : Distribution A) : Distribution A :=
  let rec insert (a : A) (n : Nat) : List (A × Nat) → List (A × Nat)
    | [] => [(a,n)]
    | (b,m) :: xs => if a = b then (b,n+m)::xs else (b,m)::insert a n xs
  let xs := d.entries.foldl (fun acc (a,n) => insert a n acc) []
  let divisor := xs.foldl (fun g x => Nat.gcd g x.2) 0
  let reduced := xs.filterMap fun (a,n) => if n == 0 then none else some (a,n / divisor)
  if h : 0 < (reduced.map Prod.snd).sum then ⟨reduced,h⟩ else d

def evolve [DecidableEq A] (d : Distribution A) (step : A → Distribution A) (ticks : Nat) :=
  Nat.repeat (fun current : Distribution A => (current.bind step).compact) ticks d

end Gamelib.Distribution
