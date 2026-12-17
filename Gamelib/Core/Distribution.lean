/-! Draw tickets and compute exact means from positive total weights. -/

namespace Gamelib

/-- Finite integer weights are independent of the random source. -/
structure Distribution (Outcome : Type) where
  entries : List (Outcome × Nat)
  positive : 0 < (entries.map Prod.snd).sum

namespace Distribution
variable {O : Type}

/-- The number of tickets represented by raw rows, including repeated outcomes.
An empty table has zero tickets. -/
def totalWeight (xs : List (O × Nat)) := (xs.map Prod.snd).sum

private def totalWeightTR (xs : List (O × Nat)) :=
  xs.foldl (fun total row => total + row.2) 0

@[csimp] private theorem totalWeight_eq : @totalWeight = @totalWeightTR := by
  funext O xs
  simp only [totalWeight, totalWeightTR, List.sum_eq_foldl, List.foldl_map]

/-- Validate a table without reordering, combining or dropping rows.
Return none exactly when the total weight is zero. -/
def ofEntries? (xs : List (O × Nat)) : Option (Distribution O) :=
  if h : 0 < totalWeight xs then some ⟨xs, h⟩ else none

@[simp] theorem ofEntries?_eq_none (xs : List (O × Nat)) :
    ofEntries? xs = none ↔ totalWeight xs = 0 := by
  unfold ofEntries?
  split <;> simp_all <;> omega

theorem ofEntries?_eq_some (xs : List (O × Nat)) (d : Distribution O) :
    ofEntries? xs = some d ↔ xs = d.entries := by
  constructor
  · unfold ofEntries?
    split
    · intro h; cases h; rfl
    · simp
  · rintro rfl
    exact dite_eq_left d.positive

def select (xs : List (O × Nat)) (ticket : Fin (xs.map Prod.snd).sum) : O :=
  match xs with
  | [] => Fin.elim0 ticket
  | (outcome,w) :: rest =>
    if h : ticket.val < w then outcome
    else select rest ⟨ticket.val - w, by
      have bound := ticket.isLt
      simp at bound
      omega⟩

def draw (d : Distribution O) (ticket : Fin (d.entries.map Prod.snd).sum) : O :=
  select d.entries ticket

/-- Sum each score times its row weight, before dividing by the total weight. -/
def weightedSum {A : Type} (xs : List (A × Nat)) (score : A → Rat) :=
  (xs.map fun (a,n) => score a * (n : Rat)).sum

def expectation (d : Distribution O) (score : O → Rat) : Rat :=
  let weighted := d.entries.map fun (o,n) => score o * (n : Rat)
  weighted.sum / ((d.entries.map Prod.snd).sum : Rat)

/-- Compute both totals in one pass. Only positive weights require a score. -/
@[specialize] private def tallyIf {V : Type} [Add V] (keep : O → Bool) (term : O → Nat → V)
    (sum : V) (total : Nat) : List (O × Nat) → V × Nat
  | [] => (sum,total)
  | (_,0) :: rest => tallyIf keep term sum total rest
  | (a,n+1) :: rest =>
    if keep a then tallyIf keep term (sum + term a (n+1)) (total + (n+1)) rest
    else tallyIf keep term sum total rest

private abbrev tally {V : Type} [Add V] (term : O → Nat → V) :=
  tallyIf (fun _ => true) term

private theorem tallyIf_eq {V : Type} [Add V] (keep : O → Bool) (term : O → Nat → V)
    (sum : V) (total : Nat) (xs : List (O × Nat)) :
    tallyIf keep term sum total xs =
      tally term sum total (xs.filter fun x => keep x.1) := by
  induction xs generalizing sum total with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,_ | n⟩ := p <;> cases h : keep x <;>
      simp only [tally,List.filter_cons,h,tallyIf,↓reduceIte,Bool.false_eq_true] <;>
      exact ih _ _

private theorem tally_eq {V : Type} [Add V] [Zero V] (term : O → Nat → V)
    (zero : ∀ a, term a 0 = 0) (assoc : ∀ a b c : V, a + b + c = a + (b + c))
    (right : ∀ a : V, a + 0 = a)
    (sum : V) (total : Nat) (xs : List (O × Nat)) :
    tally term sum total xs =
      (sum + (xs.map fun x => term x.1 x.2).sum,total + (xs.map Prod.snd).sum) := by
  induction xs generalizing sum total with
  | nil => simp [tally,tallyIf,right]
  | cons p xs ih =>
    obtain ⟨x,_ | n⟩ := p
    · simp [tally,tallyIf,ih,zero,← assoc,right]
    · simp [tally,tallyIf,ih,assoc,Nat.add_assoc]

private def scored (xs : List (O × Nat)) (score : O → Rat) :=
  tally (fun a n => score a * (n : Rat)) 0 0 xs

private theorem scored_eq (xs : List (O × Nat)) (score : O → Rat) :
    scored xs score = (weightedSum xs score,(xs.map Prod.snd).sum) := by
  unfold scored
  rw [tally_eq _ (by simp [Rat.mul_zero]) Rat.add_assoc Rat.add_zero]
  simp [weightedSum,Rat.zero_add]

private def mean (d : Distribution O) (score : O → Rat) :=
  let (sum,total) := scored d.entries score
  sum / (total : Rat)

@[csimp] private theorem expectation_fast : @expectation = @mean := by
  funext O d score
  rw [mean,scored_eq]
  rfl

private def numerator (xs : List (O × Nat)) (score : O → Rat) :=
  (scored xs score).1

@[csimp] private theorem weightedSum_fast : @weightedSum = @numerator := by
  funext O xs score
  simp [numerator,scored_eq]

def probability (d : Distribution O) (test : O → Bool) :=
  d.expectation fun x => if test x then 1 else 0

variable {A : Type}

/-- Sum the weights of matching rows, including repeated outcomes.
An empty list or a list of zero-weight rows contributes zero. -/
def countTickets (xs : List (A × Nat)) (event : A → Bool) : Nat :=
  (xs.map fun x => if event x.1 then x.2 else 0).sum

variable (event : A → Bool)

private def counted (xs : List (A × Nat)) (event : A → Bool) :=
  tally (fun a n => if event a then n else 0) 0 0 xs

private theorem counted_eq (xs : List (A × Nat)) :
    counted xs event = (countTickets xs event,(xs.map Prod.snd).sum) := by
  unfold counted
  rw [tally_eq _ (by simp) Nat.add_assoc Nat.add_zero]
  simp [countTickets]

private def hits (xs : List (A × Nat)) (event : A → Bool) :=
  (counted xs event).1

@[csimp] private theorem countTickets_fast : @countTickets = @hits := by
  funext A xs event
  simp [hits,counted_eq]

/-- Count matching tickets without expanding the weights. -/
def matchingTickets (d : Distribution A) (event : A → Bool) : Nat :=
  countTickets d.entries event

/-- The score that pays one for each matching ticket counts the event's weight. -/
theorem weightedSum_indicator (xs : List (A × Nat)) :
    weightedSum xs (fun a => if event a then 1 else 0) = (countTickets xs event : Rat) := by
  unfold weightedSum countTickets
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]
    by_cases h : event x.1 <;> simp [h] at ih ⊢ <;> simp [ih]

theorem probability_eq_tickets (d : Distribution A) :
    d.probability event = (d.matchingTickets event : Rat) / ((d.entries.map Prod.snd).sum : Rat) := by
  exact congrArg (fun n : Rat => n / ((d.entries.map Prod.snd).sum : Rat))
    (weightedSum_indicator event d.entries)

theorem countTickets_absent [DecidableEq A] (a : A) (xs : List (A × Nat))
    (absent : a ∉ xs.map Prod.fst) :
    countTickets xs (· == a) = 0 := by
  unfold countTickets
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    rw [List.map_cons,List.sum_cons,ih absent.2]
    simp [Ne.symm absent.1]

/-- If the outcome occurs once, its row gives its entire ticket count. -/
theorem countTickets_of_mem [DecidableEq A] (rows : List (A × Nat))
    (unique : (rows.map Prod.fst).Nodup) (row : A × Nat) (mem : row ∈ rows) :
    countTickets rows (· == row.1) = row.2 := by
  induction rows with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | m
    · have h := countTickets_absent row.1 xs unique.1
      simpa [countTickets] using h
    · have ne : x.1 ≠ row.1 := fun h => unique.1 (h.symm ▸ List.mem_map_of_mem (f := Prod.fst) m)
      specialize ih unique.2 m
      simpa [countTickets,ne] using ih

private def frequency (d : Distribution A) (test : A → Bool) :=
  let (matched,total) := counted d.entries test
  (matched : Rat) / (total : Rat)

@[csimp] private theorem probability_fast : @probability = @frequency := by
  funext A d test
  rw [probability_eq_tickets,frequency,counted_eq]
  rfl

/-- Retain matching rows in order. Return none if their total weight is zero. -/
def given (d : Distribution A) (event : A → Bool) : Option (Distribution A) :=
  let xs := d.entries.filter fun x => event x.1
  if h : 0 < (xs.map Prod.snd).sum then some ⟨xs,h⟩ else none

private def givenFast (d : Distribution A) (test : A → Bool) :=
  ofEntries? (d.entries.filter fun row => test row.1)

@[csimp] private theorem given_fast : @given = @givenFast := rfl

theorem given_entries {d selected : Distribution A} {event : A → Bool}
    (ok : d.given event = some selected) :
    selected.entries = d.entries.filter fun x => event x.1 := by
  simp only [given] at ok
  split at ok
  · cases ok; rfl
  · contradiction

/-- Mean score conditioned on an event of positive weight. -/
def expectationGiven? (d : Distribution A) (event : A → Bool) (score : A → Rat) :=
  (d.given event).map (·.expectation score)

/-- Probability of the test among rows satisfying the conditioning event. -/
def probabilityGiven? (d : Distribution A) (event test : A → Bool) :=
  (d.given event).map (·.probability test)

private def conditionalMean (d : Distribution A) (event : A → Bool) (score : A → Rat) :=
  let (num,den) := tallyIf event (fun a n => score a * (n : Rat)) 0 0 d.entries
  if 0 < den then some (num / (den : Rat)) else none

@[csimp] private theorem expectationGiven_fast : @expectationGiven? = @conditionalMean := by
  funext A d event score
  rw [conditionalMean,tallyIf_eq,← scored,scored_eq]
  unfold expectationGiven? given
  dsimp only
  split <;> rfl

private def conditionalFrequency (d : Distribution A) (event test : A → Bool) :=
  let (num,den) := tallyIf event (fun a n => if test a then n else 0) 0 0 d.entries
  if 0 < den then some ((num : Rat) / (den : Rat)) else none

@[csimp] private theorem probabilityGiven_fast : @probabilityGiven? = @conditionalFrequency := by
  funext A d event test
  rw [conditionalFrequency,tallyIf_eq,← counted,counted_eq]
  unfold probabilityGiven? given
  dsimp only
  split
  · rw [Option.map_some,probability_eq_tickets]
    rfl
  · rfl

end Distribution

end Gamelib
