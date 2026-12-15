import Gamelib.Time.TimedModifier

namespace Gamelib.Tuning

/-- A reading within the limits of one tuning row. -/
abbrev Level (p : Tuning) := { v : Rat // p.minimum ≤ v ∧ v ≤ p.maximum }

def initialLevel (p : Tuning) (h : p.valid) : p.Level :=
  ⟨p.initial,by simpa [valid] using h⟩

/-- Inclusive thresholds on a bounded resource. -/
inductive Threshold where
  | atLeast (target : Rat)
  | atMost (target : Rat)
  deriving Repr, DecidableEq

def Threshold.met : Threshold → Rat → Prop
  | .atLeast x, v => x ≤ v
  | .atMost x, v => v ≤ x

instance (q : Threshold) (v : Rat) : Decidable (q.met v) := by
  cases q <;> unfold Threshold.met <;> infer_instance

namespace Level

variable {p : Tuning}

/-- Apply a constant signed rate. Discard excess at either limit. -/
def advance (s : p.Level) (rate : Rat) (duration : Nat) : p.Level :=
  ⟨max p.minimum (min p.maximum (s.val + duration * rate)),by
    have := s.property
    simp only [Rat.max_def,Rat.min_def]
    grind⟩

@[simp] theorem advance_zero (s : p.Level) (rate : Rat) : s.advance rate 0 = s := by
  apply Subtype.ext
  have := s.property
  simp [advance,Rat.max_def,Rat.min_def,Rat.add_zero]
  grind

private theorem clamp_twice (s : p.Level) (a b : Rat)
    (sign : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) :
    max p.minimum (min p.maximum (s.val + (a+b))) =
      max p.minimum (min p.maximum (max p.minimum (min p.maximum (s.val+a)) + b)) := by
  have := s.property
  simp only [Rat.min_def,Rat.max_def]
  grind

theorem advance_add (s : p.Level) (rate : Rat) (a b : Nat) :
    s.advance rate (a+b) = (s.advance rate a).advance rate b := by
  apply Subtype.ext
  simp only [advance,Rat.natCast_add,Rat.add_mul]
  apply clamp_twice
  rcases (Rat.le_total : 0 ≤ rate ∨ rate ≤ 0) with up | down
  · exact Or.inl ⟨Rat.mul_nonneg Rat.natCast_nonneg up,Rat.mul_nonneg Rat.natCast_nonneg up⟩
  have neg (d : Nat) : d * rate ≤ 0 := by
    simpa using Rat.mul_le_mul_of_nonneg_left down (Rat.natCast_nonneg (a := d))
  exact Or.inr ⟨neg a,neg b⟩

variable {I T : Type} [DecidableEq I] (s : p.Level) (owner : I)
  (bookings : List (Booking I T)) (rate : List T → Rat)

/-- Advance a bounded resource using the net rate from all active tasks. -/
def evolve (start duration : Nat) : p.Level :=
  Capacity.foldSpans owner bookings (fun x xs d => advance x (rate xs) d) start duration s

theorem evolve_eq (start duration : Nat) :
    s.evolve owner bookings rate start duration =
      (List.range' start duration).foldl (fun x t =>
        advance x (rate (Capacity.activeAt owner bookings t)) 1) s :=
  Capacity.foldSpans_eq owner bookings _ (fun x xs => advance_zero x (rate xs))
    (fun x xs d => advance_add x (rate xs) d 1) start duration s

theorem evolve_add (start a b : Nat) :
    s.evolve owner bookings rate start (a+b) =
      (s.evolve owner bookings rate start a).evolve owner bookings rate (start+a) b := by
  simp only [evolve_eq,← List.range'_append,Nat.one_mul,List.foldl_append]

private def waitFor (x : p.Level) (r : Rat) : Threshold → Option Nat
  | .atLeast v =>
    if v ≤ p.minimum then some 0
    else if p.maximum < v then none
    else Capacity.delay? r (v-x.val)
  | .atMost v =>
    if p.maximum ≤ v then some 0
    else if v < p.minimum then none
    else Capacity.delay? (-r) (x.val-v)

private theorem waitFor_spec (x : p.Level) (r : Rat) (q : Threshold) :
    Capacity.FirstAt (fun d => q.met (x.advance r d).val) (x.waitFor r q) := by
  cases q with
  | atLeast v =>
    rw [waitFor]
    split
    · exact ⟨Rat.le_trans (by assumption) (x.advance r 0).property.1,by simp⟩
    split
    · intro d
      have := (x.advance r d).property
      simp only [Threshold.met]
      grind
    apply (Capacity.delay_first _ _).congr
    intro d
    simp only [advance,Threshold.met,Rat.max_def,Rat.min_def]
    grind
  | atMost v =>
    rw [waitFor]
    split
    · exact ⟨Rat.le_trans (x.advance r 0).property.2 (by assumption),by simp⟩
    split
    · intro d
      have := (x.advance r d).property
      simp only [Threshold.met]
      grind
    apply (Capacity.delay_first _ _).congr
    intro d
    simp only [advance,Threshold.met,Rat.max_def,Rat.min_def,Rat.mul_neg]
    grind

/-- Search from the current level, carrying only the amount retained at each rate change. -/
def firstLevel? (start : Nat) (q : Threshold) :=
  Capacity.firstState? owner bookings (fun x xs d => advance x (rate xs) d)
    (fun x xs => waitFor x (rate xs) q) start s

theorem firstLevel_spec (start : Nat) (q : Threshold) :
    Capacity.FirstAt (fun d => q.met (s.evolve owner bookings rate start d).val)
      (s.firstLevel? owner bookings rate start q) :=
  Capacity.firstState_spec owner bookings _ _ (fun x : p.Level => q.met x.val)
    (fun x xs => advance_zero x (rate xs))
    (fun x xs d => advance_add x (rate xs) d 1)
    (fun x xs => waitFor_spec x (rate xs) q) start s

end Level
end Gamelib.Tuning

namespace Gamelib.TimedEffect

variable {K : Type} {p : Tuning} (plan : Plan K (List Modifier)) (base : Rat) (s : p.Level)

/-- Modifiers affect the per-tick rate. The resource itself stays within its limits. -/
def balance (start duration : Nat) : p.Level :=
  s.evolve () plan (evaluate base) start duration

theorem balance_eq (start duration : Nat) :
    balance plan base s start duration =
      (List.range' start duration).foldl (fun x t =>
        Tuning.Level.advance x (value plan base t) 1) s :=
  s.evolve_eq () plan (evaluate base) start duration

theorem balance_add (start a b : Nat) :
    balance plan base s start (a+b) =
      balance plan base (balance plan base s start a) (start+a) b :=
  s.evolve_add () plan (evaluate base) start a b

/-- Earliest elapsed time to reach a level in either direction, including the initial reading. -/
def timeToLevel? (start : Nat) (q : Tuning.Threshold) :=
  s.firstLevel? () plan (evaluate base) start q

theorem timeToLevel_spec (start : Nat) (q : Tuning.Threshold) :
    Capacity.FirstAt (fun d => q.met (balance plan base s start d).val)
      (timeToLevel? plan base s start q) :=
  s.firstLevel_spec () plan (evaluate base) start q

end Gamelib.TimedEffect
