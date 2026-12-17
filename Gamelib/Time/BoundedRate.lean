import Gamelib.Time.BoundedRate.Basic
import Gamelib.Time.RateTarget
import Gamelib.Time.TimedModifier.Value

/-! Evolve a bounded resource across scheduled changes in its rate. -/

namespace Gamelib.Tuning
namespace Level

variable {p : Tuning}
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
