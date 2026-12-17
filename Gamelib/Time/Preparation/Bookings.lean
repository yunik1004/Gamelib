import Gamelib.Core.Foundation.Types
import Gamelib.Time.Transition.Timing
import Gamelib.Time.Schedule.Booking
import Gamelib.Time.Capacity.Admission

namespace Gamelib

namespace TransitionRule.Plan
variable {I K : Type} (p : Plan) (owner : I) (keys : List K) (elapsed : Nat)

/-- Book the waiting period after preparation finishes. Use the shortest
duration to reserve enough time for every completion. -/
def reserve : List (Booking I K) :=
  if h : p.request + elapsed < p.cut then
    keys.map fun k => ⟨owner,k,⟨p.request+elapsed,p.cut,h⟩⟩
  else []

theorem activeAt_reserve [DecidableEq I] (t : Nat) :
    Capacity.activeAt owner (p.reserve owner keys elapsed) t =
      if p.request+elapsed ≤ t ∧ t < p.cut then keys else [] := by
  unfold reserve
  split
  · by_cases h : p.request+elapsed ≤ t ∧ t < p.cut <;>
      simp [Capacity.activeAt,List.filter_map,Function.comp_def,Window.active,h]
  · rw [ite_eq_right (by omega)]
    rfl

end TransitionRule.Plan

namespace TransitionRule

/-- Shared resources used during preparation, while waiting and for a fixed
number of ticks starting at the cut. Each list describes the entire phase. -/
structure Resources (K : Type) where
  preparing : List K := []
  waiting : List K := []
  playing : List K := []
  playTicks : Nat := 0

namespace Resources
variable {I K : Type} (use : Resources K) (owner : I)

/-- Book the three half-open phases for one realized preparation time. -/
def bookings (p : Plan) (elapsed : Nat) : List (Booking I K) :=
  (Plan.mk p.request (p.request+elapsed)).reserve owner use.preparing 0 ++
  p.reserve owner use.waiting elapsed ++
  (Plan.mk p.cut (p.cut+use.playTicks)).reserve owner use.playing 0

variable [DecidableEq I]

theorem activeAt_bookings (p : Plan) (elapsed t : Nat) (ready : p.request + elapsed ≤ p.cut) :
    Capacity.activeAt owner (use.bookings owner p elapsed) t =
      if p.request ≤ t ∧ t < p.request+elapsed then use.preparing
      else if p.request+elapsed ≤ t ∧ t < p.cut then use.waiting
      else if p.cut ≤ t ∧ t < p.cut+use.playTicks then use.playing
      else [] := by
  have app (xs ys : List (Booking I K)) : Capacity.activeAt owner (xs ++ ys) t =
      Capacity.activeAt owner xs t ++ Capacity.activeAt owner ys t := by
    simp [Capacity.activeAt]
  simp only [bookings,app,Plan.activeAt_reserve,Nat.add_zero]
  repeat' first | omega | split
  all_goals simp

variable [DecidableEq K] (scene : List (Booking I K)) (pool : Capacity K)
  (request cut : TransitionRule) (duration : Interval Nat) (cycles : List Cycle) (lo hi hold : Nat)

/-- Every possible phase schedule must fit alongside the existing scene. -/
def Fits (p : Plan) :=
  request.Buffered cut duration cycles lo hi hold p ∧
    ∀ d, duration.contains d → ∀ t,
      pool.sharedLoad (Capacity.activeAt owner (scene ++ use.bookings owner p d) t) ≤ pool.limit

omit [DecidableEq K] in
/-- At each tick of a ready plan, the active keys for any permitted duration
match those of the shortest or longest duration, including duplicate keys. -/
theorem active_endpoint (p : Plan) (ready : p.request + duration.last ≤ p.cut)
    (d : Nat) (inside : duration.contains d) (t : Nat) :
    let active := fun n => Capacity.activeAt owner (scene ++ use.bookings owner p n) t
    active d = active duration.first ∨ active d = active duration.last := by
  let bs := fun n => scene ++ use.bookings owner p n
  have ord := duration.ordered
  unfold Interval.contains at inside
  have same (a b : Nat) (ha : p.request+a ≤ p.cut) (hb : p.request+b ≤ p.cut)
      (side : t < p.request+a ↔ t < p.request+b) :
      Capacity.activeAt owner (bs a) t = Capacity.activeAt owner (bs b) t := by
    have app (n : Nat) : Capacity.activeAt owner (bs n) t =
        Capacity.activeAt owner scene t ++ Capacity.activeAt owner (use.bookings owner p n) t := by
      simp [bs,Capacity.activeAt]
    rw [app,app,use.activeAt_bookings owner p a t ha,use.activeAt_bookings owner p b t hb]
    simp only [side,show p.request+a ≤ t ↔ p.request+b ≤ t by omega]
  by_cases before : t < p.request+d
  · exact .inr (same d duration.last (by omega) ready (by omega))
  · exact .inl (same d duration.first (by omega) (by omega) (by omega))

end Resources
end TransitionRule
end Gamelib
