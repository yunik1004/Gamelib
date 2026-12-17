import Gamelib.Time.Preparation.Bookings
import Gamelib.Time.Capacity.Peak.Score

namespace Gamelib.TransitionRule.Resources

/-- A failing endpoint schedule. Active keys retain booking order and duplicates. -/
structure Failure (K : Type) where
  elapsed : Nat
  tick : Nat
  active : List K
  deriving Repr, DecidableEq

variable {I K : Type} [DecidableEq I] (use : Resources K) (owner : I)
  (scene : List (Booking I K)) (duration : Interval Nat) (ok : List K → Bool)

private def firstTick (p : Plan) :=
  let fail := fun d => Capacity.firstFailure? owner (scene ++ use.bookings owner p d) ok
  let failures := duration.mapEndpoints fail
  Option.merge min failures.1 failures.2

private theorem firstTick_spec (p : Plan) (ready : p.request + duration.last ≤ p.cut) :
    let pass := fun d t => ok (Capacity.activeAt owner (scene ++ use.bookings owner p d) t)
    match use.firstTick owner scene duration ok p with
    | none => ∀ d, duration.contains d → ∀ t, pass d t = true
    | some t => (pass duration.first t = false ∨ pass duration.last t = false) ∧
        ∀ d, duration.contains d → ∀ u < t, pass d u = true := by
  let pass := fun d t => ok (Capacity.activeAt owner (scene ++ use.bookings owner p d) t)
  have first : Capacity.FirstAt (fun t => pass duration.first t = false ∨
      pass duration.last t = false) (use.firstTick owner scene duration ok p) :=
    (Capacity.firstFailure_first owner (scene ++ use.bookings owner p duration.first) ok).merge
      (Capacity.firstFailure_first owner (scene ++ use.bookings owner p duration.last) ok)
  have all (d : Nat) (inside : duration.contains d) (t : Nat)
      (clear : ¬(pass duration.first t = false ∨ pass duration.last t = false)) :
      pass d t = true := by
    simp only [not_or,Bool.not_eq_false] at clear
    unfold pass
    rcases use.active_endpoint owner scene duration p ready d inside t with e|e <;> dsimp only at e
    · rw [e]; exact clear.1
    · rw [e]; exact clear.2
  cases h : use.firstTick owner scene duration ok p <;> rw [h] at first
  · exact fun d inside t => all d inside t (first t)
  · exact ⟨first.1,fun d inside t lt => all d inside t (first.2 t lt)⟩

/-- Check the existing scene and every phase of a plan ready by the cut.
Report the earliest failing tick. Prefer the short preparation if both endpoints fail there. -/
def firstFailure? (p : Plan) : Option (Failure K) := do
  let t ← use.firstTick owner scene duration ok p
  let active := fun d => Capacity.activeAt owner (scene ++ use.bookings owner p d) t
  let short := active duration.first
  if ok short then return ⟨duration.last,t,active duration.last⟩
  else return ⟨duration.first,t,short⟩

theorem firstFailure_spec (p : Plan) (ready : p.request + duration.last ≤ p.cut) :
    let active := fun d t => Capacity.activeAt owner (scene ++ use.bookings owner p d) t
    match use.firstFailure? owner scene duration ok p with
    | none => ∀ d, duration.contains d → ∀ t, ok (active d t) = true
    | some f => duration.contains f.elapsed ∧ f.active = active f.elapsed f.tick ∧
        ok f.active = false ∧ (ok (active duration.first f.tick) = false → f.elapsed = duration.first) ∧
        ∀ d, duration.contains d → ∀ u < f.tick, ok (active d u) = true := by
  have spec := use.firstTick_spec owner scene duration ok p ready
  unfold firstFailure?
  cases hit : use.firstTick owner scene duration ok p <;> rw [hit] at spec
  · exact spec
  · rename_i t
    simp only [bind,Option.bind,pure]
    by_cases pass : ok (Capacity.activeAt owner (scene ++ use.bookings owner p duration.first) t)
    · rw [ite_eq_left pass]
      exact ⟨⟨duration.ordered,Nat.le_refl _⟩,rfl,
        spec.1.resolve_left (by simp [pass]),by simp [pass],spec.2⟩
    · rw [ite_eq_right pass]
      exact ⟨⟨Nat.le_refl _,duration.ordered⟩,rfl,by simpa using pass,fun _ => rfl,spec.2⟩

/-- The reported tick is the first violation across all allowed preparation lengths. -/
theorem firstFailure_first (p : Plan) (ready : p.request + duration.last ≤ p.cut) :
    Capacity.FirstAt (fun t => ∃ d, duration.contains d ∧
      ok (Capacity.activeAt owner (scene ++ use.bookings owner p d) t) = false)
      ((use.firstFailure? owner scene duration ok p).map Failure.tick) := by
  have spec := use.firstFailure_spec owner scene duration ok p ready
  cases h : use.firstFailure? owner scene duration ok p <;> rw [h] at spec
  · rintro t ⟨d,inside,bad⟩
    simp [spec d inside t] at bad
  · rename_i f
    obtain ⟨inside,active,bad,_,earlier⟩ := spec
    refine ⟨⟨f.elapsed,inside,by rw [active] at bad; exact bad⟩,?_⟩
    rintro u lt ⟨d,hd,fail⟩
    simp [earlier d hd u lt] at fail

variable [DecidableEq K] (pool : Capacity K)

/-- First strict excess across the endpoint schedules. Each distinct active key
counts once toward the limit. The report retains all active bookings. -/
def firstOverload? (p : Plan) :=
  use.firstFailure? owner scene duration (fun keys => decide (pool.sharedLoad keys ≤ pool.limit)) p

theorem firstOverload_spec (p : Plan) (ready : p.request + duration.last ≤ p.cut) :
    let active := fun d t => Capacity.activeAt owner (scene ++ use.bookings owner p d) t
    match use.firstOverload? owner scene duration pool p with
    | none => ∀ d, duration.contains d → ∀ t, pool.sharedLoad (active d t) ≤ pool.limit
    | some f => duration.contains f.elapsed ∧ f.active = active f.elapsed f.tick ∧
        pool.limit < pool.sharedLoad f.active ∧
        (pool.limit < pool.sharedLoad (active duration.first f.tick) → f.elapsed = duration.first) ∧
        ∀ d, duration.contains d → ∀ u < f.tick, pool.sharedLoad (active d u) ≤ pool.limit := by
  have h := use.firstFailure_spec owner scene duration
    (fun keys => decide (pool.sharedLoad keys ≤ pool.limit)) p ready
  unfold firstOverload?
  split at h <;> simpa using h

/-- Use the report tick to test for a strict shared-load excess by a deadline. -/
theorem firstOverload_first (p : Plan) (ready : p.request + duration.last ≤ p.cut) :
    Capacity.FirstAt (fun t => ∃ d, duration.contains d ∧
      pool.limit < pool.sharedLoad (Capacity.activeAt owner (scene ++ use.bookings owner p d) t))
      ((use.firstOverload? owner scene duration pool p).map Failure.tick) := by
  exact (use.firstFailure_first owner scene duration
    (fun keys => decide (pool.sharedLoad keys ≤ pool.limit)) p ready).congr (by simp)

theorem fits_iff_no_overload (request cut : TransitionRule) (cycles : List Cycle)
    (lo hi hold : Nat) (p : Plan) :
    use.Fits owner scene pool request cut duration cycles lo hi hold p ↔
      request.Buffered cut duration cycles lo hi hold p ∧
        use.firstOverload? owner scene duration pool p = none := by
  refine and_congr_right fun timing => ?_
  have ready := ((request.buffered_iff cut duration cycles lo hi hold p).mp timing).2.2.2.2.2.1
  have spec := use.firstOverload_spec owner scene duration pool p ready
  cases h : use.firstOverload? owner scene duration pool p <;> rw [h] at spec
  · exact iff_of_true spec rfl
  · rename_i f
    obtain ⟨inside,active,over,_⟩ := spec
    rw [active] at over
    exact iff_of_false (fun safe => Nat.not_le.mpr over (safe f.elapsed inside f.tick)) (by simp)

end Gamelib.TransitionRule.Resources
