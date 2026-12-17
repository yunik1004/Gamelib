import Gamelib.Core.Foundation.Types
import Gamelib.Time.Capacity.Peak.Score
import Gamelib.Time.Transition.Timing
import Gamelib.Time.Preparation.Bookings

namespace Gamelib

namespace TransitionRule

namespace Resources
variable {I K : Type} (use : Resources K) (owner : I)
variable [DecidableEq I]

variable [DecidableEq K] (scene : List (Booking I K)) (pool : Capacity K)
  (request cut : TransitionRule) (duration : Interval Nat) (cycles : List Cycle) (lo hi hold : Nat)

variable (cost : K → Nat)

/-- Worst shared load across all completion times of a ready plan. -/
def requiredLimit (p : Plan) : Nat :=
  let peak := fun d => Capacity.peakBy owner (scene ++ use.bookings owner p d)
    (Capacity.mk 0 cost).sharedLoad
  let peaks := duration.mapEndpoints peak
  max peaks.1 peaks.2

theorem fits_iff_requiredLimit (p : Plan) :
    use.Fits owner scene pool request cut duration cycles lo hi hold p ↔
      request.Buffered cut duration cycles lo hi hold p ∧
      use.requiredLimit owner scene duration pool.cost p ≤ pool.limit := by
  let bs := fun d => scene ++ use.bookings owner p d
  change (_ ∧ _) ↔ (_ ∧ max (Capacity.peakBy owner (bs duration.first) pool.sharedLoad)
    (Capacity.peakBy owner (bs duration.last) pool.sharedLoad) ≤ pool.limit)
  rw [Nat.max_le,pool.sharedPeak_le_iff,pool.sharedPeak_le_iff]
  have ord := duration.ordered
  constructor
  · exact fun ⟨ok,fits⟩ => ⟨ok,fits _ ⟨Nat.le_refl _,ord⟩,fits _ ⟨ord,Nat.le_refl _⟩⟩
  rintro ⟨ok,short,long⟩
  refine ⟨ok,?_⟩
  intro d inside t
  have ready := ((request.buffered_iff cut duration cycles lo hi hold p).mp ok).2.2.2.2.2.1
  rcases use.active_endpoint owner scene duration p ready d inside t with h|h <;> dsimp only at h
  · rw [h]
    exact short t
  · rw [h]
    exact long t

/-- Check all timing rules and the worst shared load of a fixed plan. -/
instance instDecidableFits (p : Plan) :
    Decidable (use.Fits owner scene pool request cut duration cycles lo hi hold p) :=
  decidable_of_iff _ (use.fits_iff_requiredLimit owner scene pool request cut duration cycles lo hi hold p).symm

end Resources
end TransitionRule
end Gamelib
