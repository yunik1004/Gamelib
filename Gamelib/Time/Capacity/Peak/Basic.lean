import Gamelib.Time.Capacity.Profile
import Gamelib.Time.Capacity.Peak.Selection
import Gamelib.Core.History

namespace Gamelib

namespace Capacity
variable {T : Type} (c : Capacity T)
variable {I : Type} [DecidableEq I] (owner : I) (bookings : List (Booking I T))

/-- Earliest peak tick and weighted load from one profile scan. -/
def peakPoint :=
  earliestMax (0,c.loadAt owner bookings 0) (c.profile owner bookings)

/-- Earliest tick with maximum demand. This is zero when all loads are zero. -/
def peakTime :=
  (c.peakPoint owner bookings).1

def peak := c.loadAt owner bookings (c.peakTime owner bookings)

theorem peakPoint_eq :
    c.peakPoint owner bookings = (c.peakTime owner bookings,c.peak owner bookings) := by
  exact Prod.ext rfl (earliestMax_score (c.loadAt owner bookings) 0 (c.profile owner bookings)
    (fun row hr => ((c.mem_profile owner bookings row.1 row.2).mp hr).2)).symm

private def peakValue := (c.peakPoint owner bookings).2

@[csimp] private theorem peak_fast : @peak = @peakValue := by
  funext T c I inst owner bookings
  rw [peakValue,peakPoint_eq]

theorem peak_spec (t : Nat) :
    c.loadAt owner bookings t ≤ c.peak owner bookings ∧
    (c.loadAt owner bookings t = c.peak owner bookings → c.peakTime owner bookings ≤ t) := by
  obtain ⟨u,mem,le,stable⟩ := boundaryRepresentative (0 :: boundaries owner bookings) t
    ⟨0,by simp,Nat.zero_le _⟩
  have eq : c.loadAt owner bookings t = c.loadAt owner bookings u := by
    unfold loadAt
    rw [activeAt_stable owner bookings (fun n hn => stable n (List.mem_cons_of_mem _ hn))]
  rw [eq]
  have present : u ∈ 0 :: (c.profile owner bookings).map Prod.fst := by
    rcases List.mem_cons.mp mem with rfl|cut
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨_,(c.mem_profile owner bookings u _).mpr ⟨cut,rfl⟩,rfl⟩)
  have h := earliestMax_bound (c.loadAt owner bookings) 0 (c.profile owner bookings)
    (fun row hr => ((c.mem_profile owner bookings row.1 row.2).mp hr).2) u present
  exact ⟨h.1,fun same => Nat.le_trans (h.2 same) le⟩

/-- Check an arbitrary bound without changing the configured capacity. -/
theorem peak_le_iff_forall (bound : Nat) :
    c.peak owner bookings ≤ bound ↔ ∀ t, c.loadAt owner bookings t ≤ bound :=
  ⟨fun le t => Nat.le_trans (c.peak_spec owner bookings t).1 le,
    fun ok => ok (c.peakTime owner bookings)⟩

theorem peak_sublist {xs ys : List (Booking I T)} (sub : xs.Sublist ys) :
    c.peak owner xs ≤ c.peak owner ys :=
  (c.peak_le_iff_forall owner xs _).mpr fun t =>
    Nat.le_trans (c.loadAt_sublist owner sub t) (c.peak_spec owner ys t).1

end Capacity
end Gamelib
