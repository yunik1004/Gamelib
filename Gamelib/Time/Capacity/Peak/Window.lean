import Gamelib.Time.Capacity.Profile
import Gamelib.Time.Capacity.Peak.Selection
import Gamelib.Core.History

namespace Gamelib

namespace Capacity
variable {T : Type} (c : Capacity T)
variable {I : Type} [DecidableEq I] (owner : I) (bookings : List (Booking I T))

/-- Peak weighted demand inside a half-open window, including tasks already
active at its start. Sample the start and the changes inside the window. -/
def peakDuring (w : Window) : Nat :=
  let inside := (c.profile owner bookings).filter fun row => w.active row.1
  (c.loadAt owner bookings w.start :: inside.map Prod.snd).max (by simp)

/-- Earliest peak tick and weighted load within the half-open window. -/
def peakPointDuring (w : Window) :=
  earliestMax (w.start,c.loadAt owner bookings w.start)
    ((c.profile owner bookings).filter fun row => w.active row.1)

/-- First tick of maximum load in the half-open window, on the original clock.
If the load stays constant, return the start even when there are no bookings. -/
def peakTimeDuring (w : Window) :=
  (c.peakPointDuring owner bookings w).1

private theorem maxValue (seed : Nat × Nat) (rows : List (Nat × Nat)) :
    (earliestMax seed rows).2 = (seed.2 :: rows.map Prod.snd).max (by simp) := by
  have h := earliestMax_spec seed rows
  symm
  apply (List.max_eq_iff _).mpr
  rw [← List.map_cons]
  refine ⟨List.mem_map_of_mem h.1,?_⟩
  intro value mem
  obtain ⟨row,hit,rfl⟩ := List.mem_map.mp mem
  exact (h.2 row hit).1

theorem peakPointDuring_eq (w : Window) :
    c.peakPointDuring owner bookings w =
      (c.peakTimeDuring owner bookings w,c.peakDuring owner bookings w) :=
  Prod.ext rfl (maxValue _ _)

theorem peakDuring_at (w : Window) :
    w.active (c.peakTimeDuring owner bookings w) ∧
    c.loadAt owner bookings (c.peakTimeDuring owner bookings w) = c.peakDuring owner bookings w := by
  have mem := (earliestMax_spec (w.start,c.loadAt owner bookings w.start)
    ((c.profile owner bookings).filter fun row => w.active row.1)).1
  rw [← peakPointDuring,peakPointDuring_eq] at mem
  rcases List.mem_cons.mp mem with eq | hit
  · obtain ⟨time,value⟩ := Prod.mk.inj eq
    simp [time,value,Window.active,w.ordered]
  · obtain ⟨row,on⟩ := List.mem_filter.mp hit
    exact ⟨on,((c.mem_profile owner bookings _ _).mp row).2⟩

private def windowValue (w : Window) := (c.peakPointDuring owner bookings w).2

@[csimp] private theorem peakDuring_fast : @peakDuring = @windowValue := by
  funext T c I inst owner bookings w
  rw [windowValue,peakPointDuring_eq]

theorem peakDuring_spec (w : Window) (t : Nat) (on : w.active t) :
    c.loadAt owner bookings t ≤ c.peakDuring owner bookings w ∧
    (c.loadAt owner bookings t = c.peakDuring owner bookings w →
      c.peakTimeDuring owner bookings w ≤ t) := by
  have range : w.start ≤ t ∧ t < w.stop := by simpa [Window.active] using on
  obtain ⟨u,mem,le,stable⟩ := boundaryRepresentative (w.start :: boundaries owner bookings) t
    ⟨w.start,by simp,range.1⟩
  have eq : c.loadAt owner bookings t = c.loadAt owner bookings u := by
    unfold loadAt
    rw [activeAt_stable owner bookings (fun n hn => stable n (List.mem_cons_of_mem _ hn))]
  let rows := (c.profile owner bookings).filter fun row => w.active row.1
  have best := (earliestMax_spec (w.start,c.loadAt owner bookings w.start) rows).2
  rw [← peakPointDuring,peakPointDuring_eq] at best
  have hit := best (u,c.loadAt owner bookings u) (by
    rcases List.mem_cons.mp mem with rfl | cut
    · exact List.mem_cons_self
    · have start := (stable w.start (by simp)).mp range.1
      exact List.mem_cons_of_mem _ (List.mem_filter.mpr
        ⟨(c.mem_profile owner bookings u _).mpr ⟨cut,rfl⟩,
          by simp [Window.active,start,Nat.lt_of_le_of_lt le range.2]⟩))
  rw [eq]
  exact ⟨hit.1,fun same => Nat.le_trans (hit.2 same) le⟩

theorem peakDuring_le_iff (w : Window) (bound : Nat) :
    c.peakDuring owner bookings w ≤ bound ↔
      ∀ t, w.active t → c.loadAt owner bookings t ≤ bound := by
  refine ⟨fun le t on => Nat.le_trans (c.peakDuring_spec owner bookings w t on).1 le, ?_⟩
  intro ok
  obtain ⟨on,eq⟩ := c.peakDuring_at owner bookings w
  exact eq ▸ ok _ on

theorem peakDuring_sublist {xs ys : List (Booking I T)} (sub : xs.Sublist ys) (w : Window) :
    c.peakDuring owner xs w ≤ c.peakDuring owner ys w :=
  (c.peakDuring_le_iff owner xs w _).mpr fun t on =>
    Nat.le_trans (c.loadAt_sublist owner sub t) (c.peakDuring_spec owner ys w t on).1

end Capacity
end Gamelib
