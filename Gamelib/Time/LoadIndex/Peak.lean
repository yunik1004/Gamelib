import Gamelib.Time.LoadIndex.Bookings
import Gamelib.Time.Capacity.Peak.Window

namespace Gamelib.LoadIndex

variable {idx : LoadIndex}
variable {T I : Type} [DecidableEq I] (c : Capacity T) (owner : I)
  (bs : List (Booking I T))

theorem Represents.peakDuring_eq (h : idx.Represents (c.loadAt owner bs)) (w : Window)
    (inside : w.stop ≤ idx.stop) : idx.peakDuring w = c.peakDuring owner bs w := by
  apply Nat.le_antisymm
  · apply (h.peakDuring_iff w _).mpr
    exact fun t _ live => (c.peakDuring_le_iff owner bs w _).mp (Nat.le_refl _) t live
  · apply (c.peakDuring_le_iff owner bs w _).mpr
    intro t live
    have lt : t < w.stop := of_decide_eq_true (Bool.and_eq_true_iff.mp live).2
    exact (h.peakDuring_iff w _).mp (Nat.le_refl _) t (by omega) live

/-- Restrict the calendar query to indexed ticks before choosing the peak.
A larger peak beyond the horizon cannot hide an earlier, smaller one. -/
theorem Represents.peakPointDuring_clip (h : idx.Represents (c.loadAt owner bs)) (w : Window) :
    idx.peakPointDuring? w =
      if inside : w.start < idx.stop then
        some (c.peakPointDuring owner bs
          ⟨w.start,min w.stop idx.stop,by have := w.ordered; omega⟩)
      else none := by
  split
  · rename_i inside
    let clipped : Window := ⟨w.start,min w.stop idx.stop,by have := w.ordered; omega⟩
    have active (t : Nat) : clipped.active t ↔ t < idx.stop ∧ w.active t := by
      simp [Window.active,clipped]
      omega
    have spec := h.peakPointDuring_spec w
    cases eq : idx.peakPointDuring? w with
    | none => rw [eq] at spec; exact False.elim (Nat.not_le.mpr inside spec)
    | some pair =>
      obtain ⟨t,v⟩ := pair
      rw [eq] at spec
      obtain ⟨indexed,live,rfl,peak,prior⟩ := spec
      have atT := (active t).mpr ⟨indexed,live⟩
      obtain ⟨on,atPeak⟩ := c.peakDuring_at owner bs clipped
      obtain ⟨le,earliest⟩ := c.peakDuring_spec owner bs clipped t atT
      obtain ⟨lt,within⟩ := (active _).mp on
      have upper := (h.peakDuring_iff w _).mp (Nat.le_refl _) _ lt within
      have same := Nat.le_antisymm le (by omega)
      have first := Nat.le_antisymm (Nat.le_of_not_gt fun before =>
        Nat.ne_of_lt (prior _ before within) (atPeak.trans same.symm)) (earliest same)
      change some (t,c.loadAt owner bs t) = some (c.peakPointDuring owner bs clipped)
      rw [Capacity.peakPointDuring_eq,first,atPeak]
  · rename_i outside
    simp [peakPointDuring?,Nat.le_of_not_gt outside]

theorem Represents.peakPointDuring_eq (h : idx.Represents (c.loadAt owner bs)) (w : Window)
    (inside : w.stop ≤ idx.stop) :
    idx.peakPointDuring? w = some (c.peakPointDuring owner bs w) := by
  rw [h.peakPointDuring_clip c owner bs w,dite_eq_left (Nat.lt_of_lt_of_le w.ordered inside)]
  simp [Nat.min_eq_left inside]

theorem Represents.peakTimeDuring_eq (h : idx.Represents (c.loadAt owner bs)) (w : Window)
    (inside : w.stop ≤ idx.stop) :
    idx.peakTimeDuring? w = some (c.peakTimeDuring owner bs w) := by
  rw [peakTimeDuring?,h.peakPointDuring_eq c owner bs w inside,Capacity.peakPointDuring_eq]
  rfl

end Gamelib.LoadIndex
