import Gamelib.Time.Capacity.Peak.Basic
import Gamelib.Time.Capacity.Overload
import Gamelib.Time.Capacity.Admission

/-! Relate peak loads to overload reports and account for shared allocations. -/

namespace Gamelib.Capacity

variable {T : Type} (c : Capacity T)
variable {I : Type} [DecidableEq I] (owner : I) (bookings : List (Booking I T))

theorem peak_le_iff : c.peak owner bookings ≤ c.limit ↔ c.overloads owner bookings = [] := by
  rw [overloads_iff,peak_le_iff_forall]
  rfl

/-- Report each over-budget interval with its distinct keys in booking order.
Only intervals that exceed the limit before deduplication need a second check. -/
def sharedOverloadWindows [DecidableEq T] :=
  ((c.overloadWindows owner bookings).map fun p => (p.1,p.2.eraseDups)).filter
    fun p => c.limit < c.load p.2

theorem sharedOverloadWindows_iff [DecidableEq T] (t : Nat) (keys : List T) :
    (∃ w : Window, (w,keys) ∈ c.sharedOverloadWindows owner bookings ∧ w.active t) ↔
      c.limit < c.sharedLoad (activeAt owner bookings t) ∧
      keys = (activeAt owner bookings t).eraseDups := by
  constructor
  · rintro ⟨w,mem,on⟩
    obtain ⟨mapped,high⟩ := List.mem_filter.mp mem
    obtain ⟨⟨v,tasks⟩,hit,eq⟩ := List.mem_map.mp mapped
    cases eq
    obtain ⟨_,rfl⟩ := (c.overloadWindows_iff owner bookings t tasks).mp ⟨v,hit,on⟩
    exact ⟨of_decide_eq_true high,rfl⟩
  · rintro ⟨high,rfl⟩
    obtain ⟨w,hit,on⟩ := (c.overloadWindows_iff owner bookings t _).mpr
      ⟨Nat.lt_of_lt_of_le high (c.sharedLoad_le_load _),rfl⟩
    exact ⟨w,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hit,rfl⟩,decide_eq_true high⟩,on⟩

end Gamelib.Capacity
