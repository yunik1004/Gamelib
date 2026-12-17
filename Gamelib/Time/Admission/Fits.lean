import Gamelib.Time.Schedule.Booking

/-! Capacity constraints for complete windows in one shared pool. -/

namespace Gamelib.Window

variable {A : Type}

/-- Every retained request occupies one slot throughout its half-open window. -/
def Fits (slot : A → Window) (limit : Nat) (xs : List A) :=
  ∀ t, xs.countP (fun x => (slot x).active t) ≤ limit

variable {slot : A → Window} {limit : Nat} {xs ys : List A}

theorem Fits.mono (ok : Fits slot limit xs) {larger : Nat} (h : limit ≤ larger) :
    Fits slot larger xs := fun t => Nat.le_trans (ok t) h

theorem Fits.sublist (ok : Fits slot limit xs) (sub : ys.Sublist xs) :
    Fits slot limit ys := fun t => Nat.le_trans sub.countP_le (ok t)

theorem Fits.perm (ok : Fits slot limit xs) (p : xs.Perm ys) : Fits slot limit ys := by
  intro t
  rw [← p.countP_eq]
  exact ok t

theorem fits_map_iff {B : Type} (slot : A → Window) (limit : Nat) (f : B → A) (items : List B) :
    Fits slot limit (items.map f) ↔ Fits (slot ∘ f) limit items := by
  simp only [Fits,List.countP_map]
  rfl

end Gamelib.Window

namespace Gamelib.Booking

/-- A list fits one channel exactly when no pair of occurrences overlaps.
All owners in the list share that channel. -/
theorem fits_one_iff {I T : Type} (xs : List (Booking I T)) :
    Window.Fits Booking.slot 1 xs ↔ xs.Pairwise Compatible := by
  induction xs with
  | nil => simp [Window.Fits]
  | cons x xs ih =>
    rw [List.pairwise_cons]
    constructor
    · intro ok
      refine ⟨?_,ih.mp (ok.sublist ((List.Sublist.refl _).cons x))⟩
      intro y mem
      apply Bool.eq_false_iff.mpr
      intro overlap
      obtain ⟨t,on,hit⟩ := (Window.shared x.slot y.slot).mp overlap
      have bound := ok t
      rw [List.countP_cons_of_pos (p := fun b : Booking I T => b.slot.active t) on,
        List.countP_eq_length_filter] at bound
      have pos : 0 < (xs.filter fun b => b.slot.active t).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨mem,hit⟩)
      omega
    · rintro ⟨avoid,tail⟩ t
      rw [List.countP_eq_length_filter,List.filter_cons]
      split
      · rename_i active
        have empty : (xs.filter fun b => b.slot.active t) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y mem hit
          have both := (Window.shared x.slot y.slot).mpr ⟨t,active,hit⟩
          exact Bool.noConfusion ((avoid y mem).symm.trans both)
        simp [empty]
      · rw [← List.countP_eq_length_filter]
        exact ih.mpr tail t

end Gamelib.Booking
