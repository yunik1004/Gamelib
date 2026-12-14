import Gamelib.Time.Schedule
import Gamelib.Core.History
import Gamelib.Logic.Ranking

namespace Gamelib

/-- A shared resource has a fixed limit and nonnegative demand per task. -/
structure Capacity (T : Type) where
  limit : Nat
  cost : T → Nat := fun _ => 1

namespace Capacity
variable {T : Type} (c : Capacity T)

def load (tasks : List T) := (tasks.map c.cost).sum

/-- Admit tasks in priority order. An oversized task leaves capacity for later tasks. -/
private def takeWithin (available : Nat) : List T → List T
  | [] => []
  | t::ts => if c.cost t ≤ available then t::takeWithin (available-c.cost t) ts
    else takeWithin available ts

private theorem takeWithin_bound (available : Nat) (tasks : List T) :
    c.load (c.takeWithin available tasks) ≤ available := by
  induction tasks generalizing available with
  | nil => simp [takeWithin,load]
  | cons t ts ih =>
    rw [takeWithin]
    split
    · have h := ih (available-c.cost t)
      simp only [load,List.map_cons,List.sum_cons] at h ⊢
      omega
    · exact ih available

def select (tasks : List T) (keys : List (T → T → Ordering) := []) :=
  c.takeWithin c.limit (tasks.mergeSort (preferBy keys))

theorem select_bound (tasks : List T) (keys : List (T → T → Ordering)) :
    c.load (c.select tasks keys) ≤ c.limit := c.takeWithin_bound _ _

private theorem takeWithin_sublist (available : Nat) (tasks : List T) :
    (c.takeWithin available tasks).Sublist tasks := by
  induction tasks generalizing available with
  | nil => exact .slnil
  | cons t ts ih =>
    rw [takeWithin]
    split
    · exact (ih _).cons_cons t
    · exact (ih _).cons t

theorem select_sublist (tasks : List T) (keys : List (T → T → Ordering)) :
    (c.select tasks keys).Sublist (tasks.mergeSort (preferBy keys)) := c.takeWithin_sublist _ _

variable {I : Type} [DecidableEq I] (owner : I) (bookings : List (Booking I T))

def activeAt (t : Nat) :=
  (bookings.filter fun b => b.owner == owner && b.slot.active t).map Booking.task

def boundaries :=
  (bookings.filter (·.owner == owner) |>.flatMap fun b => [b.slot.start,b.slot.stop]).eraseDups

private def ordered (xs : List Nat) : List Nat :=
  if xs.isEmpty then [] else xs.mergeSort

private theorem ordered_nil (xs : List Nat) : ordered xs = [] ↔ xs = [] := by
  constructor
  · intro h
    unfold ordered at h
    split at h
    · rename_i empty
      simpa using empty
    · have p := List.mergeSort_perm xs (fun a b => decide (a ≤ b))
      rw [h] at p
      exact p.symm.eq_nil
  · rintro rfl; rfl

def overloads :=
  ordered ((boundaries owner bookings).filter fun t => c.limit < c.load (activeAt owner bookings t))

theorem overloads_iff : c.overloads owner bookings = [] ↔
    ∀ t, c.load (activeAt owner bookings t) ≤ c.limit := by
  simp only [overloads,ordered_nil,List.filter_eq_nil_iff,decide_eq_true_eq,Nat.not_lt]
  constructor
  · intro checked t
    by_cases hit : ∃ n ∈ boundaries owner bookings, n ≤ t
    · obtain ⟨u,mem,_,stable⟩ := boundaryRepresentative _ _ hit
      have same : activeAt owner bookings t = activeAt owner bookings u := by
        unfold activeAt
        congr 1
        apply List.filter_congr
        intro b hb
        by_cases e : b.owner = owner
        · have lo := stable b.slot.start (by
            simp [boundaries]
            exact ⟨b,⟨hb,e⟩,Or.inl rfl⟩)
          have hi := stable b.slot.stop (by
            simp [boundaries]
            exact ⟨b,⟨hb,e⟩,Or.inr rfl⟩)
          simp [Window.active,e,lo,show t < b.slot.stop ↔ u < b.slot.stop by omega]
        · simp [beq_eq_false_iff_ne.mpr e]
      rw [same]
      exact checked u mem
    · have empty : activeAt owner bookings t = [] := by
        simp [activeAt,List.filter_eq_nil_iff,Window.active]
        intro b hb eq le
        exfalso
        apply hit
        refine ⟨b.slot.start,?_,le⟩
        simp [boundaries]
        exact ⟨b,⟨hb,eq⟩,Or.inl rfl⟩
      simp [empty,load]
  · exact fun all t _ => all t

end Capacity
end Gamelib
