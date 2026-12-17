import Gamelib.Core.Foundation.Sum
import Gamelib.Core.Foundation.Lists
import Gamelib.Logic.Ranking

/-! Measure task loads and admit tasks in priority order. -/

namespace Gamelib

/-- A shared resource has a fixed limit and nonnegative demand per task. -/
structure Capacity (T : Type) where
  limit : Nat
  cost : T → Nat := fun _ => 1

namespace Capacity
variable {T : Type} (c : Capacity T)

def load (tasks : List T) := sumBy c.cost tasks

/-- Removing occurrences cannot increase total cost, even with repeated tasks. -/
theorem load_sublist {xs ys : List T} (sub : xs.Sublist ys) : c.load xs ≤ c.load ys := by
  simp only [load,sumBy_eq]
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons,List.sum_cons]; omega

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
      simp only [load,sumBy_eq,List.map_cons,List.sum_cons] at h ⊢
      omega
    · exact ih available

/-- Admit tasks in priority order. An oversized task leaves capacity for later tasks. -/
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

/-- Repeated references to the same task share one allocation. -/
def sharedLoad [DecidableEq T] (tasks : List T) := c.load tasks.eraseDups

theorem sharedLoad_le_load [DecidableEq T] (tasks : List T) :
    c.sharedLoad tasks ≤ c.load tasks :=
  sum_le_of_nodup_subset c.cost (eraseDups_nodup tasks) (fun _ h => List.mem_eraseDups.mp h)

end Capacity
end Gamelib
