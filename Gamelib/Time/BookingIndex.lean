import Gamelib.Time.Schedule
import Std.Data.HashSet

namespace Gamelib

/-- Reuse one calendar for point queries. Results follow booking order, including duplicates. -/
structure BookingIndex (T : Type) where
  lookup : Nat → List T

namespace BookingIndex
variable {T I : Type}

/-- The hull covers every slot below this node. The continuation preserves input order. -/
private structure Node (T : Type) where
  first : Nat
  stop : Nat
  collect : Nat → List T → List T

private def read (x : Node T) (t : Nat) (tail : List T) :=
  if x.first ≤ t ∧ t < x.stop then x.collect t tail else tail

private def join (l r : Node T) : Node T :=
  ⟨min l.first r.first,max l.stop r.stop,fun t tail => read l t (read r t tail)⟩

private theorem read_join (l r : Node T) (t : Nat) (tail : List T) :
    read (join l r) t tail = read l t (read r t tail) := by
  simp only [read,join]
  grind

private def tree (xs : List (Booking I T)) : Node T :=
  match xs with
  | [] => ⟨0,0,fun _ tail => tail⟩
  | [b] => ⟨b.slot.start,b.slot.stop,fun _ tail => b.task :: tail⟩
  | a :: b :: rest =>
    let xs := a :: b :: rest
    let mid := xs.length / 2
    join (tree (xs.take mid)) (tree (xs.drop mid))
termination_by xs.length
decreasing_by all_goals simp <;> omega

private theorem read_tree (xs : List (Booking I T)) (t : Nat) (tail : List T) :
    read (tree xs) t tail =
      ((xs.filter fun b => b.slot.active t).map Booking.task) ++ tail := by
  induction xs using tree.induct generalizing tail with
  | case1 => simp [read,tree]
  | case2 b =>
    simp [read,tree,Window.active,List.filter_cons]
    split <;> simp_all
  | case3 a b rest xs mid left right =>
    rw [tree,read_join,left,right,← List.append_assoc,← List.map_append,
      ← List.filter_append,List.take_append_drop]

variable [DecidableEq I] (owner : I) (bookings : List (Booking I T))

def build : BookingIndex T :=
  let root := tree (bookings.filter (·.owner == owner))
  ⟨fun t => read root t []⟩

theorem lookup_build (t : Nat) :
    (build owner bookings).lookup t =
      (bookings.filter fun b => b.owner == owner && b.slot.active t).map Booking.task := by
  simp [build,read_tree,List.filter_filter,Bool.and_comm]

private def gather (seen : Std.HashSet Nat) (out : List Nat) : List Nat → List Nat
  | [] => out.reverse
  | n :: ns =>
    if n ∈ seen then gather seen out ns else gather (seen.insert n) (n :: out) ns

private theorem gather_eq (ns out : List Nat) (seen : Std.HashSet Nat)
    (ok : ∀ n, n ∈ seen ↔ n ∈ out) :
    gather seen out ns = List.eraseDupsBy.loop (· == ·) ns out := by
  induction ns generalizing seen out with
  | nil => rfl
  | cons n ns ih =>
    rw [gather,List.eraseDupsBy.loop]
    have eq : out.any (n == ·) = true ↔ n ∈ seen := by simp [ok]
    cases h : out.any (n == ·)
    · rw [ite_eq_right (by simp [h] at eq; exact eq)]
      exact ih _ _ (by simp [ok]; grind)
    · rw [ite_eq_left (eq.mp h)]
      exact ih _ _ ok

/-- Distinct endpoints in first occurrence order, including stops. -/
def boundaries :=
  gather ∅ [] ((bookings.filter (·.owner == owner)).flatMap fun b => [b.slot.start,b.slot.stop])

theorem boundaries_eq :
    boundaries owner bookings =
      ((bookings.filter (·.owner == owner)).flatMap fun b => [b.slot.start,b.slot.stop]).eraseDups :=
  gather_eq _ [] ∅ (by simp)

end BookingIndex
end Gamelib
