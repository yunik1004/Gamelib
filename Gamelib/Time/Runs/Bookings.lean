import Gamelib.Core.Foundation.Lists
import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Grouping.Ordered
import Gamelib.Time.Schedule.Booking
import Gamelib.Time.Runs.Merge

/-! Merge overlapping bookings for each key before counting active tasks. -/

namespace Gamelib.Window

private theorem activeKey {I K : Type} [DecidableEq I] (owner : I) (k : K) (ws : List Window) (t : Nat)
    (sep : ws.Pairwise (fun a b => a.stop < b.start)) :
    Capacity.activeAt owner (ws.map fun w => (⟨owner,k,w⟩ : Booking I K)) t =
      if ws.any (·.active t) then [k] else [] := by
  induction ws with
  | nil => simp [Capacity.activeAt]
  | cons w ws ih =>
    obtain ⟨later,rest⟩ := List.pairwise_cons.mp sep
    unfold Capacity.activeAt at ih ⊢
    simp only [List.map_cons,List.filter_cons,beq_self_eq_true,Bool.true_and,List.any_cons]
    by_cases on : w.active t
    · have miss : ¬ws.any (·.active t) := by
        rintro hit
        obtain ⟨v,m,h⟩ := List.any_eq_true.mp hit
        have := later v m
        simp [active] at on h
        omega
      simp [on,ih rest,miss]
    · simp [on,ih rest]

section
variable {I K A : Type} [Ord K] [BEq K] [Hashable K]
  (owner : I) (rows : List A) (key : A → K) (spans : A → List Window)

/-- Merge coverage per key before counting concurrent tasks. Keys follow their
first appearance in the input, even when that row has no active windows. -/
def bookingsBy : List (Booking I K) :=
  let groups := groupByKey key rows
  (distinctFirst (rows.map key)).flatMap fun k =>
    (runs ((groups.getD k []).flatMap spans)).map fun w => ⟨owner,k,w⟩

variable [DecidableEq I] [Std.TransOrd K] [Std.LawfulEqOrd K] [LawfulBEq K]

theorem activeAt_bookingsBy (t : Nat) :
    Capacity.activeAt owner (bookingsBy owner rows key spans) t =
      (rows.map key).eraseDups.filter fun k =>
        rows.any fun x => key x == k && (spans x).any (·.active t) := by
  simp only [bookingsBy,distinctFirst_eq,groupByKey_lookup]
  induction (rows.map key).eraseDups with
  | nil => simp [Capacity.activeAt]
  | cons k ks ih =>
    let ws := (rows.filter fun x => key x == k).flatMap spans
    have same : (runs ws).any (·.active t) =
        rows.any fun x => key x == k && (spans x).any (·.active t) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,(runs_spec ws).2,ws,List.mem_flatMap,List.mem_filter,
        Bool.and_eq_true]
      grind
    have one := activeKey owner k (runs ws) t (runs_spec ws).1
    rw [same] at one
    unfold Capacity.activeAt at ih one ⊢
    rw [List.flatMap_cons,List.filter_append,List.map_append,one,ih,List.filter_cons]
    split <;> simp

theorem mem_activeAt_bookingsBy (t : Nat) (k : K) :
    k ∈ Capacity.activeAt owner (bookingsBy owner rows key spans) t ↔
      ∃ x ∈ rows, key x = k ∧ ∃ w ∈ spans x, w.active t := by
  rw [activeAt_bookingsBy]
  simp only [List.mem_filter,List.mem_eraseDups,List.mem_map,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq]
  exact ⟨And.right,fun h => ⟨by obtain ⟨x,m,e,_⟩ := h; exact ⟨x,m,e⟩,h⟩⟩

theorem activeAt_bookingsBy_nodup (t : Nat) :
    (Capacity.activeAt owner (bookingsBy owner rows key spans) t).Nodup := by
  rw [activeAt_bookingsBy]
  exact (eraseDups_nodup_of_lawful (rows.map key)).filter _

end

end Gamelib.Window
