import Gamelib.Core.Threshold.Witness
import Gamelib.Space.Passage.Basic

/-! Stop an axis-aligned dash at the last legal anchor before a wall or map edge. -/

namespace Gamelib.FloorPlan

variable (plan : FloorPlan) (size start : Point2) (move : GridMove)

/-- Return the final anchor and distance traveled, up to the requested
distance. An immediate obstruction gives `some (start,0)`. Only an invalid
starting placement gives `none`. Each search probe checks the entire sweep. -/
def dash : Option (Point2 × Nat) :=
  (Threshold.greatestWith? (fun n => plan.advance size start (move.withDistance n))
    move.distance).map Prod.swap

private theorem shorter {a b : Nat}
    (ok : (plan.advance size start (move.withDistance b)).isSome) (le : a ≤ b) :
    (plan.advance size start (move.withDistance a)).isSome := by
  obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp ok
  have step := plan.advance_prefix hit (n := a) (by cases move <;> exact le)
  cases move <;> exact step

private theorem stationary :
    (plan.advance size start (move.withDistance 0)).isSome ↔ plan.fits size start := by
  cases move <;>
    simp [advance,GridMove.withDistance,GridMove.destination,span,fits,Rect.clear,Rect.fits] <;>
    grind

/-- For every distance up to the request, a straight move succeeds exactly
when its length is at most the reported distance. -/
theorem dash_spec :
    match plan.dash size start move with
    | none => plan.fits size start = false
    | some (q,n) => n ≤ move.distance ∧ plan.advance size start (move.withDistance n) = some q ∧
        ∀ m ≤ move.distance, (plan.advance size start (move.withDistance m)).isSome ↔ m ≤ n := by
  let run := fun n => plan.advance size start (move.withDistance n)
  have spec := Threshold.greatestWith_spec (fun n => (run n).isSome) run
    (fun _ => Iff.rfl) (plan.shorter size start move) move.distance
  unfold dash
  dsimp only [run] at spec
  cases h : Threshold.greatestWith? (fun n => plan.advance size start (move.withDistance n)) move.distance with
  | none =>
    rw [h] at spec
    exact Bool.eq_false_iff.mpr fun ok =>
      spec 0 (Nat.zero_le _) ((plan.stationary size start move).mpr ok)
  | some hit =>
    obtain ⟨n,q⟩ := hit
    rw [h] at spec
    obtain ⟨dest,ok,bound,last⟩ := spec
    exact ⟨bound,dest,fun m le => ⟨last m le,plan.shorter size start move ok⟩⟩

theorem dash_none_iff :
    plan.dash size start move = none ↔ plan.fits size start = false := by
  have spec := plan.dash_spec size start move
  cases h : plan.dash size start move with
  | none => rw [h] at spec; exact iff_of_true rfl spec
  | some hit =>
    obtain ⟨q,n⟩ := hit
    rw [h] at spec
    obtain ⟨_,_,prefixes⟩ := spec
    have ok := (plan.stationary size start move).mp
      ((prefixes 0 (Nat.zero_le _)).mpr (Nat.zero_le _))
    simp [ok]

/-- A full dash agrees with the original all-or-nothing move. -/
theorem dash_full_iff (q : Point2) :
    plan.dash size start move = some (q,move.distance) ↔
      plan.advance size start move = some q := by
  have spec := plan.dash_spec size start move
  constructor
  · intro h
    rw [h] at spec
    simpa using spec.2.1
  · intro h
    cases result : plan.dash size start move with
    | none =>
      have ok := plan.fits_between (r := start) h (by omega) (by omega)
      rw [(plan.dash_none_iff size start move).mp result] at ok
      contradiction
    | some hit =>
      obtain ⟨p,n⟩ := hit
      rw [result] at spec
      obtain ⟨le,dest,prefixes⟩ := spec
      have eq := Nat.le_antisymm le ((prefixes _ (Nat.le_refl _)).mp (by simp [h]))
      subst n
      rw [GridMove.withDistance_self,h] at dest
      cases dest
      rfl

end Gamelib.FloorPlan
