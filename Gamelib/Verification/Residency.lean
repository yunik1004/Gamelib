import Gamelib.Time.Capacity
import Gamelib.Verification.Assignment

namespace Gamelib.Assignment

variable {A I K : Type} [DecidableEq I] [DecidableEq K]
  (owner : I) (schedule : A → List (Booking I K)) (size : K → Nat)

private def lowerAt (rev : List A) (rows : List (List A)) (t : Nat) :=
  let uses := fun a => Capacity.activeAt owner (schedule a) t
  (Objective.shared uses size).bound rev rows

private theorem lowerAt_le (rev : List A) {rows : List (List A)} {xs : List A}
    (picks : Picks rows xs) (t : Nat) :
    lowerAt owner schedule size rev rows t ≤
      Capacity.peakBy owner ((rev.reverse ++ xs).flatMap schedule)
        (Capacity.sharedLoad ⟨0,size⟩) := by
  let uses := fun a => Capacity.activeAt owner (schedule a) t
  apply Nat.le_trans ((Objective.shared uses size).lower rev picks)
  have peak := (Capacity.peakBy_spec owner ((rev.reverse ++ xs).flatMap schedule)
    (Capacity.sharedLoad ⟨0,size⟩) t).1
  simp only [Capacity.activeAt,List.filter_flatMap,List.map_flatMap] at peak
  exact peak

/-- Minimize peak shared demand for one pool. Each choice can book several
resources for different windows. Count a resource once per tick. -/
def Objective.peakShared : Objective A where
  score xs := Capacity.peakBy owner (xs.flatMap schedule) (Capacity.sharedLoad ⟨0,size⟩)
  bound rev rows :=
    let cuts := Capacity.boundaries owner ((rev ++ rows.flatten).flatMap schedule)
    (cuts.map (lowerAt owner schedule size rev rows)).max?.getD 0
  lower := by
    intro rev rows xs picks
    dsimp only
    let cuts := Capacity.boundaries owner ((rev ++ rows.flatten).flatMap schedule)
    cases h : (cuts.map (lowerAt owner schedule size rev rows)).max? with
    | none => exact Nat.zero_le _
    | some n =>
      obtain ⟨t,_,eq⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp h).1
      subst n
      exact lowerAt_le owner schedule size rev picks t

/-- An assignment meets the pool limit at every tick exactly when its
peak score fits the limit. -/
theorem peakShared_le_iff (xs : List A) (limit : Nat) :
    (Objective.peakShared owner schedule size).score xs ≤ limit ↔
      ∀ t, (Capacity.mk limit size).sharedLoad
        (Capacity.activeAt owner (xs.flatMap schedule) t) ≤ limit :=
  Capacity.sharedPeak_le_iff ⟨limit,size⟩ owner (xs.flatMap schedule)

end Gamelib.Assignment
