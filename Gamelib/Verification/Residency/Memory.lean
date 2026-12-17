import Gamelib.Time.Capacity.Integral
import Gamelib.Time.Capacity.Peak.Score
import Gamelib.Verification.Assignment.Optimization.Costs
import Gamelib.Verification.Assignment.Shared

/-! Minimize peak shared demand or cumulative resident cost for one resource pool. -/

namespace Gamelib.Assignment

variable {A I K : Type} [DecidableEq I] [DecidableEq K]
  (owner : I) (schedule : A → List (Booking I K)) (size : K → Nat)

private def lowerAt (rev : List A) (rows : List (List A)) (t : Nat) :=
  let uses := fun a => Capacity.activeAt owner (schedule a) t
  (Objective.shared uses size).bound rev rows

private theorem lowerAt_le_load (rev : List A) {rows : List (List A)} {xs : List A}
    (picks : Picks rows xs) (t : Nat) :
    lowerAt owner schedule size rev rows t ≤
      Capacity.sharedLoad ⟨0,size⟩ (Capacity.activeAt owner ((rev.reverse ++ xs).flatMap schedule) t) := by
  simp only [Capacity.activeAt,List.filter_flatMap,List.map_flatMap]
  exact (Objective.shared (fun a => Capacity.activeAt owner (schedule a) t) size).lower rev picks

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
      exact Nat.le_trans (lowerAt_le_load owner schedule size rev picks t)
        (Capacity.peakBy_spec owner _ _ t).1

/-- An assignment meets the pool limit at every tick exactly when its
peak score fits the limit. -/
theorem peakShared_le_iff (xs : List A) (limit : Nat) :
    (Objective.peakShared owner schedule size).score xs ≤ limit ↔
      ∀ t, (Capacity.mk limit size).sharedLoad
        (Capacity.activeAt owner (xs.flatMap schedule) t) ≤ limit :=
  Capacity.sharedPeak_le_iff ⟨limit,size⟩ owner (xs.flatMap schedule)

omit [DecidableEq K] in
private theorem covers_picks (rev : List A) {rows : List (List A)} {xs : List A}
    (picks : Picks rows xs) :
    Capacity.boundaries owner ((rev.reverse ++ xs).flatMap schedule) ⊆
      Capacity.boundaries owner ((rev ++ rows.flatten).flatMap schedule) := by
  intro n mem
  simp only [Capacity.boundaries,List.mem_eraseDups,List.mem_flatMap,List.mem_filter,
    List.mem_append,List.mem_reverse] at mem ⊢
  obtain ⟨b,⟨⟨a,ha,hb⟩,pool⟩,cut⟩ := mem
  exact ⟨b,⟨⟨a,ha.imp_right (fun h => picks.subset_flatten h),hb⟩,pool⟩,cut⟩

/-- Minimize size times resident ticks on [0,stop). Each resource counts once
per tick, even when several choices use it. -/
def Objective.totalShared (stop : Nat) : Objective A where
  score xs := Capacity.integralBy owner (xs.flatMap schedule) stop (Capacity.sharedLoad ⟨0,size⟩)
  bound rev rows :=
    let cuts := Capacity.boundaries owner ((rev ++ rows.flatten).flatMap schedule)
    Capacity.sumAtCuts cuts stop (lowerAt owner schedule size rev rows)
  lower := by
    intro rev rows xs picks
    dsimp only
    rw [Capacity.integralBy_eq,← Capacity.sumAtCuts_eq owner _ _ _ _
      (covers_picks owner schedule rev picks)]
    exact Capacity.sumAtCuts_mono _ _ (lowerAt_le_load owner schedule size rev picks)

theorem totalShared_eq (stop : Nat) (xs : List A) :
    (Objective.totalShared owner schedule size stop).score xs =
      ((List.range stop).map fun t => Capacity.sharedLoad ⟨0,size⟩
        (Capacity.activeAt owner (xs.flatMap schedule) t)).sum :=
  Capacity.integralBy_eq owner _ stop _

end Gamelib.Assignment
