import Gamelib.Presentation.Feedback.Alignment
import Gamelib.Presentation.Attribution.Offsets
import Gamelib.Core.Threshold.Basic

/-! Find the least uniform relaxation of the lag bounds for a shared recording. -/

namespace Gamelib.CuePlan

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I) (through : Nat) (trace : Timeline Nat (Cue E C I)) (offsets : List Offset)

private def distanceToZero (o : Offset) :=
  max o.lag.first.toNat (-o.lag.last).toNat

private def slackCap := through + (offsets.map distanceToZero).max?.getD 0

private theorem atCap (base : plan.accepts through trace)
    (valid : ∀ o ∈ offsets, o.valid plan.rules.length) :
    plan.acceptsWithOffsets through trace (offsets.map (Offset.widen (slackCap through offsets))) := by
  refine (plan.acceptsWithOffsets_iff ..).mpr ⟨base,?_⟩
  intro _ h
  obtain ⟨o,mem,rfl⟩ := List.mem_map.mp h
  refine ⟨valid o mem,?_⟩
  intro _ _ _ _ a ha _ b hb _
  have times := ((plan.accepts_iff ..).mp base).2
  have ta := (times a ha).1
  have tb := (times b hb).1
  have dist := List.mem_map_of_mem (f := distanceToZero) mem
  simp only [Offset.widen,Offset.extend,Interval.contains,slackCap]
  cases eq : (offsets.map distanceToZero).max? with
  | none => rw [List.max?_eq_none_iff.mp eq] at dist; contradiction
  | some m =>
    have := (List.max?_eq_some_iff.mp eq).2 _ dist
    unfold distanceToZero at this
    simp only [Option.getD_some]
    omega

theorem acceptsWithOffsets_widen {n k : Nat}
    (ok : plan.acceptsWithOffsets through trace (offsets.map (Offset.widen n))) (le : n ≤ k) :
    plan.acceptsWithOffsets through trace (offsets.map (Offset.widen k)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  have h := plan.acceptsWithOffsets_extend ok d d
  have eq : (offsets.map (Offset.widen n)).map (Offset.extend d d) =
      offsets.map (Offset.widen (n+d)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro o _
    simp [Offset.widen,Offset.extend,Int.sub_sub,Int.add_assoc]
  exact eq ▸ h

/-- Find the fewest ticks to subtract from every lower limit and add to every
upper limit. Return none for an invalid rule pair or a failed recording check.
A cue can satisfy several rules. The search leaves the recording unchanged. -/
def minimumOffsetSlack? : Option Nat :=
  Threshold.findGrowing?
    (fun n => plan.acceptsWithOffsets through trace (offsets.map (Offset.widen n)))
    (slackCap through offsets)

theorem minimumOffsetSlack?_spec :
    match plan.minimumOffsetSlack? through trace offsets with
    | none => ∀ k, ¬plan.acceptsWithOffsets through trace (offsets.map (Offset.widen k))
    | some n => ∀ k, plan.acceptsWithOffsets through trace (offsets.map (Offset.widen k)) ↔ n ≤ k := by
  let test := fun n => plan.acceptsWithOffsets through trace (offsets.map (Offset.widen n))
  have spec := Threshold.findGrowing_spec test (fun n => test n) (fun _ => Iff.rfl)
    (fun ok le => plan.acceptsWithOffsets_widen through trace offsets ok le) (slackCap through offsets)
  change (match plan.minimumOffsetSlack? through trace offsets with
    | none => ∀ n, n ≤ slackCap through offsets → ¬test n
    | some n => test n ∧ n ≤ slackCap through offsets ∧ ∀ k, test k → n ≤ k) at spec
  cases h : plan.minimumOffsetSlack? through trace offsets <;> rw [h] at spec
  · intro k ok
    obtain ⟨base,pairs⟩ := (plan.acceptsWithOffsets_iff ..).mp ok
    exact spec _ (Nat.le_refl _) (plan.atCap through trace offsets base
      (fun o mem => (pairs _ (List.mem_map_of_mem mem)).1))
  · exact fun k => ⟨spec.2.2 k,plan.acceptsWithOffsets_widen through trace offsets spec.1⟩

theorem minimumOffsetSlack?_eq_none_iff :
    plan.minimumOffsetSlack? through trace offsets = none ↔
      ¬(plan.accepts through trace ∧ ∀ o ∈ offsets, o.valid plan.rules.length) := by
  have spec := plan.minimumOffsetSlack?_spec through trace offsets
  constructor
  · rintro h ⟨base,valid⟩
    rw [h] at spec
    exact spec _ (plan.atCap through trace offsets base valid)
  · intro bad
    cases h : plan.minimumOffsetSlack? through trace offsets with
    | none => rfl
    | some n =>
      rw [h] at spec
      obtain ⟨base,pairs⟩ := (plan.acceptsWithOffsets_iff ..).mp ((spec n).mpr (Nat.le_refl n))
      exact False.elim (bad ⟨base,fun o mem => (pairs _ (List.mem_map_of_mem mem)).1⟩)

end Gamelib.CuePlan
