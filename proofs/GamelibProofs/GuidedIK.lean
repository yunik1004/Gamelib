import GamelibProofs.BendBounds
import Gamelib.Presentation.GuidedIK

/-! Real interpretation of all joints in a pinned chain. -/

namespace Gamelib.Animation.GuidedIK
open Gamelib.RealGeometry TwoBone

/-- Each span starts at the previous pin. Both link lengths match the
reference pose, and every exact free joint lies in its reported box. -/
def Fits (root : Vector3) : List Span → List (Option Joint) → Prop
  | [], [] => True
  | .single pin sq :: rest, none :: tail =>
    lengthSq (point pin - point root) = (sq : ℝ) ∧ Fits pin rest tail
  | .pair pin ref _ :: rest, some j :: tail =>
    lengthSq (j.bend.jointReal - point root) = ((ref.joint-ref.root).normSq : ℝ) ∧
    lengthSq (j.bend.jointReal - point pin) = ((ref.tip-ref.joint).normSq : ℝ) ∧
    j.box.containsReal j.bend.jointReal ∧ Fits pin rest tail
  | _, _ => False

theorem solve?_real {precision : ℕ} {root : Vector3} {spans : List Span}
    {out : List (Option Joint)} (hit : solve? precision root spans = some out) :
    Fits root spans out := by
  induction spans generalizing root out with
  | nil => simp [solve?] at hit; subst out; exact True.intro
  | cons s rest ih =>
    cases s with
    | single pin sq =>
      simp [solve?,guard,Option.bind_eq_some_iff] at hit
      obtain ⟨distance,tail,ok,rfl⟩ := hit
      refine ⟨?_,ih ok⟩
      simp [← distance,lengthSq,dotReal,point,Vector3.normSq,Vector3.sub_eq]
    | pair pin ref pole =>
      simp [solve?,Option.bind_eq_some_iff] at hit
      obtain ⟨b,bend,box,bound,tail,ok,rfl⟩ := hit
      obtain ⟨a,c⟩ := solveRadical?_real bend
      have x : (anchored root ref).joint - (anchored root ref).root = ref.joint-ref.root := by
        simp [anchored,Vector3.sub_eq,Vector3.add_eq]
      have y : (anchored root ref).tip - (anchored root ref).joint = ref.tip-ref.joint := by
        simp [anchored,Vector3.sub_eq,Vector3.add_eq]
      rw [x] at a
      rw [y] at c
      exact ⟨a,c,Bend.bounds?_real bound,ih ok⟩

end Gamelib.Animation.GuidedIK
