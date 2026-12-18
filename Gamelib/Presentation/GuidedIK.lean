import Gamelib.Presentation.BendBounds

/-! Solve successive pinned spans while retaining independent symbolic roots. -/

namespace Gamelib.Animation.GuidedIK
open TwoBone

/-- A pin fixes the end of a span in world space. A single link has a
prescribed squared length. A pair takes its lengths from a reference pose
and its bend direction from a world-space pole. -/
inductive Span where
  | single (pin : Vector3) (lengthSq : Rat)
  | pair (pin : Vector3) (reference : TwoBone) (pole : Vector3)
  deriving Repr, DecidableEq

def Span.pin : Span → Vector3
  | .single p _ | .pair p _ _ => p

/-- Translate the reference pose to the preceding pin. -/
def anchored (root : Vector3) (ref : TwoBone) : TwoBone :=
  ⟨root,root + (ref.joint - ref.root),root + (ref.tip - ref.root)⟩

structure Joint where
  bend : Bend
  box : Bend.Bounds

/-- Return one row per pin. A single link has no free joint. Each pair
gets an exact bend and its closed coordinate box. The whole solve fails
on an inconsistent span, degenerate pole required for a bend, or zero
root precision for a pair. No rounded coordinate feeds the next span. -/
def solve? (precision : Nat) (root : Vector3) : List Span → Option (List (Option Joint))
  | [] => some []
  | .single pin sq :: rest => do
    guard ((pin - root).normSq = sq)
    return none :: (← solve? precision pin rest)
  | .pair pin ref pole :: rest => do
    let b ← (anchored root ref).solveRadical? pin pole
    let box ← b.bounds? precision
    return some ⟨b,box⟩ :: (← solve? precision pin rest)

theorem solve?_length {precision : Nat} {root : Vector3} {spans : List Span}
    {out : List (Option Joint)} (hit : solve? precision root spans = some out) :
    out.length = spans.length := by
  induction spans generalizing root out with
  | nil => simp [solve?] at hit; simp [← hit]
  | cons s rest ih =>
    cases s <;> simp [solve?,guard,Option.bind_eq_some_iff] at hit
    · obtain ⟨_,tail,ok,rfl⟩ := hit
      simp [ih ok]
    · obtain ⟨_,_,_,_,tail,ok,rfl⟩ := hit
      simp [ih ok]

end Gamelib.Animation.GuidedIK
