import Gamelib.Space.Clearance.Free

/-! Replay grid moves and check clearance for a rectangular footprint. -/

namespace Gamelib

/-- Axis-aligned travel in grid units. The y coordinate increases downward. -/
inductive GridMove where
  | east (n : Nat)
  | south (n : Nat)
  | west (n : Nat)
  | north (n : Nat)
  deriving DecidableEq, Repr

def GridMove.unitSteps : List GridMove := [.east 1,.south 1,.west 1,.north 1]

/-- Requested distance in grid units. -/
def GridMove.distance : GridMove → Nat
  | .east n | .south n | .west n | .north n => n

/-- Keep the direction and replace the distance, without clamping it. -/
def GridMove.withDistance : GridMove → Nat → GridMove
  | .east _ => .east
  | .south _ => .south
  | .west _ => .west
  | .north _ => .north

@[simp] theorem GridMove.withDistance_self (move : GridMove) :
    move.withDistance move.distance = move := by cases move <;> rfl

def GridMove.destination (p : Point2) : GridMove → Option Point2
  | .east n => some (p.1+n,p.2)
  | .south n => some (p.1,p.2+n)
  | .west n => if n ≤ p.1 then some (p.1-n,p.2) else none
  | .north n => if n ≤ p.2 then some (p.1,p.2-n) else none

structure FloorPlan where
  bounds : Rect
  walls : List Rect

namespace FloorPlan
variable (plan : FloorPlan)

/-- Bounding rectangle of the two footprints. For axis-aligned moves with positive
width and height this covers exactly the space swept by sliding from p to q. -/
def span (size p q : Point2) : Rect :=
  ⟨min p.1 q.1, min p.2 q.2, max p.1 q.1 - min p.1 q.1 + size.1,
    max p.2 q.2 - min p.2 q.2 + size.2⟩

def fits (size p : Point2) : Bool :=
  plan.bounds.clear plan.walls ⟨p.1,p.2,size.1,size.2⟩

def advance (size p : Point2) (move : GridMove) : Option Point2 := do
  let q ← move.destination p
  if size.1 > 0 && size.2 > 0 && plan.bounds.clear plan.walls (span size p q)
    then some q else none

/-- Test a proposed path, including a stationary placement. -/
def follow (size p : Point2) : List GridMove → Option Point2
  | [] => if plan.fits size p then some p else none
  | move :: rest => (plan.advance size p move).bind fun q => follow size q rest

theorem advance_iff {size p q : Point2} {move : GridMove} :
    plan.advance size p move = some q ↔ move.destination p = some q ∧
      0 < size.1 ∧ 0 < size.2 ∧ plan.bounds.clear plan.walls (span size p q) := by
  cases h : move.destination p <;> simp [advance,h] <;> grind

private theorem clear_subrect {outer inner : Rect} (h : plan.bounds.clear plan.walls outer)
    (fit : outer.fits inner) : plan.bounds.clear plan.walls inner := by
  simp only [Rect.clear,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at h ⊢
  obtain ⟨inside,free⟩ := h
  simp [Rect.fits] at inside fit
  constructor
  · simp [Rect.fits]; omega
  · intro wall mem
    have ok := free wall mem
    simp [Rect.overlaps] at ok ⊢
    omega

/-- Every shorter move along a clear straight path is legal. -/
theorem advance_prefix {size p q : Point2} {move : GridMove}
    (step : plan.advance size p move = some q) {n : Nat} (le : n ≤ move.distance) :
    (plan.advance size p (move.withDistance n)).isSome := by
  obtain ⟨dest,w,h,clear⟩ := plan.advance_iff.mp step
  have part : ∃ r, (move.withDistance n).destination p = some r ∧
      (span size p q).fits (span size p r) := by
    cases move <;> simp [GridMove.destination,GridMove.withDistance,GridMove.distance] at dest le ⊢
    all_goals
      first
      | obtain ⟨_,rfl⟩ := dest
        refine ⟨_,_,⟨by omega,rfl,rfl⟩,?_⟩
      | subst q
      simp [Rect.fits,span]
      omega
  obtain ⟨r,hit,inside⟩ := part
  exact Option.isSome_iff_exists.mpr
    ⟨r,plan.advance_iff.mpr ⟨hit,w,h,plan.clear_subrect clear inside⟩⟩

/-- Every intermediate anchor in the swept region admits the same footprint. -/
theorem fits_between {size p q r : Point2} {move : GridMove}
    (h : plan.advance size p move = some q)
    (x : min p.1 q.1 ≤ r.1 ∧ r.1 ≤ max p.1 q.1)
    (y : min p.2 q.2 ≤ r.2 ∧ r.2 ≤ max p.2 q.2) : plan.fits size r := by
  obtain ⟨_,w,t,ok⟩ := plan.advance_iff.mp h
  unfold fits
  apply plan.clear_subrect ok
  unfold span
  simp [Rect.fits]
  omega

/-- A path for a larger footprint works unchanged for a smaller one
when both use the same top-left anchor. -/
theorem follow_smaller {small big p q : Point2} {path : List GridMove}
    (w : 0 < small.1 ∧ small.1 ≤ big.1) (t : 0 < small.2 ∧ small.2 ≤ big.2)
    (h : plan.follow big p path = some q) : plan.follow small p path = some q := by
  induction path generalizing p with
  | nil =>
    simp [follow] at h
    have ok : plan.fits small p := plan.clear_subrect (outer := ⟨p.1,p.2,big.1,big.2⟩)
      h.1 (by simp [Rect.fits]; omega)
    simp [follow,ok,← h.2]
  | cons a rest ih =>
    cases step : plan.advance big p a with
    | none => simp [follow,step] at h
    | some r =>
      obtain ⟨dest,_,_,ok⟩ := plan.advance_iff.mp step
      have next : plan.advance small p a = some r :=
        plan.advance_iff.mpr ⟨dest,w.1,t.1,plan.clear_subrect ok (by simp [Rect.fits,span]; omega)⟩
      simp [follow,step] at h
      simp [follow,next,ih h]

theorem follow_endpoints {size p q : Point2} {path : List GridMove}
    (h : plan.follow size p path = some q) : plan.fits size p ∧ plan.fits size q := by
  induction path generalizing p with
  | nil =>
    simp [follow] at h
    exact ⟨h.1,h.2 ▸ h.1⟩
  | cons a rest ih =>
    cases step : plan.advance size p a with
    | none => simp [follow,step] at h
    | some r =>
      simp [follow,step] at h
      exact ⟨plan.fits_between step (by omega) (by omega),(ih h).2⟩

end FloorPlan
end Gamelib
