import Gamelib.Space.Clearance
import Gamelib.Verification.Reachability

namespace Gamelib

/-- Axis-aligned travel in grid units. The y coordinate increases downward. -/
inductive GridMove where
  | east (n : Nat)
  | south (n : Nat)
  | west (n : Nat)
  | north (n : Nat)
  deriving DecidableEq, Repr

def GridMove.unitSteps : List GridMove := [.east 1,.south 1,.west 1,.north 1]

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

/-- Bounding rectangle of the two footprints. For axis-aligned moves this
covers exactly the space swept by sliding from p to q. -/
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

def system (size start : Point2) : System Point2 GridMove Empty where
  initial := start
  step p a := (plan.advance size p a).map fun q => ⟨q,[]⟩

private def goal (size target p : Point2) := p == target && plan.fits size p

/-- Minimize the number of moves. Invalid endpoints rule out a route at any depth. -/
def route (size start target : Point2) (moves : List GridMove) (limit : Nat) :=
  if plan.fits size start && plan.fits size target then
    (plan.system size start).findRoute moves limit (plan.goal size target)
  else .unreachable

def Traverses (size start target : Point2) (moves path : List GridMove) : Prop :=
  (∀ a ∈ path, a ∈ moves) ∧ plan.follow size start path = some target

private theorem reaches_iff (size start target : Point2) (moves path : List GridMove) :
    (plan.system size start).Reaches moves (plan.goal size target) path ↔
      plan.Traverses size start target moves path := by
  apply and_congr_right
  intro allowed
  clear allowed
  unfold System.replay
  suffices ∀ p, (∃ out, (plan.system size start).runFrom p path = some out ∧
      plan.goal size target out.state = true) ↔ plan.follow size p path = some target from
    this start
  induction path with
  | nil => intro p; simp [System.runFrom,follow,goal,and_comm]
  | cons a rest ih =>
    intro p
    cases step : plan.advance size p a with
    | none => simp [System.runFrom,system,step,follow]
    | some r =>
      have eq : (plan.system size start).step p a = some ⟨r,[]⟩ := by simp [system,step]
      simp only [follow,step,Option.bind_some,← ih r]
      cases run : (plan.system size start).runFrom r rest <;> simp [System.runFrom,eq,run]

def RouteSpec (size start target : Point2) (moves : List GridMove) (limit : Nat) :
    RouteResult GridMove → Prop :=
  RouteResult.Spec (plan.Traverses size start target moves) limit

theorem route_sound {size start target : Point2} {moves : List GridMove} {limit : Nat}
    {result : RouteResult GridMove} (h : plan.route size start target moves limit = result) :
    plan.RouteSpec size start target moves limit result := by
  unfold route at h
  split at h
  · have ok := (plan.system size start).findRoute_sound (actions := moves)
      (goal := plan.goal size target) (limit := limit) h
    exact RouteResult.Spec.transfer ok (plan.reaches_iff size start target moves)
  · rename_i invalid
    subst result
    intro path hit
    apply invalid
    simpa only [Bool.and_eq_true] using plan.follow_endpoints hit.2

theorem unreachable_larger {small big start target : Point2} {moves : List GridMove}
    {limit : Nat} (h : plan.route small start target moves limit = .unreachable)
    (w : 0 < small.1 ∧ small.1 ≤ big.1) (t : 0 < small.2 ∧ small.2 ≤ big.2) :
    ∀ path, ¬ plan.Traverses big start target moves path :=
  fun path hit => plan.route_sound h path ⟨hit.1,plan.follow_smaller w t hit.2⟩

end FloorPlan
end Gamelib
