import Gamelib.Physics.Sweep.Basic
import Gamelib.Space.PhasePlan

namespace Gamelib

/-- Each listed obstacle translates linearly between its anchors in successive
phases. Its width and height stay fixed. -/
structure Traffic (P I : Type) where
  plan : PhasePlan P
  obstacles : List I
  extent : I → Point2
  anchor : P → I → Point2

namespace Traffic
variable {P I : Type} (scene : Traffic P I)

/-- Double all coordinates to represent half-cell centers without rounding. -/
def body (size p : Point2) : Motion.Body :=
  ⟨⟨size.1,size.2⟩,⟨2*(p.1 : Int)+size.1,2*(p.2 : Int)+size.2⟩⟩

def delta (p q : Point2) : Motion.Point :=
  (2*((q.1 : Int)-p.1),2*((q.2 : Int)-p.2))

def contact (size : Point2) (s t : P × Point2) (i : I) : Option (Rat × Rat) :=
  (body size s.2).sweep (delta s.2 t.2) (body (scene.extent i) (scene.anchor s.1 i))
    (delta (scene.anchor s.1 i) (scene.anchor t.1 i))

/-- All collisions in obstacle order, with entry and exit fractions of the turn. -/
def conflicts (size : Point2) (s t : P × Point2) : List (I × Rat × Rat) :=
  scene.obstacles.filterMap fun i => (scene.contact size s t i).map (i,·)

theorem mem_conflicts {size : Point2} {s t : P × Point2} {i : I} {times : Rat × Rat} :
    (i,times) ∈ scene.conflicts size s t ↔
      i ∈ scene.obstacles ∧ scene.contact size s t i = some times := by
  simp [conflicts,List.mem_filterMap]

def Clear (size : Point2) (s t : P × Point2) : Prop :=
  ∀ i ∈ scene.obstacles, ∀ u : Rat, 0 < u → u < 1 →
    ¬ (body size s.2).overlapAt (delta s.2 t.2) (body (scene.extent i) (scene.anchor s.1 i))
      (delta (scene.anchor s.1 i) (scene.anchor t.1 i)) u

/-- Short-circuit at the first collision during search. -/
def clear (size : Point2) (s t : P × Point2) : Bool :=
  scene.obstacles.all fun i => (scene.contact size s t i).isNone

theorem clear_iff (size : Point2) (s t : P × Point2) :
    scene.clear size s t ↔ scene.Clear size s t := by
  simp only [clear,List.all_eq_true,Clear]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  have test (v : Option (Rat × Rat)) : v.isNone = true ↔ ¬ v.isSome = true := by
    cases v <;> simp
  simp [test,contact,Motion.Body.sweep_iff]

def advance (size : Point2) (s : P × Point2) (a : GridMove) : Option (P × Point2) := do
  let t ← scene.plan.advance size s a
  if scene.clear size s t then some t else none

theorem advance_iff {size : Point2} {s t : P × Point2} {a : GridMove} :
    scene.advance size s a = some t ↔
      scene.plan.advance size s a = some t ∧ scene.Clear size s t := by
  cases step : scene.plan.advance size s a <;> simp [advance,step,← clear_iff] <;> grind

def system (size : Point2) (start : P × Point2) : System (P × Point2) GridMove Empty where
  initial := start
  step s a := (scene.advance size s a).map fun t => ⟨t,[]⟩

/-- Check stationary placement too, including when the path is empty. -/
def atTarget (size target : Point2) (s : P × Point2) :=
  s.2 == target && (scene.plan.layout s.1).fits size s.2 && scene.clear size s s

theorem turn_on_path {size : Point2} {start : P × Point2} {xs ys : List GridMove}
    {a : GridMove} {out : Change (P × Point2) Empty}
    (h : (scene.system size start).replay (xs ++ a :: ys) = some out) :
    ∃ before after, (scene.system size start).replay xs = some before ∧
      scene.plan.advance size before.state a = some after ∧ scene.Clear size before.state after ∧
      ∃ last, (scene.system size start).runFrom after ys = some last ∧ last.state = out.state := by
  unfold System.replay at h ⊢
  rw [System.run_append] at h
  generalize model : scene.system size start = m at h ⊢
  cases pre : m.runFrom m.initial xs with
  | none => simp [pre] at h
  | some before =>
    cases step : scene.advance size before.state a with
    | none =>
      have eq : m.step before.state a = none := by simp [← model,system,step]
      simp [pre,System.runFrom,eq] at h
    | some after =>
      have eq : m.step before.state a = some ⟨after,[]⟩ := by simp [← model,system,step]
      obtain ⟨move,free⟩ := scene.advance_iff.mp step
      cases tail : m.runFrom after ys <;>
        simp [pre,System.runFrom,eq,tail] at h
      subst out
      exact ⟨before,after,rfl,move,free,_,tail,rfl⟩

variable [BEq P] [Hashable P]

def route (size : Point2) (start : P × Point2) (target : Point2)
    (moves : List GridMove) (limit : Nat) :=
  (scene.system size start).findRoute moves limit (scene.atTarget size target)

theorem route_sound [LawfulBEq P] {size target : Point2} {start : P × Point2}
    {moves : List GridMove} {limit : Nat} {result : RouteResult GridMove}
    (h : scene.route size start target moves limit = result) :
    (scene.system size start).RouteSpec moves limit (scene.atTarget size target) result :=
  (scene.system size start).findRoute_sound h

end Traffic
end Gamelib
