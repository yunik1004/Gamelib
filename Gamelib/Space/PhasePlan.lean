import Gamelib.Space.Passage

namespace Gamelib

/-- Waiting takes one turn and leaves the anchor unchanged. -/
def GridMove.wait : GridMove := .east 0

/-- The update receives the current phase, departure, move and arrival.
Walls change after the move and before the next turn. -/
structure PhasePlan (Phase : Type) where
  layout : Phase → FloorPlan
  update : Phase → Point2 → GridMove → Point2 → Phase

namespace PhasePlan

/-- Use the phase modulo the period so repeated positions can close a search. -/
def periodic {n : Nat} [NeZero n] (layout : Fin n → FloorPlan) : PhasePlan (Fin n) :=
  ⟨layout,fun phase _ _ _ => phase + 1⟩

variable {P : Type} (plan : PhasePlan P)

/-- The departure layout must clear the entire move. The new layout must
also have room for the footprint at the destination. -/
def advance (size : Point2) (s : P × Point2) (a : GridMove) : Option (P × Point2) := do
  let q ← (plan.layout s.1).advance size s.2 a
  let phase := plan.update s.1 s.2 a q
  if (plan.layout phase).fits size q then some (phase,q) else none

theorem advance_iff {size : Point2} {s t : P × Point2} {a : GridMove} :
    plan.advance size s a = some t ↔
      (plan.layout s.1).advance size s.2 a = some t.2 ∧
      plan.update s.1 s.2 a t.2 = t.1 ∧ (plan.layout t.1).fits size t.2 := by
  cases t with
  | mk phase q =>
    cases h : (plan.layout s.1).advance size s.2 a <;> simp [advance,h] <;> grind

def follow (size : Point2) (s : P × Point2) : List GridMove → Option (P × Point2)
  | [] => if (plan.layout s.1).fits size s.2 then some s else none
  | a :: rest => (plan.advance size s a).bind fun t => follow size t rest

theorem follow_endpoints {size : Point2} {s t : P × Point2} {path : List GridMove}
    (h : plan.follow size s path = some t) :
    (plan.layout s.1).fits size s.2 ∧ (plan.layout t.1).fits size t.2 := by
  induction path generalizing s with
  | nil => simp [follow] at h; exact ⟨h.1,h.2 ▸ h.1⟩
  | cons a rest ih =>
    cases step : plan.advance size s a with
    | none => simp [follow,step] at h
    | some r =>
      simp [follow,step] at h
      exact ⟨(plan.layout s.1).fits_between (plan.advance_iff.mp step).1
        (by omega) (by omega),(ih h).2⟩

theorem follow_append (size : Point2) (s : P × Point2) (xs ys : List GridMove) :
    plan.follow size s (xs ++ ys) =
      (plan.follow size s xs).bind (fun t => plan.follow size t ys) := by
  induction xs generalizing s with
  | nil =>
    cases run : plan.follow size s ys with
    | none => simp [follow]; split <;> simp [run]
    | some t => simp [follow,(plan.follow_endpoints run).1]
  | cons a rest ih =>
    cases step : plan.advance size s a <;> simp [follow,step,ih]

/-- Recover both layouts and the collision checks at any turn in a valid path. -/
theorem turn_on_path {size : Point2} {s t : P × Point2} {xs ys : List GridMove}
    {a : GridMove} (h : plan.follow size s (xs ++ a :: ys) = some t) :
    ∃ before after, plan.follow size s xs = some before ∧
      (plan.layout before.1).advance size before.2 a = some after.2 ∧
      plan.update before.1 before.2 a after.2 = after.1 ∧
      (plan.layout after.1).fits size after.2 ∧ plan.follow size after ys = some t := by
  rw [follow_append] at h
  cases pre : plan.follow size s xs with
  | none => simp [pre] at h
  | some before =>
    cases step : plan.advance size before a with
    | none => simp [pre,follow,step] at h
    | some after =>
      obtain ⟨travel,update,fit⟩ := plan.advance_iff.mp step
      exact ⟨before,after,rfl,travel,update,fit,by simpa [pre,follow,step] using h⟩

theorem periodic_arrival {n : Nat} [NeZero n] {layout : Fin n → FloorPlan}
    {size : Point2} {s t : Fin n × Point2} {path : List GridMove}
    (h : (periodic layout).follow size s path = some t) :
    t.1.val = (s.1.val + path.length) % n := by
  induction path generalizing s with
  | nil =>
    simp [follow] at h
    simp [h.2,Nat.mod_eq_of_lt t.1.isLt]
  | cons a rest ih =>
    cases step : (periodic layout).advance size s a with
    | none => simp [follow,step] at h
    | some r =>
      simp [follow,step] at h
      have eq : s.1 + 1 = r.1 := ((periodic layout).advance_iff.mp step).2.1
      have one : (1 : Fin n).val = 1 % n := rfl
      rw [ih h,← eq,Fin.val_add,one,Nat.add_mod_mod,Nat.mod_add_mod,List.length_cons,
        Nat.add_assoc,Nat.add_comm 1]

def system (size : Point2) (start : P × Point2) : System (P × Point2) GridMove Empty where
  initial := start
  step s a := (plan.advance size s a).map fun t => ⟨t,[]⟩

private def goal (size target : Point2) (s : P × Point2) :=
  s.2 == target && (plan.layout s.1).fits size s.2

def Traverses (size : Point2) (start : P × Point2) (target : Point2)
    (moves path : List GridMove) : Prop :=
  (∀ a ∈ path, a ∈ moves) ∧ ∃ phase, plan.follow size start path = some (phase,target)

private theorem reaches_iff (size : Point2) (start : P × Point2) (target : Point2)
    (moves path : List GridMove) :
    (plan.system size start).Reaches moves (plan.goal size target) path ↔
      plan.Traverses size start target moves path := by
  apply and_congr_right
  intro allowed
  clear allowed
  unfold System.replay
  suffices ∀ s, (∃ out, (plan.system size start).runFrom s path = some out ∧
      plan.goal size target out.state = true) ↔
      ∃ phase, plan.follow size s path = some (phase,target) from this start
  induction path with
  | nil =>
    rintro ⟨phase,p⟩
    simp [System.runFrom,goal,follow,and_comm]
  | cons a rest ih =>
    intro s
    cases step : plan.advance size s a with
    | none => simp [System.runFrom,system,step,follow]
    | some t =>
      have eq : (plan.system size start).step s a = some ⟨t,[]⟩ := by simp [system,step]
      simp only [follow,step,Option.bind_some,← ih t]
      cases run : (plan.system size start).runFrom t rest <;> simp [System.runFrom,eq,run]

variable [BEq P] [Hashable P]

/-- Accept any arrival phase. Include GridMove.wait in moves to allow waiting. -/
def route (size : Point2) (start : P × Point2) (target : Point2)
    (moves : List GridMove) (limit : Nat) :=
  (plan.system size start).findRoute moves limit (plan.goal size target)

theorem route_sound [LawfulBEq P] {size target : Point2} {start : P × Point2}
    {moves : List GridMove} {limit : Nat} {result : RouteResult GridMove}
    (h : plan.route size start target moves limit = result) :
    RouteResult.Spec (plan.Traverses size start target moves) limit result := by
  have ok := (plan.system size start).findRoute_sound (actions := moves)
    (goal := plan.goal size target) (limit := limit) h
  exact RouteResult.Spec.transfer ok (plan.reaches_iff size start target moves)

end PhasePlan
end Gamelib
