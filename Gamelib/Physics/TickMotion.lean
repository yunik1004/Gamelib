import Gamelib.Physics.Friction

namespace Gamelib.Motion.TickMotion

inductive Status where
  | complete
  | penetrating
  | conflict
  | limit (nextTime : Rat)
  deriving Repr, DecidableEq

structure Result where
  status : Status
  motion : TickMotion
  private reversed : List (Rat × (Rat × Rat))
  deriving Repr

/-- Resolved impacts in time order, each with the outgoing world velocity. -/
def Result.impacts (r : Result) := r.reversed.reverse

def Result.center (r : Result) := r.motion.position r.motion.time

def Result.remaining (r : Result) := 1 - r.motion.time

variable (m : TickMotion) (scene : List (Body × Point)) (e : Restitution)

/-- Change velocity without changing the center at the moment of impact. -/
def redirect (t : Rat) (out : Rat × Rat) : TickMotion :=
  let p := m.position t
  ⟨m.box,(p.1-t*out.1,p.2-t*out.2),out,t⟩

theorem redirect_position (t : Rat) (out : Rat × Rat) :
    (m.redirect t out).position t = m.position t := by
  simp only [redirect,position,Prod.mk.injEq]
  grind

theorem respond_bounds :
    match m.respond scene e with
    | .clear => True
    | .penetrating t | .conflict t | .resolved t _ => m.time ≤ t ∧ t < 1 := by
  unfold respond
  dsimp only
  cases eq : (scene.filterMap fun s => (m.sweep s).map Prod.fst).min? with
  | none => trivial
  | some t =>
    obtain ⟨s,_,hit⟩ := List.mem_filterMap.mp (List.min?_eq_some_iff.mp eq).1
    obtain ⟨bounds,h,rfl⟩ := Option.map_eq_some_iff.mp hit
    have := Box.sweepRelative_bounds h
    split <;> try split
    all_goals grind

theorem respondWith_bounds (μ : Friction) :
    match m.respondWith scene e μ with
    | .clear => True
    | .penetrating t | .conflict t | .resolved t _ => m.time ≤ t ∧ t < 1 := by
  have h := m.respond_bounds scene e
  unfold respondWith
  cases eq : m.respond scene e <;> rw [eq] at h <;> simp only <;> try exact h
  by_cases zero : μ.coefficient = 0 <;> simp [zero] <;> exact h

private def go (m : TickMotion) (scene : List (Body × Point)) (e : Restitution) (μ : Friction)
    (acc : List (Rat × (Rat × Rat))) (budget : Nat) : Result :=
    match m.respondWith scene e μ with
    | .clear => ⟨.complete,{m with time := 1},acc⟩
    | .penetrating t => ⟨.penetrating,{m with time := t},acc⟩
    | .conflict t => ⟨.conflict,{m with time := t},acc⟩
    | .resolved t out =>
      match budget with
      | 0 => ⟨.limit t,m,acc⟩
      | k+1 => go (m.redirect t out) scene e μ ((t,out)::acc) k

/-- Advance to tick end or stop at an unresolved contact. A simultaneous group
uses one unit of budget. Free travel takes no budget. -/
def run (budget : Nat) (μ : Friction := .zero) := m.go scene e μ [] budget

/-- Continue from the last resolved contact with the same scene and material. -/
def Result.resume (r : Result) (scene : List (Body × Point)) (e : Restitution)
    (extra : Nat) (μ : Friction := .zero) : Result :=
  match r.status with
  | .limit _ => r.motion.go scene e μ r.reversed extra
  | _ => r

private theorem go_add (μ : Friction) (acc : List (Rat × (Rat × Rat))) (budget extra : Nat) :
    (m.go scene e μ acc budget).resume scene e extra μ = m.go scene e μ acc (budget+extra) := by
  induction budget generalizing m acc with
  | zero =>
    rw [Nat.zero_add,go]
    cases h : m.respondWith scene e μ <;> simp only [Result.resume]
    all_goals try rfl
    all_goals rw [go,h]
  | succ k ih =>
    rw [Nat.succ_add,go,go.eq_def m scene e μ acc (k+extra+1)]
    cases h : m.respondWith scene e μ <;> simp only [Result.resume] <;> try rfl
    exact ih _ _

theorem resume_run (budget extra : Nat) (μ : Friction := .zero) :
    (m.run scene e budget μ).resume scene e extra μ = m.run scene e (budget+extra) μ :=
  m.go_add scene e μ [] budget extra

private theorem go_perm (μ : Friction) {a b : List (Body × Point)} (perm : a.Perm b)
    (acc : List (Rat × (Rat × Rat))) (budget : Nat) :
    m.go a e μ acc budget = m.go b e μ acc budget := by
  induction budget generalizing m acc with
  | zero =>
    rw [go,go.eq_def m b e μ acc 0,m.respondWith_perm e μ perm]
  | succ k ih =>
    rw [go,go.eq_def m b e μ acc (k+1),m.respondWith_perm e μ perm]
    cases m.respondWith b e μ <;> try rfl
    exact ih _ _

theorem run_perm {a b : List (Body × Point)} (perm : a.Perm b) (budget : Nat) (μ : Friction := .zero) :
    m.run a e budget μ = m.run b e budget μ :=
  m.go_perm e μ perm [] budget

private theorem go_spec (μ : Friction) (acc : List (Rat × (Rat × Rat))) (budget : Nat) (start : m.time ≤ 1) :
    let r := m.go scene e μ acc budget
    m.time ≤ r.motion.time ∧ r.motion.time ≤ 1 ∧
    r.impacts.length ≤ acc.length + budget ∧
    match r.status with
    | .complete => r.motion.time = 1
    | .limit t => r.motion.time ≤ t ∧ t < 1 ∧ r.impacts.length = acc.length + budget
    | _ => r.motion.time < 1 := by
  induction budget generalizing m acc with
  | zero =>
    have bounds := m.respondWith_bounds scene e μ
    rw [go]
    cases h : m.respondWith scene e μ <;> rw [h] at bounds <;>
      simp [Result.impacts] <;> grind
  | succ k ih =>
    have bounds := m.respondWith_bounds scene e μ
    rw [go]
    cases h : m.respondWith scene e μ <;> rw [h] at bounds
    case resolved t out =>
      have next := ih (m.redirect t out) ((t,out)::acc) (by simp [redirect]; grind)
      simp only [redirect,List.length_cons] at next ⊢
      rw [show acc.length + 1 + k = acc.length + (k+1) by omega] at next
      exact ⟨by grind,next.2⟩
    all_goals simp [Result.impacts] <;> grind

theorem run_spec (budget : Nat) (start : m.time ≤ 1) (μ : Friction := .zero) :
    let r := m.run scene e budget μ
    m.time ≤ r.motion.time ∧ r.motion.time ≤ 1 ∧
    r.impacts.length ≤ budget ∧
    match r.status with
    | .complete => r.motion.time = 1
    | .limit t => r.motion.time ≤ t ∧ t < 1 ∧ r.impacts.length = budget
    | _ => r.motion.time < 1 := by
  simpa only [run,List.length_nil,Nat.zero_add] using m.go_spec scene e μ [] budget start

private theorem go_order (μ : Friction) (acc : List (Rat × (Rat × Rat))) (budget : Nat)
    (past : ∀ h ∈ acc, h.1 ≤ m.time)
    (ordered : acc.Pairwise (fun a b => b.1 ≤ a.1)) :
    (m.go scene e μ acc budget).reversed.Pairwise (fun a b => b.1 ≤ a.1) := by
  induction budget generalizing m acc with
  | zero =>
    rw [go]
    cases m.respondWith scene e μ <;> exact ordered
  | succ k ih =>
    rw [go]
    cases h : m.respondWith scene e μ <;> try exact ordered
    rename_i t out
    have bounds := m.respondWith_bounds scene e μ
    rw [h] at bounds
    have earlier (a) (ha : a ∈ acc) : a.1 ≤ t := by
      have := past a ha
      grind
    apply ih (m.redirect t out) ((t,out)::acc)
    · rw [List.forall_mem_cons]
      exact ⟨Rat.le_refl,earlier⟩
    · exact List.pairwise_cons.mpr ⟨earlier,ordered⟩

theorem impacts_ordered (budget : Nat) (μ : Friction := .zero) :
    (m.run scene e budget μ).impacts.Pairwise (fun a b => a.1 ≤ b.1) := by
  rw [Result.impacts,List.pairwise_reverse]
  exact m.go_order scene e μ [] budget (by simp) (by simp)

end Gamelib.Motion.TickMotion
