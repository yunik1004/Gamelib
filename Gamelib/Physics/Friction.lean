import Gamelib.Physics.JointImpact

namespace Gamelib.Motion

/-- Nonnegative coefficient for the tangential impulse at impact. -/
structure Friction where
  coefficient : Rat
  nonneg : 0 ≤ coefficient

namespace Friction

def zero : Friction := ⟨0,by grind⟩

def of? (value : Rat) : Option Friction :=
  if h : 0 ≤ value then some ⟨value,h⟩ else none

variable (μ : Friction)

/-- Move toward the surface speed by at most μ times the normal speed change. -/
def tangent (speed surface change : Rat) : Rat :=
  let cap := μ.coefficient * max change (-change)
  max (speed-cap) (min (speed+cap) surface)

theorem tangent_spec (speed surface change : Rat) :
    let cap := μ.coefficient * max change (-change)
    let out := μ.tangent speed surface change
    Impact.Limit.between speed out surface ∧ speed-cap ≤ out ∧ out ≤ speed+cap ∧
      (out = surface ↔ speed-cap ≤ surface ∧ surface ≤ speed+cap) := by
  have h := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ max change (-change) by grind) μ.nonneg
  simp only [tangent,Impact.Limit.between]
  grind

private def common (values : List Rat) : Option Rat :=
  match values with
  | [] => none
  | v::vs => if vs.all (· == v) then some v else none

private theorem common_iff (values : List Rat) (v : Rat) :
    common values = some v ↔ v ∈ values ∧ ∀ w ∈ values, w = v := by
  cases values <;> simp [common] <;> grind

private theorem common_perm {xs ys : List Rat} (h : xs.Perm ys) : common xs = common ys := by
  apply Option.ext
  intro v
  simp only [common_iff,h.mem_iff]

private theorem closest_perm {xs ys : List Impact.Limit} (h : xs.Perm ys) (v : Rat) :
    Impact.Limit.closest? xs v = Impact.Limit.closest? ys v := by
  apply Option.ext
  intro w
  simp only [Impact.Limit.closest_iff,h.mem_iff]

/-- A face contributes friction only when it supplies the binding normal limit. -/
private def binding (before after : Rat) (limit : Impact.Limit) : Bool :=
  match limit with
  | .free => false
  | .lower s => before < after && s == after
  | .upper s => after < before && s == after

private def adjust (speed before after : Rat) (surfaces : List Rat)
    (limits : List Impact.Limit) : Rat :=
  match common surfaces with
  | none => speed
  | some s => (Impact.Limit.closest? limits (μ.tangent speed s (after-before))).getD speed

private theorem adjust_valid (speed before after : Rat) (surfaces : List Rat)
    (limits : List Impact.Limit) (ok : ∀ c ∈ limits, c.accepts speed) :
    ∀ c ∈ limits, c.accepts (μ.adjust speed before after surfaces limits) := by
  unfold adjust
  split
  · exact ok
  · cases eq : Impact.Limit.closest? .. with
    | none => exact ok
    | some v => exact ((Impact.Limit.closest_iff ..).mp eq).1

variable (e : Restitution) (incoming out : Rat × Rat) (hits : List Impact)

/-- Apply friction on an unchanged axis. Keep the normal solution at corners
or when equally binding surfaces disagree on their tangential speed. -/
def applyTo : Rat × Rat :=
  if μ.coefficient = 0 then out
  else if incoming.1 = out.1 then
    let surfaces := hits.filterMap fun h =>
      if binding incoming.2 out.2 (Impact.vertical e incoming h) then some h.obstacle.1 else none
    (μ.adjust out.1 incoming.2 out.2 surfaces (hits.map (Impact.horizontal e incoming)),out.2)
  else if incoming.2 = out.2 then
    let surfaces := hits.filterMap fun h =>
      if binding incoming.1 out.1 (Impact.horizontal e incoming h) then some h.obstacle.2 else none
    (out.1,μ.adjust out.2 incoming.1 out.1 surfaces (hits.map (Impact.vertical e incoming)))
  else out

theorem applyTo_perm {xs ys : List Impact} (perm : xs.Perm ys) :
    μ.applyTo e incoming out xs = μ.applyTo e incoming out ys := by
  unfold applyTo adjust
  simp only [common_perm (perm.filterMap _),closest_perm (perm.map _)]

theorem applyTo_valid (ok : ∀ h ∈ hits, Impact.allows e incoming h out) :
    ∀ h ∈ hits, Impact.allows e incoming h (μ.applyTo e incoming out hits) := by
  simp only [Impact.allows,Bool.and_eq_true] at *
  unfold applyTo
  split
  · exact ok
  split
  · intro h mem
    refine ⟨⟨(ok h mem).1.1,?_⟩,(ok h mem).2⟩
    exact μ.adjust_valid _ _ _ _ (hits.map (Impact.horizontal e incoming))
      (by rw [List.forall_mem_map]; exact fun k m => (ok k m).1.2) _ (List.mem_map_of_mem mem)
  split
  · intro h mem
    refine ⟨(ok h mem).1,?_⟩
    exact μ.adjust_valid _ _ _ _ (hits.map (Impact.vertical e incoming))
      (by rw [List.forall_mem_map]; exact fun k m => (ok k m).2) _ (List.mem_map_of_mem mem)
  · exact ok

end Friction

namespace TickMotion
variable (m : TickMotion) (scene : List (Body × Point)) (e : Restitution) (μ : Friction)

/-- Keep the contact time and normal constraints from the frictionless response. -/
def respondWith : Response :=
  match m.respond scene e with
  | .resolved t out =>
    if μ.coefficient = 0 then .resolved t out else
      .resolved t (μ.applyTo e m.velocity out (scene.filterMap (m.touchingAt t)))
  | other => other

@[simp] theorem respondWith_zero : m.respondWith scene e .zero = m.respond scene e := by
  unfold respondWith
  cases m.respond scene e <;> simp [Friction.zero]

theorem respondWith_perm {a b : List (Body × Point)} (perm : a.Perm b) :
    m.respondWith a e μ = m.respondWith b e μ := by
  unfold respondWith
  rw [m.respond_perm e perm]
  cases m.respond b e <;> simp only [Friction.applyTo_perm _ _ _ _ (perm.filterMap _)]

theorem respondWith_valid {t : Rat} {out : Rat × Rat}
    (solved : m.respondWith scene e μ = .resolved t out) :
    ∀ h ∈ scene.filterMap (m.touchingAt t), Impact.allows e m.velocity h out := by
  unfold respondWith at solved
  cases eq : m.respond scene e <;> rw [eq] at solved <;> try contradiction
  rename_i time v
  have base : Impact.joint? e m.velocity (scene.filterMap (m.touchingAt time)) = some v := by
    unfold respond at eq
    dsimp only at eq
    split at eq
    · contradiction
    split at eq
    · rename_i _ h
      cases eq
      exact h
    · split at eq <;> contradiction
  have ok := ((Impact.joint_iff ..).mp base).1
  dsimp only at solved
  split at solved
  · cases solved
    exact ok
  · cases solved
    exact μ.applyTo_valid _ _ _ _ ok

theorem respondWith_no_reentry {t : Rat} {out : Rat × Rat} {h : Impact}
    (solved : m.respondWith scene e μ = .resolved t out)
    (mem : h ∈ scene.filterMap (m.touchingAt t)) (dt : Rat) (later : 0 ≤ dt) :
    ¬ (Impact.inside (h.separation.1 + dt * (out.1 - h.obstacle.1)) h.extent.1 ∧
       Impact.inside (h.separation.2 + dt * (out.2 - h.obstacle.2)) h.extent.2) :=
  Impact.allows_no_reentry e m.velocity (m.respondWith_valid scene e μ solved h mem) dt later

end TickMotion
end Gamelib.Motion
