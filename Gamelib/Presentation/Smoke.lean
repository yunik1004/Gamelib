import Gamelib.Presentation.ParticleInteraction
import Std.Data.HashMap

/-! Transport smoke through connected cells and couple it to moving particles. -/

namespace Gamelib.Smoke

/-- Smoke mass in one cell. The caller defines the grid or room graph. -/
structure Mass where
  value : Rat
  nonneg : 0 ≤ value := by decide +kernel
  deriving Repr, DecidableEq

/-- Move a fraction of the upstream mass downstream, then mix the two
post-advection amounts. A diffusion fraction of one half equalizes them. -/
structure Flux where
  advection : Rat
  diffusion : Rat
  valid : 0 ≤ advection ∧ advection ≤ 1 ∧ 0 ≤ diffusion ∧ diffusion ≤ 1/2 :=
    by decide +kernel
  deriving Repr, DecidableEq

namespace Flux
variable (f : Flux)

private def mix (a b : Mass) : Mass :=
  ⟨(1-f.diffusion)*a.value + f.diffusion*b.value,by
    obtain ⟨_,_,lo,hi⟩ := f.valid
    exact Rat.add_nonneg (Rat.mul_nonneg (by grind) a.nonneg)
      (Rat.mul_nonneg lo b.nonneg)⟩

def transfer (up down : Mass) : Mass × Mass :=
  let left : Mass := ⟨(1-f.advection)*up.value,
    Rat.mul_nonneg (by have := f.valid; grind) up.nonneg⟩
  let right : Mass := ⟨down.value + f.advection*up.value,
    Rat.add_nonneg down.nonneg (Rat.mul_nonneg f.valid.1 up.nonneg)⟩
  (f.mix left right,f.mix right left)

theorem conserve (up down : Mass) :
    (f.transfer up down).1.value + (f.transfer up down).2.value = up.value + down.value := by
  simp only [transfer,mix]
  grind

end Flux

structure Link (K : Type) where
  source : K
  target : K
  flux : Flux

variable {K I O : Type} [DecidableEq K] [Hashable K]
abbrev Field (K : Type) [DecidableEq K] [Hashable K] := Std.HashMap K Mass

/-- Unlisted cells start empty. A self-link moves no smoke. -/
def exchange (field : Field K) (link : Link K) : Field K :=
  if link.source = link.target then field
  else
    let (a,b) := link.flux.transfer (field.getD link.source ⟨0,by decide⟩)
      (field.getD link.target ⟨0,by decide⟩)
    (field.insert link.source a).insert link.target b

/-- Run links in order. A later link can transport smoke that entered its
source earlier in this pass. Omit closed links to model solid boundaries. -/
def transport (field : Field K) (links : List (Link K)) :=
  links.foldl exchange field

theorem transport_append (field : Field K) (a b : List (Link K)) :
    transport field (a ++ b) = transport (transport field a) b := by
  simp [transport,List.foldl_append]

/-- Entraining flow. The fraction of wind velocity in the result is
mass / (1 + mass), so an empty cell leaves particle velocity unchanged. -/
def entrain (mass : Mass) (wind velocity : Vector3) :=
  velocity.lerp wind (mass.value / (1 + mass.value))

theorem entrain_bound (mass : Mass) (wind velocity : Vector3) {bound : Rat}
    (hw : wind.normSq ≤ bound) (hv : velocity.normSq ≤ bound) :
    (entrain mass wind velocity).normSq ≤ bound := by
  have pos : 0 < 1 + mass.value := by have := mass.nonneg; grind
  apply Vector3.lerp_normSq_le _ _ _ _ hv hw
  · rw [← Rat.not_lt,Rat.div_lt_iff pos]
    have := mass.nonneg
    grind
  · rw [← Rat.not_lt,Rat.lt_div_iff pos]
    grind

/-- Live particles deposit smoke at their starting positions. Transport
that smoke, entrain particle velocities, then apply peer forces and swept
contacts once. The caller supplies wind and cell boundaries. -/
def step (field : Field K) (links : List (Link K)) (locate : Vector3 → K)
    (wind : K → Vector3) (emit : I → Mass) (particles : List (Particle.Body I))
    (strength : Rat) (boxes : List (O × Box3))
    (spawn : Particle.Body I → Particle.Body.Hit O → List (Particle.Body I)) :
    Field K × List (Particle.Body I) :=
  let deposited := particles.foldl (fun f p =>
    if p.remaining = 0 then f
    else
      let k := locate p.motion.origin
      let prior := f.getD k ⟨0,by decide⟩
      let extra := emit p.id
      f.insert k ⟨prior.value+extra.value,Rat.add_nonneg prior.nonneg extra.nonneg⟩) field
  let next := transport deposited links
  let moving := particles.map fun p =>
    let k := locate p.motion.origin
    let mass := next.getD k ⟨0,by decide⟩
    {p with motion.velocity := entrain mass (wind k) p.motion.velocity}
  (next,Particle.Body.step moving strength boxes spawn)

end Gamelib.Smoke
