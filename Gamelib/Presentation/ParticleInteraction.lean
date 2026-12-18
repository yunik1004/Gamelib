import Gamelib.Presentation.ParticleMotion
import Gamelib.Core.Minimum

/-! Advance point particles together and emit new particles at swept contacts. -/

namespace Gamelib.Particle

/-- Remaining ticks count movement steps. Zero means expired. -/
structure Body (I : Type) where
  id : I
  motion : Motion
  remaining : Nat
  deriving DecidableEq, Repr

namespace Body

variable {I O : Type}

/-- The first point of contact with a closed box during this tick. -/
structure Hit (O : Type) where
  obstacle : O
  fraction : Rat
  position : Vector3
  deriving DecidableEq, Repr

private def impacts (boxes : List (O × Box3)) (a b : Vector3) :=
  boxes.filterMap fun (id,box) =>
    (box.clipSegment a b).map fun interval =>
      Hit.mk id interval.first (a.lerp b interval.first)

/-- Prefer the first obstacle in input order on simultaneous contact.
Starting inside an obstacle gives a hit at fraction zero. -/
def firstHit? (boxes : List (O × Box3)) (a b : Vector3) :=
  (impacts boxes a b).minOn? Hit.fraction

theorem firstHit?_none_iff (boxes : List (O × Box3)) (a b : Vector3) :
    firstHit? boxes a b = none ↔
      ∀ p ∈ boxes, ∀ t : Rat, 0 ≤ t → t ≤ 1 → ¬p.2.ContainsPoint (a.lerp b t) := by
  have spec := minOn?_spec Hit.fraction (impacts boxes a b)
  have miss : firstHit? boxes a b = none ↔ ∀ h, h ∉ impacts boxes a b := by
    unfold firstHit?
    split at spec
    · simp_all
    · rename_i h eq
      simp [eq]
      exact ⟨h,spec.1⟩
  rw [miss,← List.eq_nil_iff_forall_not_mem]
  simp [impacts,List.filterMap_eq_nil_iff,← Option.not_isSome_iff_eq_none,Box3.clipSegment_isSome]

/-- A spring of zero rest length to each live peer, including coincident
particles with zero contribution. Negative strength repels. -/
def pull (p : Body I) (strength : Rat) (peers : List (Body I)) : Vector3 :=
  if strength = 0 then ⟨0,0,0⟩ else
  let d := peers.foldl (fun total q =>
    if q.remaining = 0 then total else total + (q.motion.origin - p.motion.origin))
    (⟨0,0,0⟩ : Vector3)
  ⟨strength*d.x,strength*d.y,strength*d.z⟩

private def accumulate (totals : Vector3 × Rat) (q : Body I) :=
  if q.remaining = 0 then totals else (totals.1 + q.motion.origin,totals.2 + 1)

private def displacement (totals : Vector3 × Rat) (v : Vector3) : Vector3 :=
  totals.1 - ⟨totals.2*v.x,totals.2*v.y,totals.2*v.z⟩

private theorem displacement_fold (peers : List (Body I)) (totals : Vector3 × Rat) (v : Vector3) :
    displacement (peers.foldl accumulate totals) v =
      peers.foldl (fun total q =>
        if q.remaining = 0 then total else total + (q.motion.origin - v))
        (displacement totals v) := by
  induction peers generalizing totals with
  | nil => rfl
  | cons q rest ih =>
    rw [List.foldl_cons,ih,List.foldl_cons]
    congr 1
    unfold accumulate
    split
    · rfl
    simp only [displacement,Vector3.add_eq,Vector3.sub_eq,Vector3.mk.injEq]
    grind

private def advanceAll (peers : List (Body I)) (force : Body I → Vector3)
    (boxes : List (O × Box3)) (spawn : Body I → Hit O → List (Body I)) : List (Body I) :=
  peers.flatMap fun p =>
    if p.remaining = 0 then [] else
    let velocity := p.motion.velocityAt 1 + force p
    let stop := p.motion.origin + velocity
    let next := {p with motion.velocity := velocity, remaining := p.remaining - 1}
    match firstHit? boxes p.motion.origin stop with
    | some hit => spawn {next with motion.origin := hit.position} hit
    | none => if next.remaining = 0 then [] else [{next with motion.origin := stop}]

/-- Apply constant acceleration and peer pull to velocity, then drift for
one tick at that velocity. All peers use the same starting snapshot.
On contact replace the parent with the callback's particles in place.
The callback receives the parent at impact with its incoming velocity.
Children first move on the next step. Compiled code sums live positions
and counts once per tick when peer pull is active. -/
def step (peers : List (Body I)) (strength : Rat) (boxes : List (O × Box3))
    (spawn : Body I → Hit O → List (Body I)) : List (Body I) :=
  advanceAll peers (fun p => p.pull strength peers) boxes spawn

private def stepFast (peers : List (Body I)) (strength : Rat) (boxes : List (O × Box3))
    (spawn : Body I → Hit O → List (Body I)) : List (Body I) :=
  if strength = 0 then advanceAll peers (fun _ => ⟨0,0,0⟩) boxes spawn else
  let totals := peers.foldl accumulate (⟨0,0,0⟩,0)
  advanceAll peers (fun p =>
    let d := displacement totals p.motion.origin
    ⟨strength*d.x,strength*d.y,strength*d.z⟩) boxes spawn

@[csimp] private theorem step_eq : @step = @stepFast := by
  funext I O peers strength boxes spawn
  unfold step stepFast
  split
  · rename_i zero
    simp [pull,zero]
  rename_i nonzero
  dsimp only
  congr 1
  funext p
  simp only [pull,nonzero,↓reduceIte,displacement_fold]
  simp [displacement,Vector3.sub_eq,Rat.sub_self]

end Body
end Gamelib.Particle
