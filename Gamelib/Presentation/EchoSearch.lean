import Gamelib.Presentation.RoomAudio
import Gamelib.Space.UnitDirection
import Gamelib.Core.Minimum

/-! Search finite reflecting patches by mirroring a source across successive planes. -/

namespace Gamelib.RoomAudio

/-- A two-sided reflecting plane clipped to a closed box. A reflector adds
a possible bounce. Use room barriers separately for transmission losses. -/
structure Reflector where
  point : Vector3
  normal : UnitDirection
  bounds : Box3
  retention : Rat
  valid : 0 ≤ retention ∧ retention ≤ 1 := by decide +kernel
  deriving Repr, DecidableEq

namespace Reflector
local instance (b : Box3) (p : Vector3) : Decidable (b.ContainsPoint p) := by
  unfold Box3.ContainsPoint
  infer_instance
variable (w : Reflector)

def side (p : Vector3) : Rat :=
  let d := p-w.point
  let n := w.normal.axis
  d.x*n.x + d.y*n.y + d.z*n.z

/-- Mirror a point through the infinite plane without normalizing its normal. -/
def image (p : Vector3) : Vector3 :=
  let n := w.normal.axis
  let k := (2*w.side p) / n.normSq
  p - ⟨k*n.x,k*n.y,k*n.z⟩

theorem image_side (p : Vector3) : w.side (w.image p) = -w.side p := by
  have h := Rat.div_mul_cancel (a := 2*w.side p) (Rat.ne_of_gt w.normal.positive)
  simp only [image,side,Vector3.sub_eq,Vector3.normSq] at h ⊢
  grind

/-- Intersect an image-to-receiver ray with the finite patch. The hit must
be strictly inside the ray. Parallel and coplanar rays have no unique hit. -/
def hit? (virtual receiver : Vector3) : Option Vector3 := do
  let diff := w.side virtual - w.side receiver
  guard (diff ≠ 0)
  let t := w.side virtual / diff
  guard (0 < t ∧ t < 1)
  let p := virtual.lerp receiver t
  guard (w.bounds.ContainsPoint p)
  return p

theorem hit?_spec {virtual receiver p : Vector3} (h : w.hit? virtual receiver = some p) :
    w.side p = 0 ∧ w.bounds.ContainsPoint p := by
  simp [hit?,guard,Option.bind_eq_some_iff] at h
  obtain ⟨diff,_,inside,rfl⟩ := h
  refine ⟨?_,inside⟩
  have eq := Rat.div_mul_cancel (a := w.side virtual) diff
  simp only [side,Vector3.sub_eq,Vector3.lerp] at eq ⊢
  grind

end Reflector

variable {B : Type} (room : Acoustics B) (band : B)

/-- Unfold the source along the ordered patches, then trace the reflected
points back from the receiver. Include a final leg to the listener. -/
def reflectedLegs? (listener : Vector3) : Vector3 → List Reflector → Option (List (Leg B))
  | _, [] => some [{room,destination := listener}]
  | source, w :: rest => do
    let image := w.image source
    let legs ← reflectedLegs? listener image rest
    let first ← legs.head?
    let hit ← w.hit? image first.destination
    return ⟨room,hit,w.retention,w.valid⟩ :: legs

/-- An audible reflected path, including the reflection points in travel order. -/
structure Echo where
  points : List Vector3
  tap : SoundTap
  deriving Repr, DecidableEq

variable (source listener : Vector3)

/-- Solve one proposed order of reflections. Reject direct paths and silent returns. -/
def echo? (order : List Reflector) : Option Echo := do
  guard (!order.isEmpty)
  let legs ← reflectedLegs? room listener source order
  let tap := (path band source legs).2
  guard (0 < tap.gain)
  return ⟨legs.dropLast.map Leg.destination,tap⟩

private def orders (walls : List Reflector) : Nat → List (List Reflector)
  | 0 => [[]]
  | n+1 =>
    let suffixes := orders walls n
    walls.flatMap fun w => suffixes.map (w :: ·)

/-- Search every order up to the bounce limit, including repeats. Work grows
exponentially with the limit. Use small limits and local candidate patches. -/
def echoes (walls : List Reflector) (limit : Nat) :=
  (List.range limit).flatMap fun i =>
    (orders walls (i+1)).filterMap (echo? room band source listener)

/-- Return the first arrival. On equal delays prefer fewer bounces, then
the earlier sequence in declaration order. -/
def firstEcho? (walls : List Reflector) (limit : Nat) :=
  (echoes room band source listener walls limit).minOn? fun e => e.tap.delay

theorem firstEcho?_spec (walls : List Reflector) (limit : Nat) :
    let all := echoes room band source listener walls limit
    match firstEcho? room band source listener walls limit with
    | none => ∀ e, e ∉ all
    | some e => e ∈ all ∧ ∀ other ∈ all, e.tap.delay ≤ other.tap.delay :=
  by
  have h := minOn?_spec (fun e : Echo => e.tap.delay) (echoes room band source listener walls limit)
  unfold firstEcho?
  dsimp only
  split at h <;> simp_all

end Gamelib.RoomAudio
