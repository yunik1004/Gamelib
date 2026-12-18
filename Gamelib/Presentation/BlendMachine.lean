import Gamelib.Presentation.PoseBlend
import Gamelib.Core.Ramp

/-! Ordered animation transitions with independent source and destination clocks. -/

namespace Gamelib.Animation

/-- A transition starts when its predicate accepts the current input and
the source has reached the minimum local age. Duration zero switches immediately. -/
structure Transition (S I : Type) where
  target : S
  accepts : I → Bool
  minimumAge : Nat := 0
  duration : Nat := 0

/-- Sample a local pose per state. The sampler chooses whether to loop a clip. -/
structure BlendMachine (S I B : Type) where
  initial : S
  routes : S → List (Transition S I)
  pose : S → Nat → B → Rigid3

namespace BlendMachine

/-- During a crossfade the active state is the destination. -/
structure Cursor (S : Type) where
  active : S
  age : Nat := 0
  source : Option (S × Nat × Nat) := none
  deriving Repr, DecidableEq

variable {S I B : Type} (m : BlendMachine S I B)

def start : Cursor S := {active := m.initial}

/-- Start the first matching transition. Ignore new triggers until the fade
ends. The source retains its local age and the destination starts at zero. -/
def trigger (c : Cursor S) (input : I) : Cursor S :=
  if c.source.isSome then c else
  match (m.routes c.active).find? (fun r => c.age ≥ r.minimumAge && r.accepts input) with
  | none => c
  | some r => { active := r.target
                source := if r.duration = 0 then none else some (c.active,c.age,r.duration) }

/-- Advance both clocks by the same tick count. Drop the source at the end. -/
def Cursor.advance (c : Cursor S) (ticks : Nat) : Cursor S :=
  { c with age := c.age + ticks, source := c.source.bind fun (s,age,duration) =>
      if c.age + ticks < duration then some (s,age+ticks,duration) else none }

theorem Cursor.advance_add (c : Cursor S) (a b : Nat) :
    (c.advance a).advance b = c.advance (a+b) := by
  cases h : c.source with
  | none => simp [advance,h,Nat.add_assoc]
  | some p =>
    obtain ⟨s,t,d⟩ := p
    simp [advance,h,Nat.add_assoc]
    split <;> simp_all <;> grind

/-- Sample the source at fade start and the destination at and after its end. -/
def sample (c : Cursor S) (bone : B) : Rigid3 :=
  match c.source with
  | none => m.pose c.active c.age bone
  | some (s,t,d) =>
    let tree : BlendTree B Unit := .mix (fun _ _ => Ramp.fraction d c.age)
      (.leaf fun _ => m.pose s t) (.leaf fun _ => m.pose c.active c.age)
    tree.sample () bone

theorem sample_start (s dst : S) (age duration : Nat) (bone : B) :
    m.sample ⟨dst,0,some (s,age,duration)⟩ bone = m.pose s age bone := by
  simp [sample,BlendTree.sample]

theorem sample_after (s dst : S) (age duration ticks : Nat) (bone : B) (done : duration ≤ ticks) :
    m.sample ((Cursor.mk dst 0 (some (s,age,duration))).advance ticks) bone =
      m.pose dst ticks bone := by
  simp [sample,Cursor.advance,Nat.not_lt.mpr done]

end BlendMachine
end Gamelib.Animation
