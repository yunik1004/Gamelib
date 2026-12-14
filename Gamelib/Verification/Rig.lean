import Gamelib.Verification.Inspection
namespace Gamelib

structure Bone where
  name : String
  parent : Option String
  deriving Repr, DecidableEq

structure KeyTrack where
  node : String
  kind : String
  timesMs : List Nat
  varying : Bool
  deriving Repr

structure MotionClip where
  name : String
  durationMs : Nat
  tracks : List KeyTrack
  deriving Repr

structure RigFacts where
  vertices : Nat
  triangles : Nat
  invalidWeights : Nat
  bones : List Bone
  clips : List MotionClip
  deriving Repr

namespace RigFacts

def geometry : Check RigFacts :=
  ⟨"expected nonempty polygon mesh",fun r => r.vertices > 0 && r.triangles > 0⟩
def skin : Check RigFacts :=
  ⟨"missing bones or non-normalized skin weights",fun r =>
    !r.bones.isEmpty && r.invalidWeights == 0⟩
def joint (name : String) (parent : Option String) : Check RigFacts :=
  ⟨s!"expected joint {name} under {repr parent}",fun r => r.bones.contains ⟨name,parent⟩⟩
def clip (name : String) (durationMs : Nat) : Check RigFacts :=
  ⟨s!"expected clip {name} lasting {durationMs}ms",fun r =>
    r.clips.any fun c => c.name == name && c.durationMs == durationMs⟩
def motion (clipName node kind : String) (times : List Nat) : Check RigFacts :=
  ⟨s!"expected varying {kind} keys on {node} in {clipName} at {times}ms",fun r =>
    r.clips.any fun c => c.name == clipName && c.tracks.any fun t =>
      t.node == node && t.kind == kind && t.varying && t.timesMs == times⟩

end RigFacts
end Gamelib
