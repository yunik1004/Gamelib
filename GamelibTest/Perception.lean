import Gamelib.AI.Perception

open Gamelib
namespace PerceptionTest

def guardView : Sight := ⟨⟨0,0,0⟩,⟨2,0,0⟩,5,1/2⟩
def wall : Box3 := ⟨⟨2,-1,-1⟩,⟨2,1,1⟩⟩
#guard guardView.inCone ⟨3,3,0⟩
#guard guardView.inCone ⟨4,0,3⟩
#guard !guardView.inCone ⟨3,4,0⟩
#guard !guardView.inCone ⟨5,1,0⟩
#guard !guardView.inCone ⟨-1,0,0⟩
#guard !{ guardView with forward := ⟨0,0,0⟩ }.inCone guardView.eye
#guard !{ guardView with cosSq := 2 }.inCone guardView.eye
#guard !{ guardView with cosSq := -1 }.inCone guardView.eye
#guard guardView.sees [wall] guardView.eye
#guard !guardView.sees [wall] ⟨4,2,0⟩
#guard !guardView.sees [wall] ⟨2,0,0⟩
#guard guardView.sees [wall] ⟨4,3,0⟩
def ally := { guardView with eye := ⟨3,0,0⟩ }
#guard Sight.shared [guardView,ally] [wall] id [⟨4,0,0⟩,⟨2,0,0⟩,⟨4,3,0⟩] ==
  [⟨4,0,0⟩,⟨4,3,0⟩]

end PerceptionTest
