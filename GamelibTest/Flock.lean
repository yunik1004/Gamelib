import Gamelib.AI.Flock
import Gamelib.AI.Perception

open Gamelib
namespace FlockTest

def member (x : Int) (v : Int := 0) : Flock.Member := ⟨⟨x,0,0⟩,⟨v,0,0⟩⟩
def gather : Flock := ⟨6,2,1,0,0,4⟩
def pair (i : Bool) := member (if i then 3 else 0)
#guard gather.step [false,true] pair == [(false,member 3 3),(true,member 0 (-3))]
#guard gather.steer (member 0) [member 6] == ⟨4,0,0⟩
#guard gather.steer (member 0) [member 7] == ⟨0,0,0⟩
#guard gather.steer (member 0 (-8)) [] == ⟨-4,0,0⟩
#guard gather.steer (member 0) [member (-2),member (-1)] == ⟨-1,0,0⟩
#guard { gather with separation := 2 }.steer (member 0) [member 2] == ⟨-2,0,0⟩
#guard { gather with alignment := 1, cohesion := 0 }.steer (member 0 1)
  [member 2 4,member 3 2] == ⟨3,0,0⟩
def visible (i j : Bool) :=
  let sight : Sight := ⟨(pair i).position,⟨1,0,0⟩,6,1⟩
  sight.sees [] (pair j).position
#guard gather.step [true,false] pair visible == [(true,member 3),(false,member 3 3)]
end FlockTest
