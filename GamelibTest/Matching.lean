import Gamelib.Verification.Matching

namespace GamelibTest.Matching
open Gamelib

private def one : Interval Nat := ⟨1,1,by decide⟩
private def optional : Interval Nat := ⟨0,1,by decide⟩

-- Both phases must be able to displace an earlier choice.
#guard (Gamelib.Matching.mk [[0,1],[0]] [one,one]).solve == .assigned [1,0]
#guard (Gamelib.Matching.mk [[0,1],[0]] [optional,optional]).solve == .assigned [1,0]
#guard (Gamelib.Matching.mk [[0,1],[1,2],[0]] [one,optional,optional]).solve == .assigned [1,2,0]
#guard (Gamelib.Matching.mk [[0,1]] [one,one]).solve == .shortage [0,1]
#guard (Gamelib.Matching.mk [[0,0],[0]] [one]).solve == .overload [0]
#guard (Gamelib.Matching.mk [[]] []).solve == .overload []
#guard (Gamelib.Matching.mk [] []).solve == .assigned []
#guard (Gamelib.Matching.mk [[1]] [one]).solve == .invalidInput
#guard !(Gamelib.Matching.mk [[0]] [one]).shortage [0,0]
#guard !(Gamelib.Matching.mk [[0]] [one]).accepts [0,0]
#guard !(Gamelib.Matching.mk [[0]] [one]).accepts []

private def ranges : List (Interval Nat) := [
  ⟨0,0,by decide⟩,optional,⟨0,2,by decide⟩,one,⟨1,2,by decide⟩,⟨2,2,by decide⟩]

-- Enumerate all eight assignments independently of the solver.
private def agrees (mask : Nat) (a b : Interval Nat) : Bool :=
  let allowed := fun i j => mask.testBit (i*2+j)
  let m : Gamelib.Matching := ⟨(List.range 3).map fun i => [0,1].filter (allowed i),[a,b]⟩
  let possible := (List.range 8).any fun bits =>
    let owner := fun i => if bits.testBit i then 1 else 0
    let n := (List.range 3).countP (fun i => owner i == 0)
    (List.range 3).all (fun i => allowed i (owner i)) &&
      decide (a.contains n) && decide (b.contains (3-n))
  match m.solve with
  | .assigned xs => possible && m.accepts xs
  | .shortage bins => !possible && m.shortage bins
  | .overload bins => !possible && m.overload bins
  | _ => false

#guard (List.range 64).all fun mask => ranges.all fun a => ranges.all (agrees mask a)

end GamelibTest.Matching
