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

private def pairsAgree (mask : Nat) (a b : Interval Nat) (pairs : Nat) : Bool :=
  let allowed := fun i j => mask.testBit (i*2+j)
  let m : Gamelib.Matching := ⟨(List.range 3).map fun i => [0,1].filter (allowed i),[a,b]⟩
  let ok := fun i j => pairs.testBit (i*2+j)
  let link : Gamelib.Matching.PairCheck := fun x y =>
    x.2 + 1 != y.2 || ok x.1 y.1
  let possible := (List.range 8).any fun bits =>
    let owner := fun i => if bits.testBit i then 1 else 0
    let n := (List.range 3).countP (fun i => owner i == 0)
    (List.range 3).all (fun i => allowed i (owner i)) &&
      decide (a.contains n) && decide (b.contains (3-n)) &&
      ok (owner 0) (owner 1) && ok (owner 1) (owner 2)
  let cost := fun xs : List Nat => xs.count 1
  let candidates := (List.range 8).map fun bits =>
    (List.range 3).map fun i => if bits.testBit i then 1 else 0
  let best := ((candidates.filter (m.acceptsPairs link)).map cost).min?
  let reference := m.minimizePairs link cost
  let pruned := m.minimizePairsWith link cost cost (by
    intro pre rest
    simp [cost,List.count_append])
  let optimal := match reference with
    | none => !possible && best.isNone
    | some (xs,n) => possible && m.acceptsPairs link xs && cost xs == n && best == some n
  optimal && reference == pruned &&
  match m.solvePairs link with
  | some xs => possible && m.accepts xs && ok xs[0]! xs[1]! && ok xs[1]! xs[2]!
  | none => !possible

example : ((List.range 64).all fun mask => ranges.all fun a => ranges.all fun b =>
    (List.range 16).all (pairsAgree mask a b)) = true := by native_decide

private def anyPair : Gamelib.Matching.PairCheck := fun _ _ => true
#guard (Gamelib.Matching.mk [[1]] [one]).minimizePairs anyPair List.length == none
#guard (Gamelib.Matching.mk [] []).minimizePairs anyPair (fun _ => 3) == some ([],3)
#guard (Gamelib.Matching.mk [[1,0],[0,1]] [one,one]).minimizePairs anyPair
    (fun _ => 4) == some ([1,0],4)

end GamelibTest.Matching
