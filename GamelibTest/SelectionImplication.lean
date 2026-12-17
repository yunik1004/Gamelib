import Gamelib.Verification.Assignment.Optimization.Counts

namespace SelectionImplicationTest
open Gamelib

private def countIntervals : List (Interval Nat) :=
  [⟨0,0,by decide⟩,⟨0,1,by decide⟩,⟨0,2,by decide⟩,
   ⟨1,1,by decide⟩,⟨1,2,by decide⟩,⟨2,2,by decide⟩]

-- Each row ranges over all subsets of three candidates. Compare every
-- verdict with the Cartesian product, ignoring compatibility.
private def certifyCounts : Bool :=
  let masks := List.range 8
  let rows := masks.map fun code => (List.range 3).filter code.testBit
  let rules : List (Assignment.CountRule Nat) :=
    masks.flatMap fun code => countIntervals.map fun i => ⟨code.testBit,i⟩
  rows.all fun a => rows.all fun b =>
    let picks := a.flatMap fun x => b.map fun y => [x,y]
    rules.all fun old => rules.all fun new =>
      new.impliedBy [a,b] [old] ==
        picks.all fun xs => !old.accepts xs || new.accepts xs

example : certifyCounts = true := by native_decide

private def exactlyOne : Assignment.CountRule Nat := ⟨(· == 1),⟨1,1,by decide⟩⟩
#guard exactlyOne.impliedBy [[1],[0]] []
#guard !exactlyOne.impliedBy [[1],[0,1]] []
#guard exactlyOne.impliedBy [[0,1],[0,1]]
  [⟨(· == 1),⟨1,2,by decide⟩⟩,⟨(· != 0),⟨0,1,by decide⟩⟩]
-- One row can lose a hit. Two required nonzero entries still force a one.
#guard (Assignment.CountRule.mk (· == 1) ⟨1,2,by decide⟩).impliedBy [[0,1],[0,2]]
  [⟨(· != 0),⟨2,2,by decide⟩⟩]
private def oneZero : Assignment.CountRule Nat := ⟨(· == 0),⟨1,1,by decide⟩⟩
#guard exactlyOne.impliedBy [[0,1],[0,1]] [oneZero]
#guard !exactlyOne.impliedBy [[0,1],[0,1,2]] [oneZero]
#guard !exactlyOne.impliedBy [[0,1],[0,1]] [⟨(· ≤ 1),⟨2,2,by decide⟩⟩]
-- The second row forces a hit on the new test only.
#guard (Assignment.CountRule.mk (· != 0) ⟨2,2,by decide⟩).impliedBy [[0,1],[2]] [exactlyOne]
#guard !exactlyOne.impliedBy [] []
#guard exactlyOne.impliedBy [[]] []
#guard exactlyOne.impliedBy [[0],[0]] [exactlyOne]
-- Together the premises force the third value, but neither does so alone.
#guard !(Assignment.CountRule.mk (· == 2) ⟨1,1,by decide⟩).impliedBy [[0,1,2]]
  [⟨(· != 0),⟨1,1,by decide⟩⟩,⟨(· != 1),⟨1,1,by decide⟩⟩]

-- The two bits represent the old and new predicates. Each row can
-- contain any subset of the four possible truth pairs.
private def threeRows : Bool :=
  let sets := (List.range 16).map fun code => (List.range 4).filter code.testBit
  let ranges := countIntervals ++ [⟨0,3,by decide⟩,⟨1,3,by decide⟩,
    ⟨2,3,by decide⟩,⟨3,3,by decide⟩]
  sets.all fun a => sets.all fun b => sets.all fun c =>
    let picks := a.flatMap fun x => b.flatMap fun y => c.map fun z => [x,y,z]
    ranges.all fun i =>
      let old : Assignment.CountRule Nat := ⟨fun x => x.testBit 0,i⟩
      let eligible := picks.filter old.accepts
      ranges.all fun j =>
        let new : Assignment.CountRule Nat := ⟨fun x => x.testBit 1,j⟩
        new.impliedBy [a,b,c] [old] == eligible.all new.accepts

example : threeRows = true := by native_decide

end SelectionImplicationTest
