import Gamelib.Verification.Assignment.CountAudit

namespace CountAuditTest
open Gamelib.Assignment

private def quota (k n : Nat) : CountRule Nat := ⟨(· == k),⟨n,n,Nat.le_refl _⟩⟩
private def target := quota 2 1

#guard (target.auditCounts [] []).fail == some []
#guard (target.auditCounts [] []).pass.isNone
#guard countProfiles [target] [[0],[],[2]] == []
#guard countProfiles [] [[0,0,1],[2,2]] == [([], [0,2])]
#guard countProfiles [target,target] [[0,2,0],[2,2]] ==
  [([1,1],[0,2]),([2,2],[2,2])]

-- Neither exclusion alone requires the last item.
private def forced := target.auditCounts [[0,1,2]] [quota 0 0,quota 1 0]
#guard forced.pass == some [2] && forced.fail.isNone
private def mixed := target.auditCounts [[0,1,2]] [quota 0 0]
#guard mixed.pass == some [2] && mixed.fail == some [1]
private def impossible := target.auditCounts [[0,1,2]] [quota 0 1,quota 1 1]
#guard impossible.pass.isNone && impossible.fail.isNone

private def check (a b c : List Nat) :=
  let picks := a.flatMap fun x => b.flatMap fun y => c.map fun z => [x,y,z]
  let tests := [quota 0 0,quota 1 0,quota 2 0]
  let totals := fun xs : List Nat => tests.map fun t => xs.countP t.test
  let profiles := countProfiles tests [a,b,c]
  let keys := profiles.map Prod.fst
  keys == (picks.map totals).eraseDups &&
    profiles.all (fun p => picks.contains p.2 && totals p.2 == p.1) &&
    (List.range 4).all fun i => (List.range 4).all fun j =>
      let required := [quota 0 i,quota 1 j]
      let eligible := picks.filter fun xs => required.all fun r => r.accepts xs
      (List.range 8).all fun mask =>
        let goal : CountRule Nat := ⟨mask.testBit,⟨1,2,by decide⟩⟩
        let audit := goal.auditCounts [a,b,c] required
        audit.pass == eligible.find? goal.accepts &&
          audit.fail == eligible.find? fun xs => !goal.accepts xs

-- All three-row catalogs over three values, every pair of exact quotas,
-- and all eight predicates for the target interval.
example : (let rows := (List.range 8).map fun n => (List.range 3).filter n.testBit
    rows.all fun a => rows.all fun b => rows.all (check a b)) = true := by native_decide

private def large := List.replicate 60 [0,1,2]
#guard (countProfiles [quota 0 20,quota 1 20,quota 2 20] large).length == 1891
private def balanced := (quota 2 20).auditCounts large [quota 0 20,quota 1 20]
#guard balanced.pass.isSome && balanced.fail.isNone

-- Keep suffixes with equal counts when an earlier slot distinguishes them.
private def allow (x y : Nat) := x != 0 || y != 1
#guard compatibleCountProfiles [] allow [[0],[2],[1,2]] == [([], [0,2,2])]
#guard compatibleCountProfiles [] allow [[1],[2],[0]] == [([], [1,2,0])]
#guard compatibleCountProfiles [] allow [[0],[],[1]] == []
#guard compatibleCountProfiles [target] allow [] == [([0],[])]
#guard compatibleCountProfiles [target] allow [[0,0],[2,2]] == [([1],[0,2])]

-- Compare every directed relation on three values with explicit enumeration.
private def compareDirected (mask : Nat) (values : List Nat) :=
  let rows := [values,values,values]
  let pair := fun x y => mask.testBit (3*x+y)
  let picks := values.flatMap fun x => values.flatMap fun y =>
    (values.filter fun z => pair x y && pair x z && pair y z).map fun z => [x,y,z]
  let rules := [quota 0 0,quota 1 0]
  let totals := fun xs : List Nat => rules.map fun r => xs.countP r.test
  let profiles := compatibleCountProfiles rules pair rows
  profiles.map Prod.fst == (picks.map totals).eraseDups &&
    profiles.all (fun p => picks.contains p.2 && totals p.2 == p.1) &&
    (List.range 4).all fun n =>
      let required := quota 1 n
      let eligible := picks.filter required.accepts
      (List.range 8).all fun code =>
        let goal : CountRule Nat := ⟨code.testBit,⟨1,2,by decide⟩⟩
        let result := goal.auditCompatibleCounts pair rows [required]
        result.pass == eligible.find? goal.accepts &&
          result.fail == eligible.find? fun xs => !goal.accepts xs

example : ((List.range 512).all fun mask =>
    compareDirected mask [0,1,2] && compareDirected mask [2,1,0]) = true := by native_decide

-- Row values need no equality instance.
private def readers : List (List (Nat → Nat)) := [[id],[fun _ => 0,fun _ => 3]]
private def readsThree : CountRule (Nat → Nat) := ⟨fun f => f 1 == 3,⟨1,1,by decide⟩⟩
#guard (readsThree.auditCompatibleCounts (fun f g => f 1 < g 1) readers []).pass.isSome
#guard (readsThree.auditCompatibleCounts (fun f g => f 1 < g 1) readers []).fail.isNone

private def anyPair (_ _ : Nat) := true
private def anyList (_ : List Nat) := true
private def two := [[1,0],[1,0]]
private def one := quota 1 1

-- Preserve order across shortages and surpluses. The first failure here
-- has two hits, even though zero hits would also fail.
#guard (one.auditCountsWhere anyPair two [] anyList).fail == some [1,1]
#guard (one.auditCountsWhere anyPair two [] (· == [0,1])).pass == some [0,1]
#guard (one.auditCountsWhere anyPair two [one] anyList [one]).pass.isNone
#guard (one.auditCountsWhere anyPair two [one] anyList [one]).fail.isNone
#guard solveCountedExcept anyPair [] [] [one] == some []
#guard solveCountedExcept anyPair [] [] [quota 1 0] == none
#guard solveCountedExcept anyPair [[1],[]] [] [] == none
#guard solveCountedExcept anyPair two [] [quota 1 0,one,quota 1 2] == none
#guard solveCountedExcept anyPair two [] [quota 1 0,quota 1 2] == some [1,0]

-- The forbidden interval covers every possible completion at the root.
#guard solveCountedExcept anyPair (List.replicate 64 [0,1]) []
  [⟨(· == 1),⟨0,64,by decide⟩⟩] == none

private def intervals : List (Gamelib.Interval Nat) :=
  [⟨0,0,by decide⟩,⟨0,1,by decide⟩,⟨0,2,by decide⟩,⟨0,3,by decide⟩,
   ⟨1,1,by decide⟩,⟨1,2,by decide⟩,⟨1,3,by decide⟩,
   ⟨2,2,by decide⟩,⟨2,3,by decide⟩,⟨3,3,by decide⟩]

private def checkFinal (mask : Nat) :=
  let pair := fun x y => mask.testBit (2*x+y)
  let values := [1,0]
  let picks := values.flatMap fun x => values.flatMap fun y =>
    (values.filter fun z => pair x y && pair x z && pair y z).map fun z => [x,y,z]
  let rows := List.replicate 3 values
  let required : CountRule Nat := ⟨(· == 0),⟨1,3,by decide⟩⟩
  (List.range 256).all fun table =>
    let accept := fun xs : List Nat => table.testBit (xs.foldl (fun n x => 2*n+x) 0)
    let eligible := picks.filter accept
    intervals.all fun interval =>
      let goal : CountRule Nat := ⟨(· == 1),interval⟩
      let audit := goal.auditCountsWhere pair rows [] accept
      let constrained := goal.auditCountsWhere pair rows [required] accept [one]
      let kept := eligible.filter fun xs => xs.contains 0 && xs.sum != 1
      let pass := fun xs : List Nat => interval.first ≤ xs.sum && xs.sum ≤ interval.last
      audit.pass == eligible.find? pass && audit.fail == eligible.find? (fun xs => !pass xs) &&
        constrained.pass == kept.find? pass && constrained.fail == kept.find? (fun xs => !pass xs)

example : (List.range 16).all checkFinal = true := by native_decide

-- Each slot can contribute a separate count. The empty slot rules out
-- all selections before the suffix can generate 2^32 distinct vectors.
private def sparseRows : List (List Nat) := [] :: (List.range 32).map fun i => [i,32]
private def separate := (List.range 32).map fun i => quota i 1
#guard (countProfiles separate sparseRows).isEmpty
#guard (compatibleCountProfiles separate anyPair sparseRows).isEmpty

-- Different row widths shift the positions of the saved compatibility flags.
private def variableWidth (mask : Nat) :=
  let pair := fun x y => mask.testBit (3*x+y)
  let rows := [[1,0],[0,2,1,0],[1],[2,1,0]]
  let rules := [quota 1 1,quota 2 2]
  let picks := [1,0].flatMap fun a => [0,2,1,0].flatMap fun b =>
    [2,1,0].filterMap fun c =>
      if pair a b && pair a 1 && pair a c && pair b 1 && pair b c && pair 1 c
      then some [a,b,1,c] else none
  let grouped := picks.map fun xs => (rules.map (fun r => xs.countP r.test),xs)
  compatibleCountProfiles rules pair rows == Gamelib.distinctFirstBy Prod.fst grouped

example : (List.range 512).all variableWidth = true := by native_decide

-- Each private item creates a distinct count vector. The upper bounds
-- exclude every private item as soon as its slot enters the selection.
private def choices := (List.range 32).map fun i => [i,32]
private def banned := (List.range 32).map fun i => quota i 0
private def allShared := List.replicate 32 32
private def checkBoth (goal : CountRule Nat) (rules : List (CountRule Nat))
    (pass fail : Option (List Nat)) :=
  let plain := goal.auditCounts choices rules
  let paired := goal.auditCompatibleCounts anyPair choices rules
  plain.pass == pass && plain.fail == fail && paired.pass == pass && paired.fail == fail

#guard checkBoth (quota 32 32) banned (some allShared) none
#guard checkBoth (quota 32 31) banned none (some allShared)
-- A missed shared item puts the minimum out of reach. The other rules
-- admit both options in each row and track their counts independently.
private def loose := (List.range 32).map fun i =>
  (⟨(· == i),⟨0,1,by decide⟩⟩ : CountRule Nat)
#guard checkBoth (quota 32 32) (quota 32 32 :: loose) (some allShared) none
#guard checkBoth (quota 32 32) (quota 32 33 :: loose) none none

end CountAuditTest
