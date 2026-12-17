import Gamelib.Verification.ReplayAudit

namespace GamelibTest.ReplayAudit
open Gamelib

private def game : System Nat Bool Nat where
  initial := 0
  step s jump :=
    if s ≥ 3 then none else some ⟨s + (if jump then 2 else 1),[s]⟩

private def late : ReplayAudit Nat Bool Nat String where
  step _ _ out := if out.state ≥ 3 then some "late" else none
private def early : ReplayAudit Nat Bool Nat Nat where
  step _ _ out := if out.state == 2 then some 2 else none
private def initial : ReplayAudit Nat Bool Nat Nat where
  initial s := some s
  step _ _ _ := none

#guard (late.map String.length).inspect game [false,true,false] == .failed 1 1 true 3 [1] 4
#guard (initial.map Nat.succ).inspect game [] == .opening 0 1
#guard (early.map Nat.succ).inspect {game with initial := 3} [true] == .rejected 0 3 true
#guard (late.map String.length).inspect game [true] == .passed 2

private def keys := [false,true]
#guard (late.combine early).findIssue game keys 0 == .cutoff
#guard (late.combine early).findIssue game keys 2 == .found [true]
#guard (late.combine early).diagnose game [true,false] == some (.inr 2)
#guard (late.combine early).diagnose game [false,true] == some (.inl "late")
#guard (late.combine initial).findIssue game [] 0 == .found []
#guard (late.combine initial).diagnose game [false,true] == some (.inr 0)
#guard (initial.combine initial).diagnose game [] == some (.inl 0)
#guard (early.combine early).diagnose game [true] == some (.inl 2)
#guard ((late.combine early).combine initial).diagnose game [] == some (.inr 0)
#guard (late.combine early).diagnose {game with initial := 3} [true] == none
#guard (late.combine early).findIssue {game with initial := 3} keys 0 == .unreachable

-- Exhaust every pair of predicates on the four possible target states.
private def compare : Bool := Id.run do
  let paths := [[],[false],[true],[false,false],[false,true],[true,false],[true,true],
    [false,false,false],[false,false,true]]
  let check := fun (mask : Nat) => (⟨fun _ => none,fun _ _ (out : Change Nat Nat) =>
    if mask.testBit (out.state-1) then some out.state else none⟩ : ReplayAudit Nat Bool Nat Nat)
  for i in [:16] do
    for j in [:16] do
      let combined := (check i).combine (check j)
      let bad := fun xs => ((check i).diagnose game xs).isSome || ((check j).diagnose game xs).isSome
      for xs in paths do
        if (combined.diagnose game xs).isSome != bad xs then return false
      match combined.findIssue game keys 3,paths.find? bad with
      | .found xs,some ys => if !bad xs || xs.length != ys.length then return false
      | .unreachable,none => pure ()
      | _,_ => return false
  return true

#guard compare

#guard initial.inspect game [true,false] == .opening 0 0
#guard late.inspect game [] == .passed 0
#guard late.inspect game [false,false] == .passed 2
#guard late.inspect game [false,true,false] == .failed 1 1 true 3 [1] "late"
#guard (late.combine early).inspect game [true,false] == .failed 0 0 true 2 [0] (.inr 2)
#guard (early.combine early).inspect game [true] == .failed 0 0 true 2 [0] (.inl 2)
#guard early.inspect game [false,true,false,true] == .rejected 2 3 false
#guard early.inspect game [false,true] == .passed 3
#guard late.inspect {game with initial := 3} [false] == .rejected 0 3 false

-- Compute the first failing or rejected index directly from running totals.
#guard Id.run do
  for mask in [:16] do
    let audit : ReplayAudit Nat Bool Nat Nat :=
      {step := fun _ _ c => if mask.testBit (c.state-1) then some c.state else none}
    for len in [:7] do
      for bits in [:(2^len)] do
        let path := (List.range len).map bits.testBit
        let mut state := 0
        let mut expected : ReplayReport Nat Bool Nat Nat := .passed 0
        for (jump,i) in path.zipIdx do
          if state >= 3 then
            expected := .rejected i state jump
            break
          let next := state + (if jump then 2 else 1)
          if mask.testBit (next-1) then
            expected := .failed i state jump next [state] next
            break
          state := next
          expected := .passed next
        if audit.inspect game path != expected then return false
  return true

private def onlyLate : StopFilter Nat Bool Nat (String ⊕ Nat) :=
  .diagnostic (fun err => err == .inl "late")
private def rejectJump : StopFilter Nat Bool Nat Nat where
  rejected _ a := a

#guard (late.combine early).findStop game onlyLate keys 1 == .cutoff
#guard (late.combine early).findStop game onlyLate keys 2 == .found [false,true]
#guard (late.combine early).findStop game onlyLate [true] 4 == .unreachable
#guard early.findStop game rejectJump keys 3 == .found [false,true,true]
#guard early.findStop game rejectJump keys 2 == .cutoff
#guard early.findStop game rejectJump [false] 4 == .unreachable
#guard initial.findStop game rejectJump keys 0 == .unreachable
#guard initial.findStop game (.diagnostic (· == 0)) [] 0 == .found []
#guard (early.combine early).findStop game (.diagnostic (· == .inr 2)) keys 5 == .unreachable
#guard late.findStop game {failed := fun s _ out _ => s == 2 && out.signals == [2]}
  keys 2 == .found [true,false]

private def trim (xs : List Bool) := (early.inspect game xs).trim xs
#guard trim [false,true,true,false] == [false,true,true]
#guard trim [true,false] == [true]
#guard trim [false,true] == [false,true]
#guard (initial.inspect game keys).trim keys == []

-- Compare search results with all paths through the first possible rejection.
private def paths : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (paths n).flatMap fun xs => [false :: xs,true :: xs]

#guard Id.run do
  let recordings := (List.range 5).flatMap paths
  for mask in [:16] do
    let rule : ReplayAudit Nat Bool Nat Nat :=
      {step := fun _ _ out => if mask.testBit (out.state-1) then some out.state else none}
    for target in [:16] do
      let filter : StopFilter Nat Bool Nat Nat :=
        {failed := fun _ _ _ err => target.testBit (err-1)
         rejected := fun _ jump => target.testBit (if jump then 1 else 0)}
      let selected := fun xs => filter.accepts (rule.inspect game xs)
      let expected := recordings.find? selected
      for limit in [:5] do
        match rule.findStop game filter keys limit,expected with
        | .found xs,some ys =>
          if !selected xs || xs.length != ys.length || xs.length > limit then return false
        | .unreachable,none => pure ()
        | .cutoff,none => if limit == 4 then return false
        | .cutoff,some ys => if ys.length <= limit then return false
        | _,_ => return false
  return true

-- The invalid shortcut reaches the same state as two clean inputs.
private def shortcut : ReplayAudit Nat Bool Nat String where
  step s jump out :=
    if s == 0 && jump then some "shortcut"
    else if s == 2 && out.state == 4 then some "landing"
    else none

#guard shortcut.findStop game (.diagnostic (· == "landing")) [true,false] 2 == .cutoff
#guard shortcut.findStop game (.diagnostic (· == "landing")) [true,false] 3 ==
  .found [false,false,true]
#guard shortcut.findStop game (.diagnostic (· == "landing")) [true] 3 == .unreachable
#guard shortcut.findStop game {rejected := fun s _ => s == 4} keys 5 == .unreachable

private def simultaneous := ReplayAudit.collect [initial,early,early]
#guard simultaneous.timeline game [true,false,true,false] ==
  [.opening 0 [0],.failed 0 0 true 2 [0] [2,2],.rejected 2 3 true]
#guard early.timeline game [false] == []
#guard early.timeline game [false,true,false,true] == [.rejected 2 3 false]
#guard (ReplayAudit.collect ([] : List (ReplayAudit Nat Bool Nat Nat))).timeline game [true] == []

private def allChecks := ReplayAudit.collect [shortcut,late]
private def landing := allChecks.filterMap (fun ds => ds.find? (· == "landing"))
#guard allChecks.timeline game [true,true,true] ==
  [.failed 0 0 true 2 [0] ["shortcut"],.failed 1 2 true 4 [2] ["landing","late"],
   .rejected 2 4 true]
#guard landing.findIssue game [true] 2 == .found [true,true]
#guard landing.inspect game [true,true] == .failed 1 2 true 4 [2] "landing"
#guard (simultaneous.filterMap (fun ds => ds.find? (· == 2))).findIssue game keys 1 ==
  .found [true]

-- Compare all timed reports with a direct scan of each input recording.
#guard Id.run do
  for mask in [:16] do
    let rule : ReplayAudit Nat Bool Nat Nat :=
      {step := fun _ _ out => if mask.testBit (out.state-1) then some out.state else none}
    for len in [:6] do
      for xs in paths len do
        let mut expected : List (ReplayReport Nat Bool Nat Nat) := []
        let mut state := 0
        for (jump,i) in xs.zipIdx do
          if state >= 3 then
            expected := .rejected i state jump :: expected
            break
          let next := state + (if jump then 2 else 1)
          if mask.testBit (next-1) then
            expected := .failed i state jump next [state] next :: expected
          state := next
        if rule.timeline game xs != expected.reverse then return false
  return true

private def mixed : ReplayAudit Nat Bool Nat (List (String ⊕ Nat)) :=
  ReplayAudit.collect [late.filterMap (some ∘ Sum.inl),early.filterMap (some ∘ Sum.inr)]
#guard mixed.timeline game [true,false,true] ==
  [.failed 0 0 true 2 [0] [.inr 2],.failed 1 2 false 3 [2] [.inl "late"],.rejected 2 3 true]
#guard (mixed.filterMap (fun ds => ds.find? (· == .inl "late"))).findIssue game [true] 2 ==
  .found [true,true]
#guard (mixed.filterMap (fun _ => (none : Option Unit))).timeline game [true,false,true] ==
  [.rejected 2 3 true]

private def batches : ReplayAudit Nat Bool Nat (List Nat) :=
  ReplayAudit.ofLists (fun _ => [0,1,1]) fun s _ out =>
    if s == 0 then [] else [0,out.state,1,out.state]
private def pick (n : Nat) : Option Nat := if n == 0 then none else some (10*n)

#guard (batches.filterEach pick).timeline game [false,true,false] ==
  [.opening 0 [10,10],.failed 1 1 true 3 [1] [30,10,30],.rejected 2 3 false]
#guard (batches.filterEach (fun _ => (none : Option Nat))).timeline game [false,true,false] ==
  [.rejected 2 3 false]
#guard (batches.filterEach (fun n => if n == 4 then some n else none)).findIssue game keys 2 ==
  .found [true,true]
#guard (mixed.filterEach (fun d => d.getLeft?)).timeline game [true,false,true] ==
  [.failed 1 2 false 3 [2] ["late"],.rejected 2 3 true]

#guard IssueDelta.between [1,2,1,3,2] [2,4,2,1,5,4] == ⟨[4,5,4],[1,3]⟩
#guard IssueDelta.report [1,2,1] [2,1,1] == none
#guard IssueDelta.report [1,2] [1,1,2] == some ⟨[1],[]⟩
#guard IssueDelta.report [1,1,2] [1,2] == some ⟨[],[1]⟩
#guard IssueDelta.report [1] [2] == some ⟨[2],[1]⟩

private def faults : Nat → List Nat
  | 0 => [1,2,1]
  | 1 => [1,1,2]
  | 2 => [2]
  | _ => [1,2]

#guard (ReplayAudit.changes faults).timeline game [false,false,false,true] ==
  [.failed 1 1 false 2 [1] ⟨[],[1,1]⟩,.failed 2 2 false 3 [2] ⟨[1],[]⟩,.rejected 3 3 true]
#guard (ReplayAudit.regressions faults).timeline game [false,false,false,true] ==
  [.failed 2 2 false 3 [2] [1],.rejected 3 3 true]
#guard (ReplayAudit.regressions faults).findIssue game keys 1 == .cutoff
#guard (ReplayAudit.regressions faults).findIssue game keys 2 == .found [true,false]
#guard (ReplayAudit.regressions faults).findIssue game [] 0 == .unreachable
#guard (ReplayAudit.regressions faults).findIssue {game with initial := 3} keys 0 == .unreachable

-- Compare shortest reports with a direct count test on every accepted edge.
-- The two issue IDs have independent counts from zero through two.
private def compareCounts (mask : Nat) : Bool := Id.run do
  let count := fun s d => mask / 3^(2*s+d) % 3
  let snapshot := fun s => List.replicate (count s 0) false ++ List.replicate (count s 1) true
  let edges : List (Nat × Nat × List Bool) :=
    [(0,1,[false]),(0,2,[true]),(1,2,[false,false]),(1,3,[false,true]),
     (2,3,[true,false]),(2,4,[true,true])]
  let expected := fun (test : Nat → Nat → Bool) =>
    match edges.find? (fun (s,t,_) => [0,1].any fun d => test (count s d) (count t d)) with
    | some (_,_,path) => RouteResult.found path
    | none => .unreachable
  return (ReplayAudit.changes snapshot).findIssue game keys 3 == expected (· != ·) &&
    (ReplayAudit.regressions snapshot).findIssue game keys 3 == expected (· < ·)

example : (List.range (3^10)).all compareCounts = true := by native_decide

private def locations : Nat → List (String × String)
  | 0 => [("icon","left"),("label","top")]
  | 1 => [("label","bottom"),("icon","right")]
  | 2 => [("icon","right"),("icon","bag")]
  | _ => []

#guard IssueDelta.betweenBy Prod.fst (locations 1) (locations 2) ==
  ⟨[("icon","bag")],[("label","bottom")]⟩
#guard (ReplayAudit.changesBy Prod.fst locations).timeline game [false,false,false,true] ==
  [.failed 1 1 false 2 [1] ⟨[("icon","bag")],[("label","bottom")]⟩,
   .failed 2 2 false 3 [2] ⟨[],[("icon","right"),("icon","bag")]⟩,.rejected 3 3 true]
#guard (ReplayAudit.regressionsBy Prod.fst locations).inspect game [false,false] ==
  .failed 1 1 false 2 [1] [("icon","bag")]
#guard (ReplayAudit.regressionsBy Prod.fst locations).findIssue game keys 1 == .found [true]
#guard (ReplayAudit.changesBy Prod.fst locations).findIssue game [false] 1 == .cutoff
#guard (ReplayAudit.regressionsBy Prod.fst locations).findIssue game [false] 2 ==
  .found [false,false]
#guard (ReplayAudit.regressionsBy Prod.fst locations).findIssue game [] 0 == .unreachable

-- Compare retained records with an independent occurrence index per key.
private def compareKeyed (mask : Nat) : Bool :=
  let rows := fun offset => (List.range 6).map fun i => (mask.testBit (i+offset),i+offset)
  let before := rows 0
  let after := rows 6
  let keep := fun (xs ys : List (Bool × Nat)) => xs.filter fun r =>
    (ys.map Prod.fst).count r.1 ≤ ((xs.takeWhile (· != r)).map Prod.fst).count r.1
  let expected : IssueDelta (Bool × Nat) := ⟨keep after before,keep before after⟩
  IssueDelta.betweenBy Prod.fst before after == expected &&
    IssueDelta.indexedBy Prod.fst before after == expected &&
    IssueDelta.addedBy Prod.fst before after == expected.added &&
    IssueDelta.indexedAddedBy Prod.fst before after == expected.added

example : (List.range 4096).all compareKeyed = true := by native_decide

#guard IssueDelta.indexedAddedBy id [1,1] [1] == []
#guard IssueDelta.addedBy id [] [3,3,2] == [3,3,2]
#guard (IssueDelta.mk [1] []).toOption == some ⟨[1],[]⟩
#guard (IssueDelta.mk [] [1]).toOption == some ⟨[],[1]⟩
#guard (IssueDelta.mk (D := Nat) [] []).toOption == none

-- Diagnostic records themselves need no equality instance.
private def details (s : Nat) : List (Nat × (Nat → Nat)) :=
  [(s % 2,fun n => s+n)]
#guard ((ReplayAudit.regressionsBy Prod.fst details).diagnose game [false]).map
  (fun ds => ds.map fun d => d.2 7) == some [8]

-- Distinct keys deliberately share one hash bucket.
private structure Collision where
  id : Nat
  deriving DecidableEq
private instance : Hashable Collision where
  hash _ := 0
private def collision (r : Nat × Nat) : Collision := ⟨r.1⟩

#guard IssueDelta.indexedBy collision [(0,1),(1,2),(0,3),(2,4)] [(1,6),(0,7),(1,8),(3,9)] ==
  ⟨[(1,8),(3,9)],[(0,3),(2,4)]⟩
#guard IssueDelta.indexedBy id ([] : List Nat) [] == ⟨[],[]⟩
#guard IssueDelta.indexedBy id [] [2,2,1] == ⟨[2,2,1],[]⟩
#guard IssueDelta.indexedBy id [3,3,4] [] == ⟨[],[3,3,4]⟩
#guard (ReplayAudit.indexedChangesBy Prod.fst locations).timeline game [false,false,true,false] ==
  (ReplayAudit.changesBy Prod.fst locations).timeline game [false,false,true,false]
#guard (ReplayAudit.indexedRegressionsBy Prod.fst locations).findIssue game keys 1 == .found [true]
#guard ((ReplayAudit.indexedRegressionsBy Prod.fst details).diagnose game [false]).map
  (fun ds => ds.map fun d => d.2 7) == some [8]

private def largeComparison : Bool :=
  let xs := List.range 100000
  let before := (xs.map fun n => (n,0)) ++ [(10,1),(10,2)]
  let after := (xs.reverse.map fun n => (n,3)) ++ [(10,4),(12,5),(10,6),(12,7)]
  let repeated := xs.map fun n => (n%2,n)
  IssueDelta.indexedBy Prod.fst before after == ⟨[(12,5),(12,7)],[]⟩ &&
    IssueDelta.indexedBy Prod.fst (repeated.drop 2) repeated ==
      ⟨[(0,99998),(1,99999)],[]⟩

example : largeComparison = true := by native_decide

private def repeatedKeys : Bool :=
  let before := List.replicate 50000 (0 : Nat)
  let after := List.replicate 50000 (1 : Nat)
  let first := List.replicate 50000 (0,0)
  let second := List.replicate 50000 (1,0)
  let src := first ++ second ++ [(0,1)]
  let dst := second ++ first ++ [(1,2),(1,3)]
  IssueDelta.between before after == ⟨after,before⟩ &&
    IssueDelta.betweenBy Prod.fst src dst == ⟨[(1,2),(1,3)],[(0,1)]⟩ &&
    IssueDelta.addedBy Prod.fst src dst == [(1,2),(1,3)]

#guard repeatedKeys

private def longRecording : Bool :=
  let counter : System Nat Bool Nat :=
    ⟨0,fun n a => if a then some ⟨n+1,[n]⟩ else none⟩
  let check : ReplayAudit Nat Bool Nat Nat :=
    { step := fun n _ _ => if n ≥ 99999 then some n else none }
  let accepted := List.replicate 100000 true
  let path := accepted ++ [false,true]
  let first := ReplayReport.failed 99999 99999 true 100000 [99999] 99999
  check.inspect counter path == first &&
    check.diagnose counter path == some 99999 &&
    check.timeline counter path == [first,.rejected 100000 100000 false] &&
    first.trim path == accepted

#guard longRecording

end GamelibTest.ReplayAudit
