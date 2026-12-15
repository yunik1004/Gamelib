import Gamelib.Presentation.Attribution
import Gamelib.Presentation.Feedback

namespace GamelibTest.CuePlan
open Gamelib

private def sound : CueRule Nat Bool Nat :=
  ⟨⟨100,7⟩,true,[0,1],⟨0,5,by decide⟩,⟨1,1,by decide⟩⟩
private def flash := {sound with channel := false,variants := [2]}
private def plan : Gamelib.CuePlan Nat Bool Nat :=
  ⟨⟨[(0,[true]),(1,[true]),(2,[false])]⟩,[sound,flash]⟩
private def good : Timeline Nat (Cue Nat Bool Nat) := [⟨100,7,true,1⟩,⟨105,7,false,2⟩]
private def extra := good ++ [⟨106,7,true,1⟩]
#guard sound.satisfied extra && flash.satisfied extra
#guard plan.accepts 105 good
#guard plan.issues 105 good == []
#guard !plan.accepts 106 extra
#guard plan.issues 106 extra == [.unexpected 2]
#guard plan.issues 104 good == [.unfinished 0 105,.unfinished 1 105,.future 1]
#guard plan.issues 105 good.tail == [.count 0 0]
#guard plan.issues 105 (good ++ good) == [.count 0 2,.count 1 2]
#guard plan.issues 105 (good ++ [⟨100,7,true,2⟩]) == [.binding 2 .wrongChannel,.unexpected 2]
private def bad := {plan with rules := [{sound with variants := [1,4]},flash]}
#guard bad.issues 105 good == [.variant 0 4 .missing]
#guard !bad.accepts 105 good
#guard ({plan with rules := [{sound with variants := []}]}).issues 105 [] ==
  [.noVariants 0,.count 0 0]

private def twice := {plan with rules := [sound,sound]}
private def single := good.take 1
#guard twice.accepts 105 single
#guard match twice.assign 105 single with
  | .ok (.shortage [0,1]) => true
  | _ => false
#guard match twice.assign 105 (single ++ single) with
  | .ok (.assigned [0,1]) => true
  | _ => false
#guard match twice.assign 105 (single ++ single ++ single) with
  | .ok (.overload [0,1]) => true
  | _ => false

private def overlapping := {plan with rules := [sound,{sound with trigger := ⟨102,7⟩}]}
private def reversed : Timeline Nat (Cue Nat Bool Nat) := [⟨103,7,true,1⟩,⟨101,7,true,0⟩]
#guard match overlapping.assign 107 reversed with
  | .ok (.assigned [1,0]) => true
  | _ => false
#guard match overlapping.assign 106 reversed with
  | .error [.unfinished 1 107] => true
  | _ => false
#guard match bad.assign 105 good with
  | .error [.variant 0 4 .missing] => true
  | _ => false
#guard match plan.assign 106 extra with
  | .error [.unexpected 2] => true
  | _ => false

private def forbidden := {sound with count := ⟨0,0,by decide⟩,variants := [1]}
#guard match ({plan with rules := [sound,forbidden]}).assign 105 single with
  | .error [.count 1 1] => true
  | _ => false

private def together := CuePlan.Offset.group [1,0,1,0]
#guard (together 5).length == 1
#guard (CuePlan.Offset.group [0,0] 1).isEmpty
#guard (CuePlan.Offset.group [] 0).isEmpty
#guard plan.synchronize 105 good (together 5) == .assigned [0,1]
#guard plan.synchronize 105 good.reverse (together 4) == .impossible
#guard plan.synchronize 105 good (CuePlan.Offset.group [1,2] 5) == .invalidOffset 0
#guard plan.minimumSlack 105 good (together 0) == some 5

-- Compare every pair against the difference between the first and last start.
private def checkGroup (a b c ticks : Nat) :=
  let cues := [(0,a),(1,b),(2,c)]
  let offsets := CuePlan.Offset.group [2,0,1,2] ticks
  let pass := cues.all fun (i,t) => cues.all fun (j,u) =>
    offsets.all fun o => o.allows i j t u
  pass == decide (max a (max b c) ≤ min a (min b c) + ticks)

example : (List.range 6).all (fun a => (List.range 6).all fun b =>
    (List.range 6).all fun c => (List.range 6).all (checkGroup a b c)) = true := by
  native_decide

-- Two occurrences can share a trigger tick. Keep their responses independent.
private def repeated := {plan with rules := [sound,{sound with trigger := ⟨100,8⟩},
  flash,{flash with trigger := ⟨100,8⟩}]}
private def byId := repeated.groupOffsets (fun r => some r.trigger.event)
private def responses : Timeline Nat (Cue Nat Bool Nat) :=
  [⟨100,7,true,0⟩,⟨101,7,false,2⟩,⟨104,8,false,2⟩,⟨105,8,true,1⟩]
#guard ((byId 1).map fun o => (o.source,o.target)) == [(0,2),(1,3)]
#guard repeated.synchronize 105 responses (byId 1) == .assigned [0,2,3,1]
#guard repeated.synchronize 105 responses (byId 0) == .impossible
#guard repeated.synchronize 105 responses (CuePlan.Offset.group [0,1,2,3] 1) == .impossible
#guard repeated.minimumSlack 105 responses (byId 0) == some 1
private def firstOnly := repeated.groupOffsets
  (fun r => if r.trigger.event == 7 then some () else none) 1
#guard firstOnly.length == 1
#guard repeated.synchronize 105 (responses.take 2) firstOnly == .impossible
#guard (repeated.groupOffsets (fun _ => none : _ → Option Unit) 1).isEmpty

private def afterSound (first last : Int) (h : first ≤ last) :=
  repeated.triggerOffsets fun source target =>
    if source && !target then some ⟨first,last,h⟩ else none

#guard ((afterSound 0 1 (by decide)).map fun o => (o.source,o.target)) == [(0,2),(1,3)]
#guard repeated.synchronize 105 responses (afterSound 0 1 (by decide)) == .impossible
#guard repeated.explainSync 105 responses (afterSound 0 1 (by decide)) == .conflict [1]
#guard repeated.synchronize 105 responses.reverse (afterSound (-1) 1 (by decide)) ==
  .assigned [1,3,2,0]
#guard (plan.offsetsBy (fun _ _ => none)).isEmpty
#guard (plan.offsetsBy (fun _ _ => some ⟨1,5,by decide⟩)).length == 2
#guard plan.synchronize 105 good (plan.offsetsBy (fun _ _ => some ⟨1,5,by decide⟩)) ==
  .impossible

-- Both directions apply. The reverse bound tightens the maximum lag to one.
private def bothDirections := repeated.triggerOffsets fun source target =>
  if source && !target then some ⟨-2,3,by decide⟩
  else if !source && target then some ⟨-1,4,by decide⟩
  else none

private def checkDirected (a b ta tb : Nat) :=
  let pass := bothDirections.all fun o => o.allows a b ta tb
  let expected := if a == b || a % 2 != b % 2 then true
    else if a < b then decide (ta ≤ tb + 2 ∧ tb ≤ ta + 1)
    else decide (tb ≤ ta + 2 ∧ ta ≤ tb + 1)
  pass == expected

example : (List.range 4).all (fun a => (List.range 4).all fun b =>
    (List.range 6).all fun ta => (List.range 6).all (checkDirected a b ta)) = true := by
  native_decide

private def lag (ticks : Int) : Gamelib.CuePlan.Offset := ⟨0,1,⟨ticks,ticks,by omega⟩⟩
#guard plan.synchronize 105 good [lag 5] == .assigned [0,1]
#guard plan.synchronize 105 good.reverse [lag 5] == .assigned [1,0]
#guard plan.synchronize 105 good [lag 4] == .impossible
#guard plan.synchronize 105 good [lag (-5)] == .impossible
#guard plan.synchronize 105 good [lag 5,lag 4] == .impossible
#guard plan.synchronize 105 good [lag 5,{lag 0 with target := 0}] == .invalidOffset 1
#guard plan.synchronize 105 good [{lag 0 with source := 2}] == .invalidOffset 0
#guard plan.synchronize 104 good [lag 5] == .issues [.unfinished 0 105,.unfinished 1 105,.future 1]
#guard twice.synchronize 105 single [lag 0] == .impossible
#guard twice.synchronize 105 (single ++ single) [lag 0] == .assigned [0,1]
-- A valid capacity assignment may require swapping owners to meet the time constraint.
#guard twice.synchronize 105 reversed [] == .assigned [0,1]
#guard twice.synchronize 105 reversed [lag 2] == .assigned [1,0]
#guard twice.synchronize 105 reversed [lag (-2)] == .assigned [0,1]
private def multi := {plan with rules := [{sound with count := ⟨2,2,by decide⟩},flash]}
#guard multi.synchronize 105 (good ++ single) [lag 5] == .assigned [0,1,0]
#guard multi.synchronize 105 (good ++ [⟨101,7,true,1⟩]) [lag 5] == .impossible
private def optional := {plan with rules := [sound,{flash with count := ⟨0,1,by decide⟩}]}
#guard optional.synchronize 105 single [lag 5] == .assigned [0]

#guard plan.explainSync 105 good [lag 5] == .assigned [0,1]
#guard plan.explainSync 105 good [lag 5,lag 4] == .conflict [1]
#guard twice.explainSync 105 reversed [lag 2,lag (-2)] == .conflict [0,1]
#guard twice.explainSync 105 reversed [lag 2,lag 2,lag (-2)] == .conflict [1,2]
#guard twice.explainSync 105 single [lag 0] == .shortage [0,1]
#guard twice.explainSync 105 (single ++ single ++ single) [] == .overload [0,1]
#guard twice.explainSync 105 single [{lag 0 with target := 2}] == .invalidOffset 0
#guard bad.explainSync 105 good [] == .issues [.variant 0 4 .missing]

-- Three identical rules can own three distinct ticks in any of six orders.
private def triple := {plan with rules := [sound,sound,sound]}
private def ticks : Timeline Nat (Cue Nat Bool Nat) :=
  [⟨100,7,true,1⟩,⟨101,7,true,1⟩,⟨102,7,true,1⟩]
private def ordering : List Gamelib.CuePlan.Offset :=
  [⟨0,1,⟨1,2,by decide⟩⟩,⟨1,2,⟨1,2,by decide⟩⟩,⟨2,0,⟨1,2,by decide⟩⟩,
   ⟨0,2,⟨-1,1,by decide⟩⟩,lag 1,lag (-2),⟨1,2,⟨-2,-1,by decide⟩⟩,lag 0]
#guard triple.explainSync 105 ticks (ordering.take 3) == .conflict [0,1,2]

#guard (repeated.conflictWitness? responses (afterSound 0 1 (by decide)) [1] 1).any fun w =>
  w.source.trigger.event == 8 && w.source.channel && !w.target.channel &&
    w.adjustment.early == 1 && w.adjustment.late == 0
#guard (triple.conflictWitness? ticks ordering [0,1,2] 3).isNone
#guard (triple.conflictWitness? ticks ordering [0,99] 0).isNone
#guard (plan.conflictWitness? good [{lag 0 with source := 1}] [0] 0).isNone

private def orders : List (List Nat) :=
  [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

private def explainAgrees (mask : Nat) : Bool :=
  let offsets := ordering.zipIdx.filterMap fun (o,i) => if mask.testBit i then some o else none
  let all := List.range offsets.length
  let accepts := fun (indices owners : List Nat) => indices.all fun i =>
    offsets[i]?.any fun o =>
      let delta := (owners.idxOf o.target : Int) - (owners.idxOf o.source : Int)
      decide (o.lag.contains delta)
  let feasible := fun indices => orders.any (accepts indices)
  match triple.explainSync 105 ticks offsets with
  | .assigned xs => orders.contains xs && accepts all xs
  | .conflict core =>
    !feasible all && !core.isEmpty && !feasible core && core.all fun i =>
      all.contains i && feasible (core.erase i) &&
        (triple.conflictWitness? ticks offsets core i).any fun w =>
          let check := fun os =>
            (triple.matching ticks).acceptsPairs (Gamelib.CuePlan.offsetCheck ticks os) w.owners
          let adjust := fun e l => check (w.adjustment.offset.extend e l :: w.remaining)
          let e := w.adjustment.early
          let l := w.adjustment.late
          w.repaired.length == core.length && check w.repaired &&
          (e == 0 || !adjust (e-1) l) && (l == 0 || !adjust e (l-1)) &&
          orders.contains w.owners && accepts (core.erase i) w.owners &&
          !accepts [i] w.owners && w.adjustment.early + w.adjustment.late > 0
  | _ => false

example : ((List.range 256).all explainAgrees) = true := by native_decide

#guard plan.minimumSlack 105 good [lag 5] == some 0
#guard plan.minimumSlack 105 good [lag 4,lag (-3)] == some 8
#guard plan.minimumSlack 105 good.reverse [lag (-5)] == some 10
#guard plan.minimumSlack 105 good [lag (-1000000000000)] == some 1000000000005
#guard plan.minimumSlack 104 good [lag 0] == none
#guard plan.minimumSlack 105 good [{lag 0 with source := 1}] == none
#guard twice.minimumSlack 105 single [] == none
#guard twice.minimumSlack 105 reversed [lag 3] == some 1
#guard twice.minimumSlack 105 reversed [lag 2,lag (-2)] == some 4
#guard multi.minimumSlack 105 (good ++ [⟨101,7,true,1⟩]) [lag 5] == some 1
#guard optional.minimumSlack 105 single [lag 999] == some 0

-- Compare the binary search with direct signed distances for every assignment.
private def slackAgrees (mask : Nat) : Bool :=
  let offsets := ordering.zipIdx.filterMap fun (o,i) => if mask.testBit i then some o else none
  let needed := fun (combine : Nat → Nat → Nat) (owners : List Nat) =>
    offsets.foldl (fun worst o =>
      let delta := (owners.idxOf o.target : Int) - (owners.idxOf o.source : Int)
      combine worst (max (o.lag.first - delta).toNat (delta - o.lag.last).toNat)) 0
  let total := needed Nat.add
  let needed := needed max
  let best := (orders.map needed).min?
  let sumOK := (triple.minimumTotalSlack 105 ticks offsets).any fun (n,owners) =>
    (orders.map total).min? == some n && orders.contains owners && total owners == n
  let priced := fun (owners : List Nat) => offsets.foldl (fun n o =>
    let delta := (owners.idxOf o.target : Int) - (owners.idxOf o.source : Int)
    n + (o.lag.first - delta).toNat + 5 * (delta - o.lag.last).toNat) 0
  let priceOK := (triple.minimumSlackCost (fun _ => {late := .linear 5}) 105 ticks offsets).any
    fun (n,owners) => (orders.map priced).min? == some n && orders.contains owners &&
      priced owners == n
  let tieOK := (triple.repairAtMinimumSlack? (fun _ => {late := .linear 5}) 105 ticks offsets).any
    fun (n,r) =>
      let tied := orders.filter fun xs => needed xs == n
      best == some n && tied.contains r.owners &&
        (tied.map priced).min? == some r.total && priced r.owners == r.total
  sumOK && priceOK && tieOK &&
  (triple.assignAtMinimumSlack 105 ticks offsets).any fun (n,owners) =>
    best == some n && orders.contains owners && needed owners == n

example : ((List.range 256).all slackAgrees) = true := by native_decide

private abbrev Budget := Gamelib.CuePlan.OffsetBudget
private def lateOnly : Budget := {offset := lag 3,late := 2}
private def earlyOnly : Budget := {offset := lag 7,early := 2}

#guard plan.assignAtMinimumSlackWithin 105 good.reverse [lateOnly,earlyOnly] == some (2,[1,0])
#guard plan.assignAtMinimumSlackWithin 105 good [{lateOnly with late := 1}] == none
#guard plan.assignAtMinimumSlack 104 good [] == none
#guard plan.assignAtMinimumSlack 105 good [{lag 5 with target := 0}] == none
#guard optional.assignAtMinimumSlack 105 single [lag 999] == some (0,[0])
#guard multi.assignAtMinimumSlack 105 (good ++ [⟨101,7,true,1⟩]) [lag 5] == some (1,[0,1,0])

#guard plan.minimumSlackWithin 105 good [lateOnly,earlyOnly] == some 2
#guard plan.minimumSlackWithin 105 good [{lateOnly with late := 1}] == none
#guard plan.minimumSlackWithin 105 good [{earlyOnly with early := 0,late := 20}] == none
#guard plan.minimumSlackWithin 105 good.reverse [{offset := lag 5}] == some 0
#guard plan.minimumSlackWithin 105 good [{offset := lag 4}] == none
#guard plan.minimumSlackWithin 105 good [] == some 0
#guard plan.minimumSlackWithin 104 good [] == none
#guard plan.minimumSlackWithin 105 good [{offset := {lag 5 with target := 0}}] == none
#guard twice.minimumSlackWithin 105 single [lateOnly] == none
#guard twice.minimumSlackWithin 105 reversed [lateOnly,{offset := lag (-2)}] == none
#guard twice.minimumSlackWithin 105 reversed [earlyOnly,{offset := lag 2}] == none
#guard twice.minimumSlackWithin 105 reversed [{offset := lag 1,late := 3}] == some 1
#guard multi.minimumSlackWithin 105 (good ++ [⟨101,7,true,1⟩]) [{offset := lag 5,early := 1}] ==
  some 1

private def expensiveDelay (_ : Gamelib.CuePlan.Offset) : Gamelib.CuePlan.SlackPrice :=
  { late := .linear 5 }

#guard twice.minimumTotalSlack 105 reversed [lag 1] == some (1,[1,0])
#guard twice.minimumSlackCost expensiveDelay 105 reversed [lag 1] == some (3,[0,1])
#guard (twice.repairAtMinimumSlack? expensiveDelay 105 reversed [lag 1]).any fun (n,r) =>
  n == 1 && r.total == 5 && r.owners == [1,0]
#guard (twice.repairAtMinimumSlackWithin? expensiveDelay 105 reversed [⟨lag 1,3,0⟩]).any
  fun (n,r) => n == 3 && r.total == 3 && r.owners == [0,1]
#guard (plan.repairAtMinimumSlack? expensiveDelay 104 good []).isNone
#guard (plan.repairAtMinimumSlackWithin? expensiveDelay 105 good []).any
  fun (n,r) => n == 0 && r.total == 0 && r.changes.isEmpty
#guard twice.minimumSlackCostWithin expensiveDelay 105 reversed [⟨lag 1,2,1⟩] ==
  some (5,[1,0])
#guard twice.minimumSlackCostWithin expensiveDelay 105 reversed [⟨lag 1,2,0⟩] == none
#guard plan.minimumSlackCost expensiveDelay 104 good [] == none
#guard plan.minimumSlackCost expensiveDelay 105 good [{lag 5 with target := 0}] == none

#guard (twice.repairSlack? expensiveDelay 105 reversed [lag 1]).any fun r =>
  r.total == 3 && r.owners == [0,1] &&
    (r.changes.map fun row => (row.change.early,row.change.late,row.earlyCost,row.lateCost)) ==
      [(3,0,3,0)]
#guard (twice.repairSlackWithin? expensiveDelay 105 reversed [⟨lag 1,2,0⟩]).isNone
#guard (plan.repairSlack? expensiveDelay 105 good [lag 4,lag 5,lag 4]).any fun r =>
  r.total == 10 && (r.changes.map (·.lateCost)) == [5,0,5] &&
    plan.synchronize 105 good r.repaired == .assigned [0,1]
#guard (plan.repairSlack? expensiveDelay 104 good []).isNone
#guard (plan.repairSlack? expensiveDelay 105 good []).any fun r =>
  r.total == 0 && r.changes.isEmpty && r.owners == [0,1]

private def price (o : Gamelib.CuePlan.Offset) : Gamelib.CuePlan.SlackPrice :=
  ⟨.fixed (o.source+1),.blocks 2 (o.target+2)⟩

-- Compute separate endpoint deficits for all six assignments without widening any interval.
private def withinAgrees (mask pattern : Nat) : Bool :=
  let bs : List Budget := ordering.zipIdx.filterMap fun (o,i) =>
    if mask.testBit i then some ⟨o,(pattern+i)%4,(pattern/4+2*i)%4⟩ else none
  let required := fun (combine : Nat → Nat → Nat) (owners : List Nat) => bs.foldl (fun best b => do
    let n ← best
    let delta := (owners.idxOf b.offset.target : Int) - (owners.idxOf b.offset.source : Int)
    let early := (b.offset.lag.first - delta).toNat
    let late := (delta - b.offset.lag.last).toNat
    if early > b.early || late > b.late then none else some (combine n (max early late))) (some 0)
  let total := required Nat.add
  let sumOK := match triple.minimumTotalSlackWithin 105 ticks bs with
    | none => (orders.filterMap total).isEmpty
    | some (n,owners) =>
      (orders.filterMap total).min? == some n && orders.contains owners && total owners == some n
  let priced := fun (owners : List Nat) => bs.foldl (fun best b => do
    let n ← best
    let o := b.offset
    let delta := (owners.idxOf o.target : Int) - (owners.idxOf o.source : Int)
    let early := (o.lag.first - delta).toNat
    let late := (delta - o.lag.last).toNat
    if early > b.early || late > b.late then none
    else some (n + (if early == 0 then 0 else o.source+1) + (late+1)/2*(o.target+2))) (some 0)
  let priceOK := match triple.repairSlackWithin? price 105 ticks bs with
    | none => (orders.filterMap priced).isEmpty
    | some r =>
      (orders.filterMap priced).min? == some r.total && orders.contains r.owners &&
        priced r.owners == some r.total &&
        (triple.matching ticks).acceptsPairs (Gamelib.CuePlan.offsetCheck ticks r.repaired) r.owners &&
        r.changes.length == bs.length && (r.changes.zip bs).all fun (row,b) =>
          row.change.early ≤ b.early && row.change.late ≤ b.late &&
          row.earlyCost == (if row.change.early == 0 then 0 else b.offset.source+1) &&
          row.lateCost == (row.change.late+1)/2*(b.offset.target+2)
  let required := required max
  let best := (orders.filterMap required).min?
  let tieOK := match triple.repairAtMinimumSlackWithin? price 105 ticks bs with
    | none => best.isNone
    | some (n,r) =>
      let tied := orders.filter fun xs => required xs == some n
      best == some n && tied.contains r.owners &&
        (tied.filterMap priced).min? == some r.total && priced r.owners == some r.total
  sumOK && priceOK && tieOK &&
  match triple.assignAtMinimumSlackWithin 105 ticks bs with
  | none => best.isNone
  | some (n,owners) => best == some n && orders.contains owners && required owners == some n

example : ((List.range 256).all fun mask => (List.range 16).all (withinAgrees mask)) = true := by
  native_decide

-- A cycle can spread the error over two edges or concentrate it on one.
#guard triple.minimumSlack 105 ticks (ordering.take 3) == some 2
#guard triple.minimumTotalSlack 105 ticks (ordering.take 3) == some (3,[0,1,2])
#guard (triple.minimumTotalSlackWithin 105 ticks
    ((ordering.take 3).map fun o => ⟨o,2,2⟩)).map Prod.fst == some 4
#guard plan.minimumTotalSlack 104 good [] == none
#guard plan.minimumTotalSlack 105 good [{lag 5 with target := 0}] == none
#guard plan.minimumTotalSlack 105 good [lag 4,lag 4] == some (2,[0,1])
#guard optional.minimumTotalSlack 105 single [lag 999] == some (0,[0])
#guard multi.minimumTotalSlack 105 (good ++ [⟨101,7,true,1⟩]) [lag 5] == some (1,[0,1,0])

private def changes (offset : Gamelib.CuePlan.Offset) (times owners : List Nat) :=
  let trace : Timeline Nat (Cue Nat Bool Nat) := times.map fun t => ⟨t,7,true,1⟩
  let b := offset.required trace owners
  (b.early,b.late)

#guard changes (lag 2) [10,1,8,4] [0,0,1,1] == (8,5)
#guard changes (lag (-2)) [10,1,8,4] [0,0,1,1] == (4,9)
#guard changes (lag 5) [10,1] [0,0] == (0,0)
#guard changes (lag 5) [10,1] [1,1] == (0,0)

-- Compare the extrema with every source-target pair, including repeated times.
private def changesAgree (code mask : Nat) : Bool :=
  let times := (List.range 4).map fun i => code / 3^i % 3
  let owners := (List.range 4).map fun i => if mask.testBit i then 1 else 0
  let pairs := times.zip owners
  let deltas := pairs.flatMap fun (x,a) => pairs.filterMap fun (y,b) =>
    if a == 0 && b == 1 then some ((y : Int) - x) else none
  [lag (-2),lag 0,lag 2,⟨0,1,⟨-1,1,by decide⟩⟩].all fun o =>
    let early := deltas.foldl (fun n d => max n (o.lag.first - d).toNat) 0
    let late := deltas.foldl (fun n d => max n (d - o.lag.last).toNat) 0
    changes o times owners == (early,late)

example : ((List.range 81).all fun code => (List.range 16).all (changesAgree code)) = true := by
  native_decide

-- The first two cues force one tick of slack. The remaining 48 cues can each
-- belong to either of two unrelated rules, so no suffix can improve that cost.
private def flexible := {sound with variants := [1], count := ⟨0,48,by decide⟩}
private def crowded := {plan with rules :=
  [{sound with variants := [0]},flash,flexible,flexible]}
private def crowdedTrace : Timeline Nat (Cue Nat Bool Nat) :=
  [⟨100,7,true,0⟩,⟨101,7,false,2⟩] ++ List.replicate 48 ⟨102,7,true,1⟩

#guard crowded.minimumTotalSlack 105 crowdedTrace [lag 2] ==
  some (1,[0,1] ++ List.replicate 48 2)
#guard crowded.minimumTotalSlackWithin 105 crowdedTrace [{offset := lag 2,early := 1}] ==
  some (1,[0,1] ++ List.replicate 48 2)

end GamelibTest.CuePlan
