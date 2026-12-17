import Gamelib.Space.Navigation
import Gamelib.Space.Reverse
import Gamelib.Space.Route
import Gamelib.Verification.Allocation
import Gamelib.Verification.Flow
import Gamelib.Verification.FlowRepair
import Gamelib.Verification.FlowRepair.Indexed
import Gamelib.Verification.FlowRoute
import Gamelib.Verification.FlowRoute.Audit
import Gamelib.Verification.FlowRoute.Indexed

namespace GamelibTest.Navigation
open Gamelib

private def nodes := [0, 1, 2]
private def graph (mask : Nat) : Network Nat :=
  ⟨fun u => nodes.filter fun v => mask.testBit (3 * u + v)⟩

-- Enumerate walks without pruning or sharing the implementation's visited set.
private def walks (net : Network Nat) (src : Nat) : Nat → List Nat
  | 0 => [src]
  | n+1 => (walks net src n).flatMap net.neighbors

private def agreesWithWalks (net : Network Nat) (src limit : Nat) : Bool :=
  let expected := fun dst => (List.range (limit + 1)).find? fun n =>
    (walks net src n).contains dst
  let targets := [2, 1, 0, 1]
  let missed := targets.filter (fun dst => (expected dst).isNone)
  nodes.all (fun dst =>
    let answer := expected dst
    net.distance src dst limit == answer && net.distanceIndexed src dst limit == answer) &&
    net.unreachable src targets limit == missed && net.unreachableIndexed src targets limit == missed

-- All directed graphs on three nodes, including self-loops.
example : (List.range 512).all (fun mask =>
    nodes.all fun src => (List.range 4).all (agreesWithWalks (graph mask) src)) = true := by
  native_decide

private def checkReverse (net : Network Nat) (mask : Nat) :=
  let sources := [2,1,2,0,1]
  let goals := nodes.filter (mask.testBit ·)
  let reaches := fun src => nodes.any fun n => (walks net src n).any goals.contains
  net.cannotReach sources goals == sources.filter (!reaches ·)

example : (List.range 512).all (fun mask =>
    (List.range 8).all (checkReverse (graph mask))) = true := by native_decide

#guard (graph 511).cannotReach [] [1] == []
#guard (graph 511).cannotReach [2,0,1,2] [3,3] == [2,0,1,2]

-- Enumerate exact-length walks in neighbor order, including revisits.
private def routesOfLength (net : Network Nat) (src : Nat) : Nat → List (List Nat × Nat)
  | 0 => [([],src)]
  | n+1 => (net.neighbors src).flatMap fun next =>
    (routesOfLength net next n).map fun (steps,last) => (next :: steps,last)

private def checkRoutes (net : Network Nat) (src limit : Nat) : Bool :=
  let candidates := (List.range (limit+1)).flatMap (routesOfLength net src)
  (List.range 8).all fun mask =>
    let target := fun n => mask.testBit n
    let expected := candidates.find? fun row => target row.2
    let actual := net.route src target limit
    actual == expected.map Prod.fst && actual.bind (net.follow src) == expected.map Prod.snd

example : (List.range 512).all (fun mask =>
    nodes.all fun src => (List.range 3).all (checkRoutes (graph mask) src)) = true := by
  native_decide

private def diamond : Network Nat := ⟨fun n => match n with
  | 0 => [0,2,2,1]
  | 1 | 2 => [0,3]
  | _ => []⟩

#guard diamond.route 0 (· == 0) 0 == some []
#guard diamond.route 0 (· == 3) 1 == none
#guard diamond.route 0 (· == 3) 2 == some [2,3]
#guard diamond.route 0 (fun n => n == 1 || n == 2) 2 == some [2]
#guard diamond.route 0 (fun _ => false) 10 == none
#guard diamond.follow 0 [] == some 0
#guard diamond.follow 0 [2,0,0,1,3] == some 3
#guard diamond.follow 0 [2,1,3] == none

-- Check adjacent pairs against the graph mask, independent of replay.
private def checkReplay (mask src : Nat) (steps : List Nat) : Bool :=
  let edges := (src :: steps).zip steps
  let blocked := edges.zipIdx.find? fun ((a,b),_) => !mask.testBit (3*a + b)
  match (graph mask).followChecked src steps, blocked with
  | .ok dst, none => dst == steps.getLast?.getD src
  | .error e, some ((a,b),i) => e.index == i && e.source == a && e.destination == b
  | _, _ => false

example : (List.range 512).all (fun mask => nodes.all fun src =>
    (List.range 4).all fun n => (List.range (3^n)).all fun code =>
      checkReplay mask src ((List.range n).map fun i => code / 3^i % 3)) = true := by
  native_decide

-- Resume from the last valid node, ignoring the second invalid edge.
#guard match diamond.followChecked 0 [0,2,1,1] with
  | .error e => e.index == 2 && e.source == 2 && e.destination == 1 &&
      diamond.route e.source (· == e.destination) 2 == some [0,1]
  | .ok _ => false

example {N : Type} [DecidableEq N] [Hashable N] (net : Network N)
    {src : N} {steps detour : List N} {e : Network.BlockedEdge N} {limit : Nat}
    (blocked : net.followChecked src steps = .error e)
    (found : net.route e.source (· == e.destination) limit = some detour) :
    net.follow src (steps.take e.index ++ detour) = some e.destination := by
  rw [net.follow_replace blocked]
  obtain ⟨dst,run,hit⟩ := net.route_sound found
  exact run.trans (congrArg some (eq_of_beq hit))

-- Any reachable goal on three nodes has a simple path with at most two edges.
private def agreesWithRanks (net : Network Nat) (goal : Nat) : Bool :=
  let m := progressTo nodes net.neighbors (· == goal)
  m.faults == nodes.filter (fun n => (net.distance n goal 2).isNone)

example : (List.range 512).all (fun mask =>
    nodes.all (agreesWithRanks (graph mask))) = true := by native_decide

private def line : Network Nat := ⟨fun n => [n+1, n+1]⟩
example (targets : List Nat) (limit : Nat) :
    line.unreachable 0 targets limit = targets.filter (fun t => (line.distance 0 t limit).isNone) :=
  line.unreachable_eq_filter 0 targets limit

#guard line.unreachable 0 [] 1 == []
#guard line.distance 0 10 9 == none
#guard line.distance 0 10 10 == some 10
#guard match line.followChecked 0 (List.range' 1 50000 ++ [50002]) with
  | .error e => e.index == 50000 && e.source == 50000 && e.destination == 50002
  | .ok _ => false

-- Waiting or returning to the entrance can lengthen a walk to the exit.
private def halls : Network Nat := ⟨fun n => if n == 0 then [0,1] else [0,2]⟩

example : halls.Walk 0 2 2 ∧ ∀ n, halls.Walk 0 2 n → 2 ≤ n :=
  ((halls.distance_eq_some_iff 0 2 5 2).mp (by decide)).2

example (n : Nat) (path : halls.Walk 0 2 n) : 1 < n :=
  (halls.distance_eq_none_iff 0 2 1).mp (by decide) n path

example : halls.Walk 0 2 3 ∧ halls.distance 0 2 3 = some 2 := by
  have wait : halls.Walk 0 0 1 := .snoc .here (by decide)
  have direct : halls.Walk 0 1 1 := .snoc .here (by decide)
  constructor
  · exact .snoc (wait.snoc (y := 1) (by decide)) (by decide)
  · exact (halls.distance_eq_some_iff 0 2 3 2).mpr
      ⟨by decide, direct.snoc (by decide), (halls.distance_eq_none_iff 0 2 1).mp (by decide)⟩

#guard line.unreachableIndexed 0 [] 50000 == []
#guard line.distanceIndexed 0 50000 50000 == some 50000
#guard line.unreachableIndexed 0 [50001,0,49999,50000,50001] 49999 == [50001,50000,50001]

#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  line.distanceIndexed 3 7 4 == some 4 &&
    line.unreachableIndexed 3 [2,3,6,7,2] 3 == [2,7,2]

-- Each branch appears twice and points back to the start and on to the same exit.
private def fan : Network Nat :=
  ⟨fun n => if n == 0 then (List.range' 1 20000).flatMap fun i => [i,i] else [0,20001]⟩
#guard fan.distanceIndexed 0 20001 2 == some 2
#guard fan.unreachableIndexed 0 [20001,1,0,20000,20002,20001] 1 == [20001,20002,20001]
#guard
  letI : Hashable Nat := ⟨fun n => (n / 2).toUInt64⟩
  fan.route 0 (· == 20001) 2 == some [1,20001]

example {r : Nat} (h : r ≤ 10) :
    (line.distance 0 10 10).filter (fun d => decide (d ≤ r)) = line.distance 0 10 r :=
  line.distance_restrict 0 10 h
#guard (perceive line 3 [⟨"b", 1, 2⟩, ⟨"a", 1, 2⟩]).map Stimulus.id == some "a"
#guard (perceive line 3 [⟨"a", 1, 1⟩, ⟨"b", 4, 5⟩]).isNone
#guard (perceive line 3 [⟨"a",1,2⟩,⟨"z",2,1⟩]).map Stimulus.id == some "z"
#guard (perceive line 3 [⟨"a",1,4⟩,⟨"a",1,2⟩]).map Stimulus.radius == some 4
#guard (perceive line 3 [⟨"a",1,2⟩,⟨"a",1,4⟩]).map Stimulus.radius == some 2
#guard (perceive line 3 [⟨"ahead",4,1⟩]).isNone
#guard (perceive line 3 [⟨"local",3,0⟩]).isSome
#guard (perceive line 3 [⟨"remote",2,0⟩]).isNone

-- Enumerate walk lengths and IDs in priority order, then take the first matching row.
private def checkSignals (net : Network Nat) (dst : Nat) : Bool :=
  let signals : List (Stimulus Nat) := [⟨"b",0,2⟩,⟨"a",1,1⟩,⟨"a",1,2⟩,⟨"a",0,0⟩]
  let fields := fun s : Stimulus Nat => (s.id,s.origin,s.radius)
  [[],signals,signals.reverse,signals.take 2].all fun rows =>
    let expected := nodes.findSome? fun d =>
      ["a","b"].findSome? fun name =>
        rows.find? fun s =>
          s.id == name && d ≤ s.radius && (walks net s.origin d).contains dst
    (perceive net dst rows).map fields == expected.map fields &&
    (perceiveIndexed net dst rows).map fields == expected.map fields

example : (List.range 512).all (fun mask => nodes.all (checkSignals (graph mask))) = true := by
  native_decide

#guard (perceive line 0 (⟨"a",0,1⟩ :: List.replicate 99999 ⟨"a",0,0⟩)).map Stimulus.radius == some 1

-- The largest radius at an origin must not make its shorter signals audible.
#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  let rows : List (Stimulus Nat) :=
    [⟨"a",1,1⟩,⟨"a",4,5⟩,⟨"b",1,3⟩,⟨"b",1,2⟩,⟨"c",0,4⟩]
  (perceiveIndexed line 3 rows).map Stimulus.radius == some 3 &&
    (perceiveIndexed line 3 rows.reverse).map Stimulus.radius == some 2 &&
    (perceiveIndexed line 3 (rows.take 2)).isNone &&
    (perceiveIndexed line 3 (rows ++ [⟨"local",3,0⟩])).map Stimulus.id == some "local"

#guard
  let rows : List (Stimulus Nat) := List.replicate 99999 ⟨"a",0,31⟩ ++ [⟨"b",0,32⟩]
  (perceiveIndexed line 32 rows).map Stimulus.id == some "b"

#guard
  let audible := fun (net : Network Nat) (distance : Nat) =>
    let rows : List (Stimulus Nat) := [⟨"a",0,distance-1⟩,⟨"b",0,distance⟩]
    (perceiveIndexed net 20001 rows).map Stimulus.id == some "b"
  audible line 20001 && audible fan 2

#guard Memory.recall ⟨"sound", 10⟩ 9 == some "sound"
#guard Memory.recall ⟨"sound", 10⟩ 10 == none

private def gate : Gate Nat := ⟨[0], [1], [[2,3], [4]]⟩
#guard gate.opened [0,4] && gate.opened [0,2,3]
#guard !gate.opened [0,1,4] && !gate.opened [0,2] && !gate.opened [4]
#guard ({gate with alternatives := []}).opened [0]
#guard ({gate with alternatives := [[2],[]]}).opened [0]
#guard !({gate with alternatives := [[]]}).opened [0,1]
#guard !({gate with alternatives := [[]]}).opened []
#guard !({gate with forbidden := [0]}).opened [0,4]
private def edges : Transitions Nat Nat := [⟨0,1,2⟩, ⟨0,1,3⟩]
#guard !edges.deterministic && edges.step 0 1 == some 2
#guard edges.network.neighbors 0 == [2,3]

private def fork : Transitions Nat Nat :=
  [⟨0,1,1⟩,⟨0,1,2⟩,⟨1,2,1⟩,⟨2,3,3⟩]
#guard fork.audit [0,1,2,3] 0 [3] == ⟨[(0,1)],[],[2,3],[0,1]⟩
#guard (fork.audit [0,1] 0 [3]).undeclared == [3,2]
#guard ((fork ++ [Edge.mk 1 1 3]).audit nodes 0 [3]).stranded == []
#guard (Transitions.audit ([] : Transitions Nat Nat) [0] 0 []).stranded == [0]

-- Collision order follows first appearances. Shadowed destinations still count as references.
#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  let rows : Transitions Nat Nat := [⟨0,9,1⟩,⟨0,3,2⟩,⟨0,3,4⟩,⟨0,9,5⟩]
  rows.auditIndexed [0,1,2,6,6] 0 [2,3] == ⟨[(0,9),(0,3)],[3,4,5],[6],[1]⟩

private def shortcut : Transitions Nat Nat := [⟨0,1,1⟩,⟨1,1,2⟩]

-- The first row wins for each action. Different actions may reach the same state.
#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  let rows : Transitions Nat Nat :=
    [⟨0,9,1⟩,⟨1,9,2⟩,⟨0,3,1⟩,⟨0,9,3⟩,⟨0,3,1⟩]
  let idx := rows.index
  idx.actionsAt 0 == [9,3] && idx.effective.neighbors 0 == [1,1] &&
    idx.step 0 9 == some 1 && idx.step 1 9 == some 2 &&
    idx.follow 0 [9,9] == some 2 && idx.follow 0 [9,3] == none &&
    idx.findRoute 0 1 (· == 2) == .cutoff &&
    idx.findRoute 0 2 (· == 2) == .found [9,9] &&
    idx.findRoute 0 3 (· == 3) == .unreachable

-- Enumerate ordered tables of up to three rows on two states and two actions.
private def checkIndex (n code : Nat) : Bool :=
  let rows : Transitions Bool Bool := (List.range n).map fun i =>
    ⟨code.testBit (3*i),code.testBit (3*i+1),code.testBit (3*i+2)⟩
  let idx := rows.index
  [false,true].all fun s =>
    [[],[s],[true,false,true]].all (fun states =>
      [[],[s],[!s],[true,false,true]].all fun goals =>
        rows.auditIndexed states s goals == rows.audit states s goals) &&
    rows.reachableStatesIndexed s == rows.reachableStates s &&
    rows.findStrandedIndexed s [s] 1 == rows.findStranded s [s] 1 &&
    rows.diagnoseStrandedIndexed s [s] 1 == rows.diagnoseStranded s [s] 1 &&
    idx.actionsAt s == rows.actionsAt s &&
    idx.effective.neighbors s == rows.effective.neighbors s &&
    [false,true].all (fun a => idx.step s a == rows.step s a) &&
    [[],[false],[true],[false,false],[false,true],[true,false],[true,true]].all
      (fun xs => idx.follow s xs == rows.follow s xs) &&
    (List.range 4).all fun mask => (List.range 3).all fun limit =>
      let goal := fun t : Bool => mask.testBit t.toNat
      idx.findRoute s limit goal == rows.findRoute s limit goal

example : (List.range 4).all (fun n => (List.range (8^n)).all (checkIndex n)) = true := by
  native_decide

-- Referenced states take part in both searches, including an undeclared intermediate state.
#guard shortcut.audit [0,2,3,3] 0 [2,2] == ⟨[],[1],[3],[]⟩
#guard (shortcut.audit [0] 0 [0]).stranded == [1,2]
#guard (shortcut.audit [] 0 []).stranded == [0,1,2]
#guard (Transitions.audit ([] : Transitions Nat Nat) [] 0 [0]).stranded == []

example (s : Nat) (p : PathTo shortcut.effective.neighbors 0 s) :
    ∃ t ∈ [2], PathTo shortcut.effective.neighbors s t :=
  (shortcut.stranded_eq_nil_iff [0,2] 0 [2]).mp (by decide) s p

example : ¬ PathTo fork.effective.neighbors 0 2 :=
  ((fork.mem_unreachable nodes 0 [3] 2).mp (by decide)).2

example : ¬ PathTo fork.effective.neighbors 1 3 := by
  have no := ((fork.mem_stranded [] 0 [3] 1).mp (by decide)).2
  exact fun p => no ⟨3, by simp, p⟩

-- The duplicate key takes priority over a later route to the goal.
#guard fork.follow 0 [] == some 0
#guard fork.follow 0 [1,2,2] == some 1
#guard (fork.follow 0 [1,3]).isNone
#guard (fork.follow 0 [1,3,2]).isNone
#guard fork.follow 2 [3] == some 3
#guard (fork.audit [0,1] 0 [4]).undeclared == [4,2,3]
#guard (fork.audit [0,1] 0 [4]).collisions == [(0,1)]

private def repeated : Transitions Nat Nat := [⟨0,1,2⟩,⟨0,1,2⟩,⟨0,1,2⟩]
#guard (repeated.audit [] 9 []).collisions == [(0,1)]
#guard (repeated.audit [] 9 []).undeclared == [9,0,2]
#guard !repeated.deterministic

example : ¬ ∃ xs, fork.follow 0 xs = some 2 :=
  fun h => ((fork.mem_unreachable nodes 0 [3] 2).mp (by decide)).2
    ((fork.path_iff_follow 0 2).mpr h)

example (xs : List Nat) (s : Nat) (h : shortcut.follow 0 xs = some s) :
    ∃ ys, shortcut.follow 0 (xs ++ ys) = some 2 := by
  have extend := (shortcut.stranded_eq_nil_iff_follow [] 0 [2]).mp (by decide)
  simpa using extend xs s h

private def flowMatchesWalks (mask start goal : Nat) : Bool :=
  let net := graph mask
  let edges : Transitions Nat Nat := nodes.flatMap fun u =>
    (net.neighbors u).map fun v => ⟨u,v,v⟩
  let report := edges.audit nodes start [goal]
  let reaches := fun a b => (List.range 3).any fun n => (walks net a n).contains b
  nodes.all fun s =>
    (report.unreachable.contains s == !reaches start s) &&
    (report.stranded.contains s == (reaches start s && !reaches s goal))

example : (List.range 512).all (fun mask =>
    nodes.all fun start => nodes.all (flowMatchesWalks mask start)) = true := by
  native_decide
private def traps : Transitions Nat String :=
  [⟨0,"slow",1⟩, ⟨1,"back",0⟩, ⟨1,"drop",3⟩,
   ⟨0,"jump",2⟩, ⟨0,"jump",0⟩, ⟨0,"fall",3⟩]

private def visibleButtons : Nat → List String
  | 0 => ["jump","slow","jump","fall"]
  | 1 => ["back","drop"]
  | 9 => ["unused"]
  | _ => []

#guard traps.availabilityAttempts visibleButtons 0 == ["jump","slow","fall"]
#guard traps.diagnoseAvailability visibleButtons 0 2 == .unreachable
#guard traps.diagnoseAvailability visibleButtons 9 1 ==
  .rejected [] 9 "unused" (.unexpectedRejection "unused")

private def extra (s : Nat) := if s == 2 then ["back"] else visibleButtons s
private def absent (s : Nat) := if s == 1 then ["back"] else visibleButtons s

#guard traps.diagnoseAvailability extra 0 1 == .cutoff
#guard traps.diagnoseAvailability extra 0 2 ==
  .rejected ["jump"] 2 "back" (.unexpectedRejection "back")
#guard traps.diagnoseAvailability absent 0 2 ==
  .failed ["slow"] 1 "drop" 3 [] (.unexpectedAcceptance "drop")
#guard traps.diagnoseAvailability (fun _ => ["extra"]) 0 1 ==
  .rejected [] 0 "extra" (.unexpectedRejection "extra")

example {path : List String} {s : Nat} (run : traps.follow 0 path = some s) (key : String) :
    key ∈ visibleButtons s ↔ ∃ t, traps.step s key = some t :=
  traps.availability_iff visibleButtons 0 2 (by native_decide) run key

-- Missing the only entry button does not hide defects on later screens.
private def menuRows : Transitions Nat String :=
  [⟨2,"back",0⟩,⟨0,"next",1⟩,⟨0,"next",3⟩,⟨1,"more",2⟩,⟨1,"cancel",0⟩]

private def menuKeys : Nat → List String
  | 0 => ["stale","stale"]
  | 1 => ["cancel","old","cancel"]
  | 2 => ["exit"]
  | _ => ["ignored"]

private def edits := menuRows.buttonChanges menuKeys 0
private def corrected := Transitions.applyButtonChanges menuKeys edits

#guard menuRows.reachableStates 0 == [0,2,1]
#guard edits == [(0,⟨["next"],["stale"]⟩),(2,⟨["back"],["exit"]⟩),(1,⟨["more"],["old"]⟩)]
#guard corrected 0 == ["next"]
#guard corrected 1 == ["cancel","cancel","more"]
#guard corrected 3 == ["ignored"]
#guard Transitions.applyButtonChanges corrected edits 1 == ["cancel","cancel","more","more"]
#guard Transitions.applyButtonChanges corrected (Transitions.repeatableButtonChanges edits) 1 ==
  ["cancel","cancel","more"]
#guard menuRows.buttonChanges corrected 0 == []
#guard menuRows.buttonChanges menuKeys 3 == [(3,⟨[],["ignored"]⟩)]
#guard (Transitions.buttonChanges ([] : Transitions Nat String) menuKeys 0) ==
  [(0,⟨[],["stale"]⟩)]
#guard (menuRows.buttonChangesAt (fun _ => ["x","y","x"]) 1) ==
  ⟨["more","cancel"],["x","y"]⟩

-- A second edit for screen 1 cannot override the first, even when all keys collide.
#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  letI : Hashable String := ⟨fun _ => 0⟩
  let changes := menuRows.buttonChangesIndexed menuKeys 0
  let repeated := changes ++ [(1,⟨["wrong"],["cancel"]⟩)]
  let layout := Transitions.prepareButtonChanges menuKeys repeated
  let retry := Transitions.prepareButtonChanges layout.lookup
    (Transitions.repeatableButtonChanges repeated)
  changes == edits && layout.lookup 0 == ["next"] && layout.lookup 1 == ["cancel","cancel","more"] &&
    layout.lookup 3 == ["ignored"] && menuRows.buttonChangesIndexed layout.lookup 0 == [] &&
    [0,1,2,3].all (fun s => retry.lookup s == layout.lookup s) &&
    menuRows.diagnoseAvailabilityIndexed menuKeys 0 2 == menuRows.diagnoseAvailability menuKeys 0 2

example {path : List String} {s : Nat} (run : menuRows.follow 0 path = some s) (key : String) :
    key ∈ corrected s ↔ ∃ t, menuRows.step s key = some t :=
  (menuRows.buttonChanges_eq_nil_iff corrected 0).mp
    (menuRows.apply_buttonChanges menuKeys 0) path s run key

-- All two-state tables with two possible actions. A shortest mismatch needs at
-- most one accepted setup action. Enumerate both buttons even when neither side
-- offers them, independently of the optimized choice list.
private def compareButtons (code mask : Nat) : Bool :=
  let keys := [false,true]
  let index := fun (s a : Bool) => 2*s.toNat + a.toNat
  let rows : Transitions Bool Bool := keys.flatMap fun s => keys.filterMap fun a =>
    match code / 3 ^ index s a % 3 with
    | 0 => none
    | n => some ⟨s,a,n == 2⟩
  let buttons := fun s => keys.filter fun a => mask.testBit (index s a)
  let expected := [[],[false],[true]].flatMap fun setup =>
    match rows.follow false setup with
    | none => []
    | some s => keys.filterMap fun a =>
      let report : Option (InputReport Bool Bool Unit (System.AvailabilityIssue Bool)) :=
        match mask.testBit (index s a), rows.step s a with
        | true, none => some (.rejected setup s a (.unexpectedRejection a))
        | false, some t => some (.failed setup s a t [] (.unexpectedAcceptance a))
        | _, _ => none
      report.map fun r => (setup.length + 1,r)
  let actual := rows.diagnoseAvailability buttons false 2
  let changes := rows.buttonChanges buttons false
  let fixed := Transitions.applyButtonChanges buttons changes
  let idx := rows.index
  let layout := Transitions.prepareButtonChanges buttons changes
  let repeatable := Transitions.repeatableButtonChanges changes
  let once := Transitions.prepareButtonChanges buttons repeatable
  let twice := Transitions.prepareButtonChanges once.lookup repeatable
  let allEdits := keys.filterMap fun s =>
    let reachable := !s || keys.any fun a => rows.step false a == some true
    let missing := keys.filter fun a => !(buttons s).contains a && (rows.step s a).isSome
    let extra := keys.filter fun a => (buttons s).contains a && (rows.step s a).isNone
    if reachable && !(missing.isEmpty && extra.isEmpty) then
      some (s,Transitions.ButtonChanges.mk missing extra)
    else none
  rows.buttonChangesIndexed buttons false == changes &&
    rows.diagnoseAvailabilityIndexed buttons false 2 == actual &&
    keys.all (fun s => idx.buttonChangesAt buttons s == rows.buttonChangesAt buttons s &&
      layout.lookup s == fixed s && once.lookup s == fixed s && twice.lookup s == fixed s) &&
    changes == allEdits && (rows.buttonChanges fixed false).isEmpty &&
    match actual.route with
  | .found path => expected.head?.any (fun e => e.1 == path.length) &&
      expected.contains (path.length,actual)
  | .unreachable => expected.isEmpty
  | _ => false

#guard (List.range 81).all fun code => (List.range 16).all (compareButtons code)

#guard traps.actionsAt 0 == ["slow","jump","fall"]
#guard traps.findRoute 0 0 (· == 0) == .found []
#guard traps.findRoute 0 1 (· == 3) == .found ["fall"]
#guard traps.findRoute 0 3 (· == 4) == .unreachable
#guard traps.findStranded 0 [0] 0 == .cutoff
#guard traps.findStranded 0 [0] 1 == .found ["jump"]
#guard traps.findStranded 0 [0] 3 == .found ["jump"]
#guard traps.findStranded 2 [0] 0 == .found []
#guard traps.findStranded 0 [] 0 == .found []
#guard shortcut.findStranded 0 [2] 0 == .unreachable
#guard traps.diagnoseStranded 0 [0] 0 == .cutoff
#guard traps.diagnoseStranded 0 [0] 1 == .found ["jump"] 2 [2]
#guard traps.diagnoseStranded 2 [0] 0 == .found [] 2 [2]
#guard shortcut.diagnoseStranded 0 [2] 0 == .unreachable
#guard fork.findRoute 0 3 (· == 2) == .unreachable

#guard shortcut.findStrandedIndexed 0 [2] 0 == .unreachable
#guard shortcut.diagnoseStrandedIndexed 0 [2] 0 == .unreachable
#guard traps.findStrandedIndexed 0 [0] 0 == .cutoff
#guard traps.diagnoseStrandedIndexed 0 [0] 0 == .cutoff
#guard traps.diagnoseStrandedIndexed 2 [] 0 == .found [] 2 [2]

-- The first trap wins the tie. Its region follows table order after the endpoint.
#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  let rows : Transitions Nat Nat :=
    [⟨4,1,5⟩,⟨0,9,2⟩,⟨0,1,3⟩,⟨0,9,0⟩,⟨2,1,6⟩,⟨2,2,4⟩]
  rows.reachableStatesIndexed 2 == [2,4,5,6] &&
    rows.findStrandedIndexed 0 [0] 1 == .found [9] &&
    rows.diagnoseStrandedIndexed 0 [0] 1 == .found [9] 2 [2,4,5,6]

example : traps.Strands 0 [0] ["jump"] ∧
    ∀ xs, traps.Strands 0 [0] xs → ["jump"].length ≤ xs.length := by
  have h := traps.findStranded_sound (start := 0) (goals := [0]) (limit := 1)
    (result := .found ["jump"]) (by native_decide)
  exact ⟨h.1,h.2.2⟩

-- Compare the first bad depth against unpruned walks, including an empty prefix.
private def shortestTrap (mask start goal : Nat) : Bool :=
  let net := graph mask
  let edges : Transitions Nat Nat := nodes.flatMap fun u =>
    (net.neighbors u).map fun v => ⟨u,v,v⟩
  let stuck := fun u => !(List.range 3).any fun n => (walks net u n).contains goal
  let first := (List.range 3).find? fun n => (walks net start n).any stuck
  let report := edges.diagnoseStranded start [goal] 2
  report.route == edges.findStranded start [goal] 2 &&
  match report, first with
  | .found xs dest region, some n =>
    xs.length == n && edges.follow start xs == some dest && stuck dest &&
      region.head? == some dest && region.eraseDups == region &&
      nodes.all fun t =>
        region.contains t == (List.range 3).any fun d => (walks net dest d).contains t
  | .unreachable, none => true
  | _, _ => false

example : (List.range 512).all (fun mask =>
    nodes.all fun start => nodes.all (shortestTrap mask start)) = true := by
  native_decide

private def drop : Transitions Nat Nat := [⟨0,1,1⟩, ⟨1,2,1⟩]
private def proposals : Transitions Nat Nat :=
  [⟨1,2,0⟩, ⟨1,3,0⟩, ⟨1,4,2⟩, ⟨2,5,0⟩, ⟨0,6,3⟩]
private def price (e : Edge Nat Nat) :=
  if e.action == 3 then 5 else if e.action == 4 || e.action == 5 then 1 else 0

private def chosen (budget : Nat) :=
  (drop.repairEscapes? 0 [0] proposals price budget).map (List.map Edge.action)

-- A free shadowed exit cannot help. Another free edge would open a new trap.
#guard drop.hasGoalCandidate 0 [0]
#guard !drop.hasGoalCandidate 0 [2]
#guard (drop.repairEscapes? 0 [2] ((List.range 40).map fun k => ⟨1,k,1⟩) (fun _ => 0) 0).isNone
#guard (drop.repairEscapes? 0 [2] [⟨1,2,2⟩] (fun _ => 0) 0).isNone
#guard (drop.repairEscapes? 0 [2] [⟨1,3,2⟩] (fun _ => 0) 0).isSome
#guard chosen 1 == none
#guard chosen 2 == some [4,5]
#guard chosen 5 == some [4,5]
#guard (drop.repairEscapes? 0 [] proposals price 10).isNone
#guard (drop.repairEscapes? 0 [0] [] price 10).isNone
#guard (drop.repairEscapes? 0 [1] proposals price 0).any List.isEmpty
#guard (drop.repairEscapes? 0 [0] [⟨1,3,0⟩,⟨1,7,0⟩] (fun _ => 0) 0).map
  (List.map Edge.action) == some [7]
#guard ((drop ++ proposals).audit [] 0 [0]).stranded == [3]

private def repairRows (rows : Option (Transitions Nat Nat)) :=
  rows.map (List.map fun e => (e.source, e.action, e.target))

#guard
  let extra : Transitions Nat Nat := (List.range 100000).map fun k => ⟨0,k + 2,k + 2⟩
  (drop.repairEscapesIndexed? 0 [1] extra price 0).any List.isEmpty

-- Free replacements for an existing binding and unaffordable exits cannot help.
#guard
  let ignored : Transitions Nat Nat := (List.range 100000).map fun i =>
    if i % 2 == 0 then ⟨1,2,0⟩ else ⟨1,3,0⟩
  let candidates := ignored ++ [Edge.mk 1 4 0]
  repairRows (drop.repairEscapesIndexed? 0 [0] candidates price 1) == some [(1,4,0)]

-- Either occurrence of a proposed key can win. Skip the earlier equal-cost exit.
#guard
  let choose := fun (extra : Transitions Nat Nat) =>
    repairRows (drop.repairEscapesIndexed? 0 [0] extra price 1)
  choose [⟨1,4,0⟩,⟨1,2,0⟩,⟨1,5,9⟩,⟨1,3,0⟩,⟨1,5,0⟩] == some [(1,5,0)] &&
    choose [⟨1,4,0⟩,⟨1,5,0⟩,⟨1,3,0⟩,⟨1,5,9⟩,⟨1,2,0⟩] == some [(1,5,0)]

-- Keep the original reachable order. Candidate-only states do not enter this report.
#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  let rows : Transitions Nat Nat := [⟨4,1,2⟩,⟨0,1,4⟩,⟨0,2,3⟩]
  let extra : Transitions Nat Nat := [⟨4,1,0⟩,⟨2,4,0⟩,⟨3,3,0⟩,⟨0,7,9⟩]
  rows.blockedEscapes 0 [0] extra price 0 == [4,2,3] &&
    rows.blockedEscapes 0 [0] extra price 1 == [3] &&
    rows.blockedEscapes 0 [0] extra price 5 == [] &&
    (rows.repairEscapesIndexed? 0 [0] extra price 5).isNone

example (extra : Transitions Nat Nat) (budget : Nat)
    (blocked : drop.blockedEscapes 0 [0] extra price budget ≠ []) :
    drop.repairEscapes? 0 [0] extra price budget = none :=
  drop.blockedEscapes_sound 0 [0] extra price budget blocked

-- Enumerate ordered triples, including repeated candidates and conflicting bindings.
#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  let pool : Transitions Nat Nat := [⟨1,2,0⟩,⟨1,3,2⟩,⟨1,3,0⟩,⟨1,4,0⟩,⟨2,5,0⟩]
  pool.all fun a => pool.all fun b => pool.all fun c =>
    [[],[0],[1],[2]].all fun goals => [0,1,2].all fun budget =>
      let cost := fun (e : Edge Nat Nat) => e.action % 2
      repairRows (drop.repairEscapesIndexed? 0 goals [a,b,c] cost budget) ==
        repairRows (drop.repairEscapes? 0 goals [a,b,c] cost budget)

#guard
  let free := fun (_ : Edge Nat Nat) => 0
  repairRows (drop.repairEscapesIndexed? 0 [0] [⟨1,3,2⟩,⟨1,3,0⟩] free 0) == some [(1,3,0)] &&
    repairRows (drop.repairEscapesIndexed? 0 [0] [⟨1,3,0⟩,⟨1,7,0⟩] free 0) == some [(1,7,0)]

-- The declared goal may occur in a proposed row yet be unreachable from the trap.
#guard
  let loops : Transitions Nat Nat := (List.range 40).map fun k => ⟨1,k + 10,1⟩
  let impossible := fun goals extra =>
    (drop.repairEscapesIndexed? 0 goals (loops ++ [extra]) price 4).isNone
  impossible [2] ⟨9,7,2⟩ && impossible [0] ⟨0,7,0⟩ &&
    impossible [0] ⟨1,2,0⟩ && impossible [0] ⟨1,3,0⟩

example (budget : Nat) : drop.repairEscapesIndexed? 0 [0] proposals price budget =
    drop.repairEscapes? 0 [0] proposals price budget :=
  drop.repairEscapesIndexed_eq 0 [0] proposals price budget

example (xs : List Nat) (s : Nat) (h : drop.follow 0 xs = some s) :
    (drop ++ proposals).follow 0 xs = some s :=
  drop.follow_append_rows proposals h

example (rows : Transitions Nat Nat) (sub : rows.Sublist proposals)
    (ok : (drop ++ rows).Recoverable 0 [0]) : 2 ≤ (rows.map price).sum := by
  have no := (drop.repairEscapes_none_iff 0 [0] proposals price 1).mp (by decide)
  exact Nat.lt_of_not_ge (fun le => no rows sub le ok)

end GamelibTest.Navigation
