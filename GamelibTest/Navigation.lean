import Gamelib.Verification.Allocation
import Gamelib.Verification.Flow
import Gamelib.Verification.FlowRepair
import Gamelib.Verification.FlowRoute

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
  nodes.all (fun dst => net.distance src dst limit == expected dst) &&
    net.unreachable src targets limit == targets.filter (fun dst => (expected dst).isNone)

-- All directed graphs on three nodes, including self-loops.
example : (List.range 512).all (fun mask =>
    nodes.all fun src => (List.range 4).all (agreesWithWalks (graph mask) src)) = true := by
  native_decide

-- Any reachable goal on three nodes has a simple path with at most two edges.
private def agreesWithRanks (net : Network Nat) (goal : Nat) : Bool :=
  let m := progressTo nodes net.neighbors (· == goal)
  m.faults == nodes.filter (fun n => (net.distance n goal 2).isNone)

example : (List.range 512).all (fun mask =>
    nodes.all (agreesWithRanks (graph mask))) = true := by native_decide

private def line : Network Nat := ⟨fun n => [n+1, n+1]⟩
#guard line.unreachable 0 [] 1 == []
#guard line.distance 0 10 9 == none
#guard line.distance 0 10 10 == some 10
#guard (perceive line 3 [⟨"b", 1, 2⟩, ⟨"a", 1, 2⟩]).map Stimulus.id == some "a"
#guard (perceive line 3 [⟨"a", 1, 1⟩, ⟨"b", 4, 5⟩]).isNone
#guard Memory.recall ⟨"sound", 10⟩ 9 == some "sound"
#guard Memory.recall ⟨"sound", 10⟩ 10 == none

private def gate : Gate Nat := ⟨[0], [1], [[2,3], [4]]⟩
#guard gate.opened [0,4] && gate.opened [0,2,3]
#guard !gate.opened [0,1,4] && !gate.opened [0,2] && !gate.opened [4]
private def edges : Transitions Nat Nat := [⟨0,1,2⟩, ⟨0,1,3⟩]
#guard !edges.deterministic && edges.step 0 1 == some 2
#guard edges.network.neighbors 0 == [2,3]

private def fork : Transitions Nat Nat :=
  [⟨0,1,1⟩,⟨0,1,2⟩,⟨1,2,1⟩,⟨2,3,3⟩]
#guard fork.audit [0,1,2,3] 0 [3] == ⟨[(0,1)],[],[2,3],[0,1]⟩
#guard (fork.audit [0,1] 0 [3]).undeclared == [3,2]
#guard ((fork ++ [Edge.mk 1 1 3]).audit nodes 0 [3]).stranded == []
#guard (Transitions.audit ([] : Transitions Nat Nat) [0] 0 []).stranded == [0]

private def shortcut : Transitions Nat Nat := [⟨0,1,1⟩,⟨1,1,2⟩]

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
#guard menuRows.buttonChanges corrected 0 == []
#guard menuRows.buttonChanges menuKeys 3 == [(3,⟨[],["ignored"]⟩)]
#guard (Transitions.buttonChanges ([] : Transitions Nat String) menuKeys 0) ==
  [(0,⟨[],["stale"]⟩)]
#guard (menuRows.buttonChangesAt (fun _ => ["x","y","x"]) 1) ==
  ⟨["more","cancel"],["x","y"]⟩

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
  let allEdits := keys.filterMap fun s =>
    let reachable := !s || keys.any fun a => rows.step false a == some true
    let missing := keys.filter fun a => !(buttons s).contains a && (rows.step s a).isSome
    let extra := keys.filter fun a => (buttons s).contains a && (rows.step s a).isNone
    if reachable && !(missing.isEmpty && extra.isEmpty) then
      some (s,Transitions.ButtonChanges.mk missing extra)
    else none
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
#guard fork.findRoute 0 3 (· == 2) == .unreachable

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
  match edges.findStranded start [goal] 2, first with
  | .found xs, some n => xs.length == n && (edges.follow start xs).any stuck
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
#guard chosen 1 == none
#guard chosen 2 == some [4,5]
#guard chosen 5 == some [4,5]
#guard (drop.repairEscapes? 0 [] proposals price 10).isNone
#guard (drop.repairEscapes? 0 [0] [] price 10).isNone
#guard (drop.repairEscapes? 0 [1] proposals price 0).any List.isEmpty
#guard (drop.repairEscapes? 0 [0] [⟨1,3,0⟩,⟨1,7,0⟩] (fun _ => 0) 0).map
  (List.map Edge.action) == some [7]
#guard ((drop ++ proposals).audit [] 0 [0]).stranded == [3]

example (xs : List Nat) (s : Nat) (h : drop.follow 0 xs = some s) :
    (drop ++ proposals).follow 0 xs = some s :=
  drop.follow_append_rows proposals h

example (rows : Transitions Nat Nat) (sub : rows.Sublist proposals)
    (ok : (drop ++ rows).Recoverable 0 [0]) : 2 ≤ (rows.map price).sum := by
  have no := (drop.repairEscapes_none_iff 0 [0] proposals price 1).mp (by decide)
  exact Nat.lt_of_not_ge (fun le => no rows sub le ok)

end GamelibTest.Navigation
