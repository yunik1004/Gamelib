import Gamelib.Verification.Observation
import Gamelib.Presentation.Feedback

namespace GamelibTest.Observation
open Gamelib

private def old : Gamelib.System Bool Bool Bool :=
  ⟨false,fun _ a => some ⟨a,[a]⟩⟩
private def newer : Gamelib.System Nat Bool String :=
  ⟨0,fun _ a => some ⟨a.toNat,["tick",if a then "on" else "off"]⟩⟩

private def original : Observation Bool Bool Bool Bool := ⟨id,fun e => [e]⟩
private def current : Observation Nat String Bool Bool :=
  ⟨(· == 1),fun e => if e == "tick" then [] else [e == "on"]⟩

#guard original.findDifference current old newer [false,true] 1 == .unreachable
#guard original.findDifference current old {newer with initial := 1} [] 0 == .found []
#guard original.findDifference current old {newer with step := fun _ _ => none} [true] 0 ==
  .cutoff
#guard original.findDifference current old {newer with step := fun _ _ => none} [true] 1 ==
  .found [true]

-- Record the accepted prefix before a late rejection, including all projected signals.
private def counted : Gamelib.System Nat Bool Nat :=
  ⟨0,fun n yes => if yes then some ⟨n+1,[n,n+1]⟩ else none⟩
private def expanded : Observation Nat Nat Nat Nat := ⟨id, fun e => [e,e+1]⟩

#guard
  let path := List.replicate 100000 true ++ [false,true]
  let (initial, frames) := expanded.record counted path
  initial == 0 && frames.length == 100000 &&
    frames.head? == some (1,[0,1,1,2]) &&
    frames.getLast? == some (100000,[99999,100000,100000,100001]) &&
    (expanded.capture counted path).isNone

-- Equal final states and flattened event lists can hide a difference in timing.
private def early : Gamelib.System Bool Unit Bool :=
  ⟨false,fun s _ => some ⟨!s,if s then [] else [true]⟩⟩
private def late : Gamelib.System Bool Unit Bool :=
  ⟨false,fun s _ => some ⟨!s,if s then [true] else []⟩⟩
#guard (early.replay [(),()]).map Change.signals == (late.replay [(),()]).map Change.signals
#guard original.record early [(),()] != original.record late [(),()]
#guard original.findDifference original early late [()] 2 == .found [()]

-- A rejected input ends both recordings even if a later input would have differed.
private def stopped : Gamelib.System Bool Bool Bool :=
  ⟨false,fun _ a => if a then some ⟨true,[]⟩ else none⟩
#guard original.record stopped [false,true] == (false,[])
#guard original.record stopped [true] == (false,[(true,[])])

#guard original.diagnose current old {newer with initial := 1} [] == some (.initial false true)
#guard original.diagnose original stopped old [false,true] ==
  some (.step 1 false none (some (false,[false])))
#guard original.diagnose original old stopped [false,true] ==
  some (.step 1 false (some (false,[false])) none)
#guard (original.diagnose original stopped {stopped with step := fun _ _ => none}
  [false,true]).isNone
#guard original.diagnose original early late [(),()] ==
  some (.step 1 () (some (true,[true])) (some (true,[])))
#guard original.diagnose original old {old with step := fun _ a => some ⟨false,[a]⟩}
  [false,false,true,false] == some (.step 3 true (some (true,[true])) (some (false,[true])))
#guard original.diagnose original
  {old with step := fun _ a => some ⟨a,[true,false]⟩}
  {old with step := fun _ a => some ⟨a,[false,true]⟩} [true] ==
  some (.step 1 true (some (true,[true,false])) (some (true,[false,true])))
#guard (original.diagnose current old newer (List.replicate 10000 true)).isNone

private def graph (code : Nat) : Gamelib.System Bool Bool Bool where
  initial := false
  step s a :=
    match code / 3 ^ (s.toNat * 2 + a.toNat) % 3 with
    | 0 => none
    | n => some ⟨n == 2,[s]⟩

private def hidden : Observation Bool Bool Unit Bool := ⟨fun _ => (),fun e => [e]⟩
private def paths : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (paths n).flatMap fun xs => [false :: xs,true :: xs]

-- Four state pairs suffice before the first differing event or rejection.
private def samples := (List.range 5).flatMap paths
private def agrees (i j : Nat) : Bool :=
  let first := graph i
  let second := graph j
  let differs := fun xs => hidden.record first xs != hidden.record second xs
  let expected := samples.find? differs
  let positions := samples.all fun xs =>
    let index := (List.range (xs.length + 1)).find? fun k => differs (xs.take k)
    (hidden.diagnose hidden first second xs).map Observation.Difference.index == index
  positions && match hidden.findDifference hidden first second [false,true] 4 with
  | .found path => differs path && expected.map List.length == some path.length
  | .unreachable => expected.isNone
  | _ => false

example : ((List.range 81).all fun i => (List.range 81).all (agrees i)) = true := by
  native_decide

-- Two possible states suffice for the setup. Check all four input positions
-- independently, whether the game accepts or rejects the attempted action.
private def issuesAgree (code mask : Nat) : Bool :=
  let game := graph code
  let rule := fun (s a : Bool) (out : Option (Change Bool Bool)) =>
    if mask.testBit (s.toNat * 2 + a.toNat) then some out.isSome else none
  let candidates := [[],[true],[false]].flatMap fun setup =>
    [true,false].filterMap fun a => do
      let c ← game.replay setup
      let out := game.step c.state a
      let reason ← rule c.state a out
      let report : InputReport Bool Bool Bool Bool := match out with
        | none => .rejected setup c.state a reason
        | some step => .failed setup c.state a step.state step.signals reason
      return (setup ++ [a],report,reason)
  let report := game.diagnoseInputIssue rule [true,false] 2
  let route := game.findInputIssue rule [true,false] 2
  report.map Bool.toNat ==
    game.diagnoseInputIssue (fun s a out => (rule s a out).map Bool.toNat) [true,false] 2 &&
  report.route == route && match route with
  | .unreachable => candidates.isEmpty
  | .found path =>
    candidates.head?.any (fun x => x.1.length == path.length) &&
    (game.firstInputIssue rule false path).any fun d => candidates.contains (path,report,d)
  | _ => false

#guard (List.range 81).all fun code => (List.range 16).all (issuesAgree code)

-- A shortest failure in a two-state game needs at most one setup input.
-- Enumerate the legal setups and final attempts directly for each choice table.
private def localAgreement (code mask offered : Nat) : Bool :=
  let game := graph code
  let choices := fun (s : Bool) => [true,false].filter fun a =>
    offered.testBit (s.toNat * 2 + a.toNat)
  let rule := fun (s a : Bool) (out : Option (Change Bool Bool)) =>
    if mask.testBit (s.toNat * 2 + a.toNat) then some out.isSome else none
  let candidates := ([] :: (choices false).map fun a => [a]).flatMap fun setup =>
    match game.replay setup with
    | none => []
    | some c => (choices c.state).filterMap fun a => do
      let out := game.step c.state a
      let why ← rule c.state a out
      let report : InputReport Bool Bool Bool Bool := match out with
        | none => .rejected setup c.state a why
        | some step => .failed setup c.state a step.state step.signals why
      return (setup.length + 1,report)
  let report := game.diagnoseInputIssueBy rule choices 2
  report.map Bool.toNat ==
    game.diagnoseInputIssueBy (fun s a out => (rule s a out).map Bool.toNat) choices 2 &&
  report.route == game.findInputIssueBy rule choices 2 &&
    match report.route with
    | .unreachable => candidates.isEmpty
    | .found path => candidates.head?.any (fun x => x.1 == path.length) &&
        candidates.contains (path.length,report)
    | _ => false

example : ((List.range 81).all fun code => (List.range 16).all fun mask =>
    (List.range 16).all (localAgreement code mask)) = true := by native_decide

-- Enumerate the opening and each state reachable in one input. With two states
-- this covers every reachable source, even for a partial button list.
private def availabilityAgrees (code mask : Nat) (keys : List Bool) : Bool :=
  let game := graph code
  let enabled := fun (s a : Bool) => mask.testBit (s.toNat * 2 + a.toNat)
  let check := System.availabilityIssue (E := Bool) enabled
  let mismatches := ([] :: keys.map (fun key => [key])).flatMap fun setup =>
    keys.filterMap fun a => do
      let c ← game.replay setup
      let accepted := (game.step c.state a).isSome
      if enabled c.state a == accepted then none
      else
        let reason : System.AvailabilityIssue Bool :=
          if accepted then .unexpectedAcceptance a else .unexpectedRejection a
        some (setup ++ [a],reason)
  match game.findInputIssue check keys 2 with
  | .unreachable => mismatches.isEmpty
  | .found path =>
    mismatches.head?.any (fun x => x.1.length == path.length) &&
    (game.firstInputIssue check false path).any fun reason => mismatches.contains (path,reason)
  | _ => false

#guard (List.range 81).all fun code => (List.range 16).all fun mask =>
  [[],[true],[false],[true,false]].all (availabilityAgrees code mask)

private def menu : Gamelib.System Bool Bool (Timed Nat (Cue Nat Bool Nat)) where
  initial := false
  step shown openIt :=
    if shown == openIt then none
    else some ⟨openIt,if openIt then [⟨1,0,true,1⟩] else []⟩

private def controls (shown key : Bool) := shown != key
private def stale (shown key : Bool) := controls shown key || key
private def locked (shown key : Bool) := !shown && key

#guard menu.findInputIssue (System.availabilityIssue stale) [true,false] 1 == .cutoff
#guard menu.findInputIssue (System.availabilityIssue stale) [true,false] 2 == .found [true,true]
#guard menu.firstInputIssue (System.availabilityIssue stale) false [true,true,false] ==
  some (.unexpectedRejection true)
#guard menu.findInputIssue (System.availabilityIssue locked) [true,false] 2 == .found [true,false]
#guard menu.firstInputIssue (System.availabilityIssue locked) false [true,false] ==
  some (.unexpectedAcceptance false)
#guard menu.firstInputIssue (System.availabilityIssue stale) false [false,true,true] == none
#guard menu.findInputIssue (System.availabilityIssue locked) [true] 2 == .unreachable
#guard menu.findInputIssue (System.availabilityIssue controls) [true,false] 2 == .unreachable

#guard menu.diagnoseInputIssue (System.availabilityIssue stale) [true,false] 1 == .cutoff
#guard menu.diagnoseInputIssue (System.availabilityIssue stale) [true,false] 2 ==
  .rejected [true] true true (.unexpectedRejection true)
#guard menu.diagnoseInputIssue (System.availabilityIssue locked) [true,false] 2 ==
  .failed [true] true false false [] (.unexpectedAcceptance false)
#guard menu.diagnoseInputIssue (System.availabilityIssue controls) [true,false] 2 == .unreachable
#guard menu.diagnoseInputIssue (fun _ _ _ => some 1) [] 0 == .unreachable
#guard menu.diagnoseInputIssue (fun _ _ _ => some 1) [false,true] 0 == .cutoff
#guard menu.diagnoseInputIssue (fun _ _ _ => some 1) [false,true] 1 == .rejected [] false false 1
#guard menu.diagnoseInputIssue (fun _ _ _ => some 1) [true,false] 1 ==
  .failed [] false true true [⟨1,0,true,1⟩] 1

-- A cutoff covers the first attempt, including a rejected close.
example (key : Bool) :
    System.availabilityIssue stale menu.initial key (menu.step menu.initial key) = none := by
  apply menu.findInputIssue_clear_after (System.availabilityIssue stale)
    (actions := [true,false]) (path := []) (limit := 1) (out := ⟨menu.initial,[]⟩)
    _ (by simp) rfl (by cases key <;> simp)
  native_decide

example {s : Bool} (seen : menu.Reachable s) (key : Bool) :
    controls s key = (menu.step s key).isSome := by
  apply menu.availability_eq controls (actions := [true,false]) (limit := 2) _ _ seen
  · native_decide
  · intro _ _ a _
    cases a <;> simp

private def missing (checkRejection : Bool) (shown key : Bool)
    (result : Option (Change Bool (Timed Nat (Cue Nat Bool Nat)))) :=
  let plan : CuePlan Nat Bool Nat :=
    ⟨⟨[(1,[true,false])]⟩,[⟨⟨0,0⟩,result.isSome,[1],⟨0,1,by decide⟩,⟨1,1,by decide⟩⟩]⟩
  if result.isNone && (!checkRejection || !shown || !key) then none
  else (plan.issues 1 ((result.map Change.signals).getD [])).head?

private def buttons (shown : Bool) := if shown then [false,true] else [true]

#guard menu.findInputIssueBy (missing true) buttons 1 == .cutoff
#guard (menu.diagnoseInputIssueBy (missing true) buttons 1).map (fun _ => 7) == .cutoff
#guard (menu.diagnoseInputIssueBy (missing true) (fun _ => []) 0).map (fun _ => 7) == .unreachable
#guard (InputReport.invalidCertificate : InputReport Nat Nat Nat Bool).map Bool.toNat ==
  .invalidCertificate
#guard (menu.diagnoseInputIssueBy (missing true) buttons 1).diagnostic == none
#guard (menu.diagnoseInputIssueBy (missing true) buttons 2).diagnostic == some (.count 0 0)
#guard (menu.diagnoseInputIssueBy (missing true) (fun s => (buttons s).reverse) 2).diagnostic ==
  some (.count 0 0)
-- Both second presses fail. The search examines close before repeat-open.
#guard menu.diagnoseInputIssueBy (missing true) buttons 2 ==
  .failed [true] true false false [] (.count 0 0)
#guard menu.diagnoseInputIssueBy (missing true) (fun s => (buttons s).reverse) 2 ==
  .rejected [true] true true (.count 0 0)
#guard menu.diagnoseInputIssueBy (missing false) buttons 2 ==
  .failed [true] true false false [] (.count 0 0)
#guard menu.findInputIssueBy (missing true) (fun _ => []) 0 == .unreachable
#guard menu.findInputIssueBy (missing true) (fun s => if s then [] else [true]) 2 ==
  .unreachable
#guard menu.findInputIssueBy (missing true) (fun _ => [false]) 3 == .unreachable
#guard menu.findInputIssueBy (missing true) (fun _ => [true,true]) 2 == .found [true,true]

-- A cutoff through depth one includes the opening attempt.
example : missing true false true (menu.step false true) = none := by
  refine menu.findInputIssueBy_clear_after (missing true) (choices := buttons)
    (limit := 1) (path := []) ?_ (by trivial) rfl (by decide)
  native_decide

-- The rejected close ends this branch. A later repeat-open is never attempted.
example : menu.firstInputIssue (missing true) false [false,true,true] = none := by
  apply menu.findInputIssueBy_clean (missing true) (choices := fun _ => [false]) (limit := 3)
  · native_decide
  · simp [System.Permitted,menu]

#guard menu.findInputIssue (missing false) [true,false] 0 == .cutoff
#guard menu.findInputIssue (missing false) [true,false] 1 == .cutoff
#guard menu.findInputIssue (missing false) [true,false] 2 == .found [true,false]
#guard menu.findInputIssue (missing true) [true] 2 == .found [true,true]
#guard menu.findInputIssue (missing false) [true] 2 == .unreachable
#guard menu.findInputIssue (missing true) [] 0 == .unreachable
#guard menu.firstInputIssue (missing true) false [true,true] == some (.count 0 0)
#guard menu.firstInputIssue (missing false) false [true,false,true] == some (.count 0 0)
#guard menu.firstInputIssue (missing true) false [false,true,true] == none
#guard menu.replay [true,true] |>.isNone

#guard original.capture stopped [true,false] == none
#guard original.capture stopped [true] == some (original.record stopped [true])
#guard current.reproduce newer [false,true] (original.record old [false,true]) == .found [false,true]
#guard original.reproduce late [()] (original.record early [(),()]) == .unreachable
#guard original.reproduce early [] (true,[]) == .unreachable
#guard original.reproduce early [] (false,[]) == .found []
#guard original.reproduce early [] (original.record early [()]) == .unreachable

-- Different keys can merge at the same hidden state on the first step.
private def merged : Gamelib.System Nat Bool Bool :=
  ⟨0,fun i a => if i == 0 || a then some ⟨i+1,[]⟩ else none⟩
private def number : Observation Nat Bool Nat Bool := ⟨id,fun b => [b]⟩
private def recording := number.record merged [true,true]
#guard number.classifyRecording merged [false,true] recording ==
  .ambiguous [false,true] [true,true]
#guard number.classifyRecording merged [true,true] recording == .unique [true,true]
#guard number.classifyRecording merged [false] recording == .impossible
#guard number.classifyRecording merged [] (0,[]) == .unique []
#guard number.classifyRecording merged [true] (1,[]) == .impossible

-- In each graph, compare reconstruction against all original input lists
-- of the requested length, including hidden states and rejected inputs.
private def reconstruct : Bool := Id.run do
  for code in [:81] do
    let game := graph code
    for n in [:4] do
      let candidates := paths n
      for bits in candidates do
        let target := ((),bits.map fun b => ((),[b]))
        let fitsTarget := fun path =>
          (game.replay path).isSome && hidden.record game path == target
        let valid := candidates.filter fitsTarget
        match hidden.classifyRecording game [false,true] target with
        | .impossible => if !valid.isEmpty then return false
        | .unique xs => if valid != [xs] then return false
        | .ambiguous xs ys =>
          if xs == ys || !valid.contains xs || !valid.contains ys then return false
        | .invalidCertificate => return false
        match hidden.reproduce game [false,true] target with
        | .found xs => if xs.length != n || !fitsTarget xs then return false
        | .unreachable => if candidates.any fitsTarget then return false
        | _ => return false
  return true

#guard reconstruct

-- Check the general route search independently of recording length.
-- A route can diverge, rejoin the reference and still be a valid alternative.
private def alternatives : Bool := Id.run do
  for code in [:81] do
    let game := graph code
    for ref in (List.range 3).flatMap paths do
      for goal in [false,true] do
        let accepts := fun xs =>
          xs != ref && (game.replay xs).any fun c => c.state == goal
        let expected := samples.find? accepts
        match game.otherRoute ref [false,true] 4 (· == goal),expected with
        | .found xs,some ys =>
          if xs.length != ys.length || !accepts xs then return false
        | .unreachable,none | .cutoff,none => pure ()
        | _,_ => return false
  return true

#guard alternatives

end GamelibTest.Observation
