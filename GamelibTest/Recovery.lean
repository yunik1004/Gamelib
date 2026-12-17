import Gamelib.Verification.Recovery
import Gamelib.Interaction.Focus

namespace RecoveryTest
open Gamelib

-- Existing proofs can unfold each result case with simp.
example (m : Gamelib.System Nat Nat Nat) :
    m.WorstRecoverySpec [] 0 (fun _ => true) .cutoff := by
  simp [System.WorstRecoverySpec]

private def keys := [0,1,2]
-- Opening the menu is allowed only on the setup leg. Both legs emit a repeated event.
private def returnMenu : Gamelib.System Bool Bool Nat :=
  ⟨false,fun s openIt => if s == openIt then none
    else some ⟨openIt,if openIt then [1,2] else [2,3]⟩⟩
private def back (_ : Bool) (a : Bool) (_ : Change Bool Nat) := !a

#guard returnMenu.worstRecoveryWhen [true,false] 1 id (!·) back ==
  some (.longest [true] [false])
#guard returnMenu.worstRecoveryWhen [true,false] 1 id (!·) (fun _ _ _ => false) ==
  some (.trapped [true])
#guard (returnMenu.replay [true,false]).map Change.signals == some [1,2,2,3]
#guard ((returnMenu.permitting back).replay [true,false]).isNone

example : ∃ entry last, returnMenu.replay [true] = some entry ∧ id entry.state ∧
    (returnMenu.permitting back).runFrom entry.state [false] = some last ∧ (!last.state) ∧
    returnMenu.replay [true,false] = some ⟨last.state,entry.signals ++ last.signals⟩ := by
  apply returnMenu.worstRecoveryWhen_replay (actions := [true,false]) (limit := 1)
    (trigger := id) (goal := (!·)) (allow := back)
  native_decide

private def graph (mask : Nat) : Gamelib.System Nat Nat Unit :=
  ⟨0,fun s a => if mask.testBit (3*s+a) then some ⟨a,[]⟩ else none⟩

-- Every shortest route on three states has at most two edges.
private def paths := [[]] ++ keys.map (fun a => [a]) ++
  keys.flatMap (fun a => keys.map (fun b => [a,b]))

private def check (mask goalMask : Nat) : Bool :=
  let m := graph mask
  let goal := fun s => goalMask.testBit s
  let exits := fun s => paths.filter fun path => (m.runFrom s path).any fun out => goal out.state
  let reached := paths.filterMap fun path => (m.replay path).map Change.state
  let worst := m.worstRecovery keys 2 goal
  match m.recovery keys 2 goal with
  | .safe dist =>
    let worstOk := match worst with
      | .longest setup escape =>
        (m.replay setup).any fun out =>
          let distance := fun s => ((exits s).head?.map List.length).getD 3
          (exits out.state).head? == some escape &&
            reached.all (fun s => distance s ≤ escape.length) &&
            paths.all fun xs => xs.length ≥ setup.length ||
              (m.replay xs).all fun t => distance t.state < escape.length
      | _ => false
    worstOk && reached.all fun s =>
      let best := (exits s).head?.map List.length
      let expected := keys.filter fun a => (exits s).any fun path =>
        some path.length == best && path.head? == some a
      best.isSome && dist[s]? == best && m.recoveryKeys keys dist s == expected &&
        m.recoveryPath keys dist s == (exits s).head?
  | .trapped path =>
    worst == .trapped path && path.length ≤ 2 && (m.replay path).any fun out => (exits out.state).isEmpty
  | _ => false

#guard (List.range 512).all fun mask => (List.range 8).all (check mask)

-- The left branch traps the player. The right branch grows without bound.
private def fork : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s right => some ⟨if s == 1 then 1 else if right then s+2 else 1,[]⟩⟩
#guard match fork.recovery [true,false] 1 (· == 0) with
  | .trapped [false] => true
  | _ => false
#guard match fork.recovery [true] 5 (· == 12) with
  | .cutoff => true
  | _ => false
#guard match fork.recovery [] 0 (· == 0) with
  | .safe d => d[0]? == some 0
  | _ => false
#guard match fork.recovery [] 0 (· == 1) with
  | .trapped [] => true
  | _ => false

-- Reject a missing successor, an invented goal and a non-minimum distance.
private def allEdges := graph 511
#guard !allEdges.checkRecovery keys (· == 2) (Std.HashMap.ofList [(0,1),(2,0)])
#guard !allEdges.checkRecovery keys (· == 2) (Std.HashMap.ofList [(0,0),(1,1),(2,0)])
#guard !allEdges.checkRecovery keys (· == 2) (Std.HashMap.ofList [(0,2),(1,1),(2,0)])

private def panel : Panel Bool Bool Unit Bool where
  viewport := ⟨0,0,40,40⟩
  widgets := [false,true].map fun i =>
    { id := i, frame := ⟨0,0,40,40⟩, handle := fun _ _ => none }

private def dialog : Gamelib.System Bool Bool Unit :=
  ⟨false,fun shown openIt => if shown == openIt then none else some ⟨openIt,[]⟩⟩

private def controls (broken : Bool) : FocusPlan Bool Bool Bool Bool where
  moves _ := []
  inScope s i := s == i
  activate shown _ k := if broken && shown then none else some k
  restore _ _ _ s := s

private def effect (_ : Bool) (showIt : Bool) (_ : Bool) : FocusEffect :=
  if showIt then .push else .pop

#guard match panel.modalController dialog (controls true) effect false with
  | .error _ => false
  | .ok ui => match ui.recovery [true,false] 1 (fun x => !x.1.screen) with
    | .trapped [true] => true
    | _ => false

#guard match panel.modalController dialog (controls false) effect false with
  | .error _ => false
  | .ok ui => match ui.recovery [true,false] 1 (fun x => !x.1.screen) with
    | .safe d => (ui.replay [true]).any fun out =>
      d[out.state]? == some 1 && ui.recoveryKeys [true,false] d out.state == [false]
    | _ => false

#guard fork.worstRecovery [true] 5 (· == 12) == .cutoff
#guard fork.worstRecovery [true,false] 1 (· == 0) == .trapped [false]
#guard fork.worstRecovery [] 0 (· == 0) == .longest [] []
#guard allEdges.recoveryPath keys (Std.HashMap.ofList [(2,0)]) 1 == none

-- Every screen is one press from home in the outward direction. Returning
-- from the deepest one requires three presses, even at exploration depth one.
private def shortcuts : Gamelib.System Nat Nat Unit where
  initial := 0
  step s a :=
    if s == 0 && a ≤ 3 then some ⟨a,[]⟩
    else if a == 0 then some ⟨s-1,[]⟩ else none

#guard shortcuts.worstRecovery [0,1,2,3] 1 (· == 0) == .longest [3] [0,0,0]

-- A forbidden setup key may still enter a screen that needs an escape.
#guard match panel.controller dialog (controls false) false with
  | .error _ => false
  | .ok ui =>
    match ui.recoveryWith [true,false] 1 (fun x => !x.1) (fun _ _ _ => false) with
    | .trapped path => path == [true]
    | _ => false

-- A shortcut that charges the player cannot be part of the free return.
private def shop : Gamelib.System Nat Bool String where
  initial := 0
  step s confirm :=
    match s,confirm with
    | 0,true => some ⟨1,["enter"]⟩
    | 1,true => some ⟨0,["charge"]⟩
    | 1,false => some ⟨2,[]⟩
    | 2,false => some ⟨0,["cancel"]⟩
    | _,_ => none

private def free (_ : Nat) (_ : Bool) (c : Change Nat String) := !c.signals.contains "charge"

#guard match shop.recoveryWith [true,false] 2 (· == 0) free with
  | .safe d =>
    d[1]? == some 2 &&
    (shop.permitting free).recoveryPath [true,false] d 1 == some [false,false] &&
    ((shop.permitting free).runFrom 1 [false,false]).any (·.signals == ["cancel"])
  | _ => false

#guard match shop.recoveryWith [true] 1 (· == 0) free with
  | .trapped [true] => true
  | _ => false

#guard match shop.recoveryWith [true,false] 1 (· == 0) free with
  | .cutoff => true
  | _ => false

#guard shop.worstRecoveryWith [true,false] 2 (· == 0) free ==
  .longest [true] [false,false]
#guard shop.worstRecoveryWith [true] 1 (· == 0) free == .trapped [true]
#guard shop.worstRecoveryWith [true,false] 1 (· == 0) free == .cutoff
#guard shop.worstRecoveryWith [] 0 (· == 0) free == .longest [] []
#guard shortcuts.worstRecoveryWith [0,1,2,3] 1 (· == 0) (fun _ a _ => a == 0) ==
  .longest [3] [0,0,0]

-- A paid shortcut makes state 1 easier to leave than state 3. Disallowing
-- that shortcut moves the worst case to state 1, reachable in a single step.
private def branch : Gamelib.System Nat Nat String where
  initial := 0
  step s a := match s,a with
    | 0,1 => some ⟨1,["open"]⟩
    | 0,2 => some ⟨3,[]⟩
    | 1,1 => some ⟨0,["charge"]⟩
    | 1,0 => some ⟨3,["cancel"]⟩
    | 3,0 => some ⟨2,["close"]⟩
    | 2,0 => some ⟨0,["home"]⟩
    | _,_ => none

#guard branch.worstRecovery keys 2 (· == 0) == .longest [2] [0,0]
#guard match branch.worstRecoveryWith keys 2 (· == 0) (fun _ _ c => !c.signals.contains "charge") with
  | .longest setup escape =>
    setup == [1] && escape == [0,0,0] && (branch.replay (setup ++ escape)).any fun out =>
      out.state == 0 && out.signals == ["open","cancel","close","home"]
  | _ => false

-- Independently enumerate setup paths and permitted returns on all three-node
-- graphs. The return rule may disable all outgoing moves from selected nodes.
private def restrictedCheck (mask allowed : Nat) :=
  let m := graph mask
  let permit := fun (s : Nat) (_ : Nat) (_ : Change Nat Unit) => allowed.testBit s
  let exits := fun s => paths.filter fun path =>
    let sources := (s :: path).dropLast
    sources.all allowed.testBit && (m.runFrom s path).any (·.state == 0)
  let worst := m.worstRecoveryWith keys 2 (· == 0) permit
  match m.recoveryWith keys 2 (· == 0) permit with
  | .safe dist =>
    match worst with
    | .longest setup escape =>
      paths.contains setup &&
      (m.replay setup).any (fun (entry : Change Nat Unit) => (exits entry.state).head? == some escape) &&
      paths.all fun path => (m.replay path).all fun (out : Change Nat Unit) =>
        let best := (exits out.state).head?
        best.any (fun (back : List Nat) => back.length ≤ escape.length &&
          (path.length ≥ setup.length || back.length < escape.length)) &&
        dist[out.state]? == best.map List.length &&
        (m.permitting permit).recoveryPath keys dist out.state == best
    | _ => false
  | .trapped path => worst == WorstRecovery.trapped path && path.length ≤ 2 &&
      (m.replay path).any fun (out : Change Nat Unit) => (exits out.state).isEmpty
  | _ => false

#guard (List.range 512).all fun mask => (List.range 8).all (restrictedCheck mask)

private def conditionalCheck (mask triggers : Nat) : Bool :=
  let m := graph mask
  let eligible := fun s => triggers.testBit s
  let permit := fun (s a : Nat) (_ : Change Nat Unit) => !(s == 1 && a == 0)
  let back := m.permitting permit
  let setups := paths.filter fun path => (m.replay path).any (fun c => eligible c.state)
  let exits := fun s => paths.filter fun path =>
    ((s :: path).zip path).all (fun p => p != (1,0)) &&
    (m.runFrom s path).any (·.state == 0)
  let worst := m.worstRecoveryWhen keys 2 eligible (· == 0) permit
  match m.recoveryWhen keys 2 eligible (· == 0) permit with
  | .inactive => setups.isEmpty && worst.isNone
  | .safe setup dist =>
    let maxOk := match worst with
      | some (.longest xs ys) =>
        setups.contains xs && (m.replay xs).any fun entry =>
          (exits entry.state).head? == some ys && setups.all fun p =>
            (m.replay p).any fun other => (exits other.state).head?.any fun best =>
              best.length ≤ ys.length && (p.length ≥ xs.length || best.length < ys.length)
      | _ => false
    maxOk && setups.head? == some setup && setups.all fun path =>
      (m.replay path).any fun c =>
        let best := (exits c.state).head?
        best.isSome && dist[c.state]? == best.map List.length && back.recoveryPath keys dist c.state == best
  | .trapped setup =>
    worst == some (.trapped setup) && setups.contains setup && (m.replay setup).any fun c => (exits c.state).isEmpty
  | _ => false

#guard (List.range 512).all fun mask => (List.range 8).all (conditionalCheck mask)

-- Losing eligibility cannot substitute for reaching the goal.
#guard match (graph 2).recoveryWhen keys 2 (· == 0) (· == 2) with
  | .trapped [] => true
  | _ => false

#guard match (graph 2).recoveryWhen keys 0 (· == 1) (· == 1) with
  | .cutoff => true
  | _ => false

-- The goal can be inaccessible from an unrelated branch.
#guard match (graph 6).recoveryWhen keys 2 (· == 1) (· == 1) with
  | .safe [1] _ => true
  | _ => false

#guard (graph 6).worstRecoveryWhen keys 2 (· == 1) (· == 1) == some (.longest [1] [])
#guard (graph 2).worstRecoveryWhen keys 0 (· == 1) (· == 1) == some .cutoff

-- A permitted detour is longer than the forbidden direct return.
#guard (graph 98).worstRecoveryWhen keys 2 (· == 1) (· == 0) == some (.longest [1] [2,0])
#guard (graph 106).worstRecoveryWhen keys 2 (· == 1) (· == 0)
    (fun s a _ => !(s == 1 && a == 0)) == some (.longest [1] [2,0])

-- Enumerate both legs. The goal and budget depend on the trigger state.
private def checkMiss (mask triggers : Nat) : Bool :=
  let m := graph mask
  let eligible := fun s => triggers.testBit s
  let permit := fun (s a : Nat) (_ : Change Nat Unit) => !(s == 1 && a == 0)
  let goal := fun s t : Nat => t == (s+1)%3
  let fits := fun (s limit : Nat) => paths.any fun p =>
    p.length ≤ limit && ((s :: p).zip p).all (fun pair => pair != (1,0)) &&
      (m.runFrom s p).any (fun c => goal s c.state)
  [0,1,2].all fun offset =>
    let budget := fun s => (s + offset)%3
    let first := paths.find? fun p => (m.replay p).any fun c =>
      eligible c.state && !fits c.state (budget c.state)
    m.recoveryMiss keys 2 eligible goal budget permit ==
      (first.map RouteResult.found).getD .unreachable

#guard (List.range 512).all fun mask => (List.range 8).all (checkMiss mask)

private def chain : Gamelib.System Nat Unit Unit :=
  ⟨0,fun s _ => some ⟨s+1,[]⟩⟩

-- The continuation may run past the setup horizon.
#guard chain.recoveryMiss [()] 1 (· == 1) (fun s t => t == s+3) (fun _ => 3) == .cutoff
#guard chain.recoveryMiss [()] 1 (· == 1) (fun s t => t == s+3) (fun _ => 2) == .found [()]
#guard chain.recoveryMiss [()] 0 (fun _ => true) (fun s t => t == s) (fun _ => 0) == .cutoff
#guard chain.recoveryMiss [()] 0 (fun _ => true) (fun s t => t == s+1) (fun _ => 0) == .found []
#guard chain.recoveryMiss [] 0 (fun _ => true) (fun _ _ => false) (fun _ => 5) == .found []

end RecoveryTest
