import Gamelib.Verification.Recovery
import Gamelib.Interaction.Focus

namespace RecoveryTest
open Gamelib

private def keys := [0,1,2]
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

end RecoveryTest
