import Gamelib.Verification.Activation
import Gamelib.Simulation.Dialogue

namespace GamelibTest.Activation
open Gamelib

private abbrev State := Bool × Bool
private abbrev Action := Dialogue.Input Bool
private abbrev Plan := FocusPlan Nat State String Action

-- Asking unlocks a second reply on the same page.
private def talk : Dialogue.Script Bool Bool Bool Unit Nat Unit Nat where
  start := false
  initial := false
  page
    | false => .menu () 1 [
        ⟨false,2,false,[Effect.update (fun _ => true),Effect.emit 17]⟩,
        ⟨true,3,true,[Effect.require id,Effect.emit 23]⟩]
    | true => .ending () 4 ()

private def game := talk.system
private def required (s : State) := (talk.choices s).map fun row => Dialogue.Input.choose row.1
private def panel : Panel Nat State Unit Action where
  viewport := ⟨0,0,80,40⟩
  widgets := [
    {id := 0, frame := ⟨0,0,40,40⟩, handle := fun _ _ => none},
    {id := 1, frame := ⟨40,0,40,40⟩, visible := fun s => s.2 && !s.1, handle := fun _ _ => none}]

private def pad : Plan where
  moves _ := [⟨0,"down",1⟩,⟨1,"up",0⟩]
  activate _ i k := if k == "ok" then some (.choose (i == 1)) else none
  restore _ _ _ _ := 0

private def keys := ["up","down","ok"]
private def unlocked := (false,true)
private def check (plan : Plan) (device : List String) (limit : Nat) :=
  (panel.controller game plan 0).toOption.map fun ui =>
    panel.auditActions game plan device required ui limit

#guard panel.activationPath game pad keys game.initial 0 (.choose false) == .found ["ok"]
#guard panel.activationPath game pad keys game.initial 0 (.choose true) == .unreachable
#guard panel.activationPath game pad keys unlocked 0 (.choose true) == .found ["down","ok"]
#guard panel.activationPath game pad keys unlocked 1 (.choose false) == .found ["up","ok"]
#guard panel.activationPath game pad [] unlocked 1 (.choose true) == .unreachable
#guard panel.activationPath game pad keys unlocked 0 .advance == .unreachable
#guard check pad keys 3 == some .unreachable
#guard check pad ["ok"] 0 == some .cutoff
#guard check pad ["ok"] 1 == some (.found ["ok"])
#guard check pad ["down","ok"] 2 == some (.found ["ok","down"])
#guard panel.activationGap? game pad ["down","ok"] required (unlocked,1) ==
  some (.choose false,.unreachable)
#guard check pad ["up","down"] 0 == some (.found [])
#guard ((panel.controller game pad 0).toOption.bind fun ui =>
  (ui.replay ["ok","down","ok"]).map fun c => (c.state,c.signals)) ==
    some (((true,true),0),[17,23])

-- Movement shadows activation, even when the movement target is hidden.
private def shadow : Plan := {pad with moves := fun _ => [⟨0,"ok",1⟩]}
#guard check shadow keys 0 == some (.found [])
#guard panel.activationPath game shadow keys unlocked 0 (.choose false) == .unreachable

-- The exit action would leave focus on a widget hidden by the ending.
private def stale : Plan := {pad with restore := fun _ i _ _ => i}
#guard check stale keys 1 == some (.found ["ok"])
#guard panel.activationPath game stale keys unlocked 0 (.choose true) == .unreachable

-- A direct binding beats the route through a second widget.
private def direct : Plan := {pad with
  activate := fun s i k => if k == "exit" then some (.choose true) else pad.activate s i k}
#guard panel.activationPath game direct (keys ++ ["exit"]) unlocked 0 (.choose true) ==
  .found ["exit"]

-- Each of two keys on each widget either does nothing, moves to widget
-- zero or one, or activates one of the two replies. A shortest route needs
-- at most one move because there are only two focus positions.
private def compare : Bool := Id.run do
  for code in [:625] do
    let op := fun (i : Nat) (k : String) => code / 5^(2*i + if k == "x" then 0 else 1) % 5
    let device := ["x","y"]
    let moves := ([0,1] : List Nat).flatMap fun i => device.filterMap fun k =>
      if op i k == 1 || op i k == 2 then some (i,k,op i k - 1) else none
    let config : Plan := {
      moves := fun _ => moves.map fun (i,k,j) => ⟨i,k,j⟩
      activate := fun _ i k =>
        if op i k < 3 then none else some (.choose (op i k == 4))
      restore := fun _ _ _ _ => 0 }
    for i in [:2] do
      for k in device do
        let want : KeyOutcome Nat Action := match op i k with
          | 0 => .error .unbound
          | 1 => .move 0
          | 2 => .move 1
          | n => .activate (.choose (n == 4)) 0
        if panel.keyOutcome game config (unlocked,i) k != want then return false
      for a in [false,true] do
        let button := fun n => device.any fun k => op n k == (if a then 4 else 3)
        let directHit := button i
        let viaOther := (device.any fun k => op i k == 2-i) && button (1-i)
        match panel.activationPath game config device unlocked i (.choose a) with
        | .found path =>
          if !directHit && !viaOther then return false
          if path.length != (if directHit then 1 else 2) then return false
          let some ui := (panel.controller game config 0).toOption | return false
          let some result := ui.runFrom (unlocked,i) path | return false
          if result.signals != [if a then 23 else 17] then return false
        | .unreachable => if directHit || viaOther then return false
        | _ => return false
  return true

#guard compare

#guard (panel.actionSequence game pad 0 keys [.choose false,.choose true] 3).toOption ==
  some (.found ["ok","down","ok"])
#guard (panel.actionSequence game pad 0 keys [.choose true] 4).toOption == some .unreachable
#guard (panel.actionSequence game pad 0 keys [] 0).toOption == some (.found [])
#guard (panel.actionSequence game pad 1 keys [] 0).toOption == none
#guard ((panel.actionLog game pad 0).replay ["ok","down","ok"]).map (·.signals) ==
  some [.choose false,.choose true]

-- The shortcut leaves focus two moves away. Both actions have identical
-- game effects, so checking the final state or event log cannot distinguish them.
private def quiet : System Unit Bool Unit := ⟨(),fun _ _ => some ⟨(),[]⟩⟩
private def strip : Panel Nat Unit Unit Bool where
  viewport := ⟨0,0,90,30⟩
  widgets := (List.range 3).map fun i =>
    {id := i,frame := ⟨30*i,0,30,30⟩,handle := fun _ _ => none}
private def menu : FocusPlan Nat Unit String Bool where
  moves _ := [⟨2,"right",0⟩,⟨0,"right",1⟩]
  activate _ i k :=
    if k == "open" && i != 2 then some false
    else if k == "run" && i == 1 then some true else none
  restore _ i _ _ := if i == 0 then 2 else i
private def buttons := ["open","run","right"]

#guard strip.activationPath quiet menu buttons () 0 false == .found ["open"]
#guard (strip.actionSequence quiet menu 0 buttons [false,true] 2).toOption == some .cutoff
#guard (strip.actionSequence quiet menu 0 buttons [false,true] 4).toOption ==
  some (.found ["right","open","run"])
#guard (strip.actionSequence quiet menu 0 buttons [true,true] 3).toOption ==
  some (.found ["right","run","run"])
#guard (strip.actionSequence quiet menu 0 ["open","run"] [false,true] 8).toOption ==
  some .unreachable
#guard ((strip.actionLog quiet menu 0).replay ["open","right","right","run"]).map (·.signals) ==
  some [false,true]

-- Both actions leave the state and events unchanged. The key must dispatch
-- the specified action and restore the specified widget.
private def behavior (_ : Unit) (i : Nat) : List (String × KeyOutcome Nat Bool) :=
  match i with
  | 0 => [("right",.move 1),("open",.activate false 2),("run",.error .unbound)]
  | 1 => [("run",.activate true 1)]
  | _ => [("right",.move 0)]

private def swapped := {menu with activate := fun s i k =>
  if k == "run" && i == 1 then some false else menu.activate s i k}

#guard (strip.diagnoseKeyMismatch quiet menu behavior 0 buttons 2).toOption == some .unreachable
#guard (strip.diagnoseKeyMismatch quiet swapped behavior 0 buttons 0).toOption == some .cutoff
#guard (strip.diagnoseKeyMismatch quiet swapped behavior 0 ["right"] 1).toOption ==
  some (.found ["right"] ((),1) ⟨"run",.activate true 1,.activate false 1⟩)
#guard (strip.diagnoseKeyMismatch quiet swapped behavior 0 ["open"] 2).toOption == some .unreachable
#guard strip.diagnoseKeyMismatch quiet menu behavior 5 [] 0 matches .error (.unavailable 5)
#guard strip.firstKeyMismatch quiet menu (fun _ _ => [("right",.move 1),("right",.move 0),
    ("open",.activate true 0)]) ((),0) == some ⟨"right",.move 0,.move 1⟩
#guard strip.firstKeyMismatch quiet menu (fun _ _ => [("open",.activate false 0)]) ((),0) ==
  some ⟨"open",.activate false 0,.activate false 2⟩
#guard panel.keyOutcome game shadow (game.initial,0) "ok" == .error (.blockedMove 1)
#guard panel.keyOutcome game stale (unlocked,1) "ok" == .error (.lostFocus 1)
#guard panel.keyOutcome game pad (game.initial,1) "ok" == .error (.unavailable 1)
#guard panel.keyOutcome game direct (game.initial,0) "exit" == .error .rejected
#guard panel.keyOutcome game shadow (unlocked,0) "ok" == .move 1

-- Only the final press contributes signals, even when unlocking the reply
-- already emitted a cue during setup.
private def response (a : Action) (out : Change State Nat) := (a,out.state,out.signals)

private def ending (s : State) (i : Nat) :
    List (String × KeyOutcome Nat (Action × State × List Nat)) :=
  if s == unlocked && i == 1 then [("ok",.activate (.choose true,(true,true),[23]) 0)]
  else []

private def auditEnding (model : System State Action Nat) (depth : Nat) :=
  (panel.diagnoseKeyMismatchBy model pad response ending 0 keys depth).toOption

private def silent := game.mapSignals (fun _ => ([] : List Nat))

#guard auditEnding game 3 == some .unreachable
#guard auditEnding silent 1 == some .cutoff
#guard auditEnding silent 2 == some (.found ["ok","down"] (unlocked,1)
  ⟨"ok",.activate (.choose true,(true,true),[23]) 0,.activate (.choose true,(true,true),[]) 0⟩)
#guard panel.keyOutcomeBy game pad response (unlocked,0) "down" == .move 1
#guard panel.keyOutcomeBy game stale response (unlocked,1) "ok" == .error (.lostFocus 1)
#guard panel.diagnoseKeyMismatchBy game pad response ending 1 keys 3 matches .error (.unavailable 1)

private def paired := game.mapSignals (fun n => [n,42])
#guard panel.firstKeyMismatchBy paired pad (fun _ out => out.signals)
  (fun _ _ => [("ok",.activate [23,42] 0),("ok",.activate [42,23] 0)]) (unlocked,1) ==
    some ⟨"ok",.activate [42,23] 0,.activate [23,42] 0⟩
#guard panel.firstKeyMismatchBy game pad (fun _ out => out.state)
  (fun _ _ => [("ok",.activate unlocked 0)]) (unlocked,1) ==
    some ⟨"ok",.activate unlocked 0,.activate (true,true) 0⟩

-- Only the first reply can be confirmed on a device with no arrow keys.
#guard (panel.actionLog game pad 0).diagnoseSignals [.choose false,.choose true] ["ok"] 5
  (fun _ => true) == .blocked 1 ["ok"]
#guard (panel.actionLog game pad 0).diagnoseSignals [.choose false,.choose true] keys 2
  (fun _ => true) == .cutoff 1 ["ok"]
#guard (panel.actionLog game pad 0).diagnoseSignals [.choose false] keys 3
  (fun x => x.2 == 1) == .matched ["ok","down"]

end GamelibTest.Activation
