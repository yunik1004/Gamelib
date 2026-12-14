import Gamelib.Simulation.Reaction

namespace GamelibTest.Reaction
open Gamelib

inductive Event where
  | finish | grant | unlock | refresh | music | save
  deriving Repr, DecidableEq

private structure State where
  done : Bool := false
  balance : Nat := 0
  openArea : Bool := false
  saved : Bool := false
  deriving DecidableEq

open Event
private abbrev Rule := Gamelib.Reaction State Event Nat
private def completion : Rule := ⟨"objective",fun s e =>
  if e == finish && !s.done then some ([0],fun t =>
    some ⟨{t with done := true},[grant,unlock]⟩) else none⟩
private def reward : Rule := ⟨"reward",fun _ e =>
  if e == grant then some ([1],fun t =>
    some ⟨{t with balance := t.balance+1},[refresh]⟩) else none⟩
private def gate : Rule := ⟨"area",fun _ e =>
  if e == unlock then some ([2],fun t =>
    some ⟨{t with openArea := true},[music,save]⟩) else none⟩
private def persist : Rule := ⟨"snapshot",fun _ e =>
  if e == save then some ([3],fun t =>
    if t.openArea && t.balance == 1 then some ⟨{t with saved := true},[]⟩ else none)
  else none⟩
private def rules := [completion,reward,gate,persist]
private def base : Gamelib.System State Unit Event := ⟨{},fun s _ => some ⟨s,[finish]⟩⟩
#guard ((base.react rules 6).replay [(),()]).any fun c =>
  c.state == ⟨true,1,true,true⟩ && c.signals == [finish,grant,unlock,refresh,music,save,finish]
#guard ((base.react rules 5).step {} ()).isNone
#guard match Reaction.dispatch (reward :: rules) ⟨{},[finish]⟩ 10 with
  | .error (.conflict .grant 1 "reward" "reward") => true
  | _ => false
#guard match Reaction.dispatch rules ⟨{},[save]⟩ 1 with
  | .error (.rejected .save "snapshot") => true
  | _ => false
private def repeatEvent : Rule := ⟨"loop",fun _ e => some ([],Effect.emit e)⟩
#guard match Reaction.dispatch [repeatEvent] ⟨{},[save]⟩ 100 with
  | .error (.exhausted .save) => true
  | _ => false

end GamelibTest.Reaction
