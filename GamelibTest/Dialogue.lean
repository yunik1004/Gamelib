import Gamelib.Verification.Dialogue

namespace GamelibTest.Dialogue
open Gamelib Gamelib.Dialogue

private inductive Node where
  | intro | desk | exit
  deriving DecidableEq, Hashable
private inductive Action where
  | ask | leave
  deriving DecidableEq
private inductive Key where
  | welcome | question | ask | returnPass | requestPass | goodbye
  deriving DecidableEq
private inductive Event where
  | issued | used
  deriving DecidableEq

private abbrev Row := Reply Node Bool Action Key Event
private abbrev Story := Script Node Bool Action Unit Key Unit Event
private def ask : Row :=
  ⟨.ask,.ask,.desk,[Effect.require (!·),Effect.update (fun _ => true),Effect.emit .issued]⟩
private def leave : Row :=
  ⟨.leave,.returnPass,.exit,[Effect.require id,Effect.update (fun _ => false),Effect.emit .used]⟩
private def alternate : Row :=
  ⟨.leave,.requestPass,.desk,[Effect.require (!·),Effect.update (fun _ => true)]⟩

private def story (rows : List Row) : Story where
  start := .intro
  initial := false
  page
    | .intro => .line () .welcome .desk
    | .desk => .menu () .question rows
    | .exit => .ending () .goodbye ()

private def good := story [ask,leave,alternate]
private def allActions := [Action.ask,.leave]
#guard good.keys .desk == [.question,.ask,.returnPass,.requestPass]
#guard good.choices (.desk,false) == [(.ask,.ask),(.leave,.requestPass)]
#guard good.choices (.desk,true) == [(.leave,.returnPass)]
#guard (good.step (.intro,false) (.choose .ask)).isNone
#guard (good.step (.desk,false) .advance).isNone
#guard (good.step (.exit,false) .advance).isNone
#guard good.ending? .exit == some ()
#guard good.audit allActions 0 == .cutoff
#guard good.audit allActions 5 == .unreachable
#guard good.audit [.leave] 5 == .found [.advance]
#guard good.problem? [.leave] (.desk,false) == some (.unlisted .ask)

private def path := [Input.advance,.choose Action.ask,.choose .leave]
#guard (good.system.replay path).map (·.state) == some (.exit,false)
#guard (good.system.replay path).map (·.signals) == some [.issued,.used]
#guard (good.system.replay (path ++ [.choose .ask])).isNone

private def stuck := story [ask]
#guard stuck.audit allActions 1 == .cutoff
#guard stuck.audit allActions 2 == .found [.advance,.choose .ask]
#guard stuck.problem? allActions (.desk,true) == some .empty

private def ambiguous := story [ask,leave,leave]
#guard ambiguous.audit allActions 3 == .found [.advance,.choose .ask]
#guard ambiguous.problem? allActions (.desk,true) == some (.duplicate .leave)
#guard (ambiguous.step (.desk,true) (.choose .leave)).isNone

private def failed : Row :=
  ⟨.ask,.ask,.exit,[Effect.emit .issued,Effect.update (fun _ => true),Effect.require (!·)]⟩
#guard ((story [failed]).step (.desk,false) (.choose .ask)).isNone
#guard (story [failed]).choices (.desk,false) == []
#guard ({stuck with start := .desk,initial := true} : Story).audit [] 0 == .found []

-- Each node has four possible edges, one per input and destination pair.
-- Any reachable second node in this two-node graph is one choice away.
private def options (n : Nat) := [false,true].filter fun a => n.testBit (if a then 1 else 0)

private def sample (n : Nat) : Script Bool Unit Bool Unit Unit Unit Unit where
  start := false
  initial := ()
  page b := .menu () () ((List.range 4).filterMap fun i =>
    if n.testBit (i + if b then 4 else 0) then some ⟨i ≥ 2,(),i%2 == 1,[]⟩ else none)

private def check : Bool := Id.run do
  for n in [:256] do
    for m in [:4] do
      let actions := options m
      let bad := fun (k : Nat) => k % 16 == 0 || [0,1].any fun a =>
        let active := (k / (4^a)) % 4
        active == 3 || (active != 0 && !m.testBit a)
      let expected : RouteResult (Input Bool) :=
        if bad n then .found []
        else if bad (n/16) && n.testBit 1 then .found [.choose false]
        else if bad (n/16) && n.testBit 3 then .found [.choose true]
        else .unreachable
      if (sample n).audit actions 3 != expected then return false
  return true

#guard check

end GamelibTest.Dialogue
