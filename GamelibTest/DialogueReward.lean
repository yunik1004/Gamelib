import Gamelib.Verification.DialogueReward

namespace GamelibTest.DialogueReward
open Gamelib Gamelib.Dialogue

private inductive Node where
  | square | clerk | paid
  deriving DecidableEq, Hashable

private inductive Choice where
  | deliver | donate | leave
  deriving DecidableEq

private inductive Signal where
  | receipt | voucher
  deriving DecidableEq

private abbrev Story := Script Node Bool Choice Unit Unit Bool Signal
private abbrev Row := Reply Node Bool Choice Unit Signal
private def actions := [Choice.deliver,.donate,.leave]
private def grant (e : Signal) := e == .voucher
private def required (paid eligible : Bool) := paid && eligible
private def pay (k : Nat) : List (Effect Bool Signal) :=
  Effect.emit .receipt :: List.replicate k (Effect.emit .voucher)

-- Both choices reach the same clerk and leave all quest flags unchanged.
private def story (first second final : Nat) : Story where
  start := .square
  initial := true
  page
    | .square => .menu () () [⟨.deliver,(),.clerk,pay first⟩,⟨.donate,(),.clerk,pay second⟩]
    | .clerk => .menu () () [⟨.leave,(),.paid,pay final⟩]
    | .paid => .ending () () true

private def missing := story 1 0 0
private def path := [Input.choose Choice.donate,.choose .leave]
#guard missing.auditReward actions grant required 1 == .cutoff
#guard missing.auditReward actions grant required 2 == .found path
#guard (missing.system.replay path).bind (missing.rewardIssue? actions grant required) ==
  some .missing
#guard (story 0 1 1).auditReward actions grant required 2 == .found path
#guard (story 1 1 0).auditReward actions grant required 4 == .unreachable
#guard ({missing with initial := false} : Story).auditReward actions grant required 4 == .unreachable
#guard (story 0 0 0).auditReward actions grant (fun _ _ => false) 4 == .unreachable
#guard ({missing with start := .paid} : Story).auditReward actions grant required 0 == .found []
#guard missing.auditReward [.deliver,.leave] grant required 0 == .found []
#guard (missing.system.replay []).bind (missing.rewardIssue? [.deliver,.leave] grant required) ==
  some (.menu (.unlisted .donate))
private def line : Story :=
  { missing with page := fun n => if n == .square then .line () () .paid else missing.page n }
#guard line.auditReward [] grant required 1 == .found [.advance]

private def menu (rows : List Row) : Story :=
  { missing with page := fun n => if n == .square then .menu () () rows else missing.page n }
private def repeatable : Row := ⟨.deliver,(),.square,pay 1⟩
private def loop := menu [repeatable]
private def twice := [Input.choose Choice.deliver,.choose .deliver]
#guard loop.auditReward actions grant required 2 == .found twice
#guard (loop.system.replay twice).bind (loop.rewardIssue? actions grant required) ==
  some .duplicate
#guard (menu [repeatable,repeatable]).auditReward actions grant required 0 == .found []
#guard (menu [{repeatable with effects := []}]).auditReward actions grant required 1 == .unreachable

private def broken : Story :=
  { missing with page := fun n => if n == .clerk then .menu () () [] else (story 2 2 0).page n }
#guard (broken.system.replay [.choose .deliver]).bind (broken.rewardIssue? actions grant required) ==
  some (.menu .empty)

-- The two audits check the same menus, including choices absent from the input list.
private def menusOnly (d : Story) (allowed : List Choice) :=
  d.auditReward allowed (fun _ => false) (fun _ _ => false) 2
#guard [menu [],menu [repeatable,repeatable],broken,missing,loop].all fun d =>
  [actions,[.deliver,.donate],[]].all fun allowed =>
    menusOnly d allowed == d.audit allowed 2
#guard menusOnly missing [.deliver,.donate] == .found [.choose .deliver]

-- Both one-step paths reach the empty menu. Reversing the supplied input order
-- changes which path the basic audit returns.
#guard broken.audit [.donate,.deliver] 2 == .found [.choose .donate]
#guard menusOnly broken [.donate,.deliver] == .found [.choose .deliver]

-- A rejected reply emits nothing, including effects before its failed guard.
private def rolledBack : Row := ⟨.donate,(),.square,pay 2 ++ [Effect.require (!·)]⟩
private def settle : Row := ⟨.deliver,(),.paid,pay 1⟩
#guard (menu [rolledBack,settle]).auditReward [.deliver] grant required 3 == .unreachable

private def inspect (d : Story) := d.inspectReward actions grant required
#guard inspect missing [] == .passed ((.square,true),0)
#guard inspect missing [.choose .deliver,.choose .leave] == .passed ((.paid,true),1)
#guard inspect {missing with start := .paid} [.advance] == .opening ((.paid,true),0) .missing
#guard inspect (menu [rolledBack,settle]) [.choose .donate,.choose .deliver] ==
  .rejected 0 ((.square,true),0) (.choose .donate)
#guard inspect missing [.choose .deliver,.advance,.choose .leave] ==
  .rejected 1 ((.clerk,true),1) .advance
#guard inspect missing (path ++ [.advance]) ==
  .failed 1 ((.clerk,true),0) (.choose .leave) ((.paid,true),0) [.receipt] .missing
#guard inspect loop (twice ++ [.choose .deliver]) ==
  .failed 1 ((.square,true),1) (.choose .deliver) ((.square,true),2) [.receipt,.voucher] .duplicate
#guard inspect (story 0 3 0) path ==
  .failed 0 ((.square,true),0) (.choose .donate) ((.clerk,true),2)
    [.receipt,.voucher,.voucher,.voucher] .duplicate
#guard inspect broken path ==
  .failed 0 ((.square,true),0) (.choose .donate) ((.clerk,true),2)
    [.receipt,.voucher,.voucher] (.menu .empty)

-- Compare shortest fault depth against raw grant counts for both paths.
private def agrees (left right final : Nat) :=
  let expected := if left > 1 || right > 1 then some 1 else
    if left + final != 1 || right + final != 1 then some 2 else none
  match (story left right final).auditReward actions grant required 4 with
  | .found xs => expected == some xs.length
  | .unreachable => expected.isNone
  | _ => false

#guard (List.range 4).all fun a => (List.range 4).all fun b => (List.range 4).all (agrees a b)

end GamelibTest.DialogueReward
