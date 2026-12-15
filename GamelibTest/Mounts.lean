import Gamelib.Verification.Mounts

namespace GamelibTest.Mounts
open Gamelib

private abbrev Look := Visual String String Nat
private abbrev Rule := VisualRule String String String Nat
private abbrev Plan := MountPlan Nat Bool Bool String String Look Rule VisualRelation

private def slot (s : Nat) := if s == 0 then "left" else "right"
private def lamp (s tint : Nat) : Assembly String String Look :=
  [⟨⟨"body","",⟨"body","cloth",0⟩⟩,[⟨slot s,"lamp"⟩]⟩,
   ⟨⟨"lamp","",⟨"lantern","glass",tint⟩⟩,[]⟩]

private def game : System Nat Bool Bool where
  initial := 0
  step s change :=
    if s == 0 && !change then some ⟨1,[]⟩
    else if s == 1 then some ⟨2,[change]⟩ else none

private def location (s : Nat) : MountPath String String := ⟨"body",[slot s]⟩
private def plan : Plan where
  parts s := lamp s (if s == 2 then 2 else 1)
  accept := VisualRule.accepts
  compare := VisualRelation.accepts
  rules s := [⟨"body",[slot s],[.geometry "lantern",.palette [1,2]],some []⟩]
  changes s _ out := [⟨location s,location out.state,
    [.same .id,if out.signals == [true] then .different .color else .same .color]⟩]

private def keys := [true,false]
#guard (List.range 3).all fun s => (plan.audit s).isEmpty
#guard plan.findIssue game keys 1 == .cutoff
#guard plan.findIssue game keys 2 == .found [false,false]
#guard plan.diagnose game [false,false] ==
  some (.comparison (.rejected (location 1) (location 2) "lamp" "lamp" (.same .color)))
#guard plan.diagnose game [false,true] == none
#guard plan.diagnose game [true,false,false] == none
#guard plan.findIssue game [true] 4 == .unreachable
#guard plan.auditStep 0 false ⟨1,[]⟩ == []
#guard plan.auditStep 1 false ⟨2,[true]⟩ == []

private def invalid : Plan := {plan with parts := fun s => lamp s 3}
#guard invalid.findIssue game keys 0 == .found []
#guard invalid.diagnose game [] ==
  some (.before (.atPath "body" ["left"] (.rejected "lamp" (.palette [1,2]))))
#guard (invalid.auditStep 0 false ⟨1,[true]⟩).length == 2

private def broken : Plan := {plan with
  parts := fun s => if s == 1 then [] else plan.parts s}
#guard broken.findIssue game keys 1 == .found [false]
#guard broken.diagnose game [false] ==
  some (.after (.atPath "body" ["right"] (.missingPart "body")))

private def swapped : Plan := {plan with
  changes := fun s _ out => [⟨location out.state,location s,[]⟩]}
#guard swapped.auditStep 0 false ⟨1,[]⟩ ==
  [.comparison (.missingLeft (location 1) (location 0)),
   .comparison (.missingRight (location 1) (location 0))]

private def cycle : Plan := {plan with
  parts := fun _ => [⟨⟨"body","",⟨"body","cloth",0⟩⟩,[⟨"left","body"⟩]⟩]}
#guard cycle.findIssue game [] 0 == .found []

-- Compare all three-tint assignments and all placements for the three
-- snapshots against the transition rules computed directly from the inputs.
private def compare : Bool := Id.run do
  for colors in [:27] do
    let tint := fun (s : Nat) => 1 + colors / 3^s % 3
    for slots in [:8] do
      let side := fun (s : Nat) => (slots.testBit s).toNat
      let candidate : Plan := {plan with
        parts := fun s => lamp (side s) (tint s)
        rules := fun s => plan.rules (side s)
        changes := fun s a out => plan.changes (side s) a ⟨side out.state,out.signals⟩}
      let expected : List Bool :=
        if tint 0 == 3 then []
        else if tint 1 != tint 0 then [false]
        else if tint 2 == 3 || tint 1 == tint 2 then [false,true]
        else [false,false]
      if candidate.findIssue game keys 2 != .found expected then return false
  return true

#guard compare
#guard plan.findIssue {game with step := fun s a => if s == 1 && !a then none else game.step s a}
  keys 3 == .unreachable

private def hands := [location 0,location 1,location 0]
private def copied : Plan := {plan with
  parts := fun s => if s == 1 then
    [⟨⟨"body","",⟨"body","cloth",0⟩⟩,[⟨"left","lamp"⟩,⟨"right","lamp"⟩]⟩,
     ⟨⟨"lamp","",⟨"lantern","glass",1⟩⟩,[]⟩]
    else plan.parts s}

private def stock (p : Plan) := p.ledger (fun _ => hands) Asset.id (fun _ => [])

#guard (stock plan).items 0 == ["lamp"]
#guard (stock plan).items 1 == ["lamp"]
#guard (stock plan).findIssue game keys 3 == .unreachable
#guard copied.auditStep 0 false ⟨1,[]⟩ == []
#guard (stock copied).items 1 == ["lamp","lamp"]
#guard (stock copied).findIssue game keys 3 == .found [false]
#guard (stock copied).diagnose game [false] == some (.count "lamp" 1 2)
#guard (stock broken).diagnose game [false] == some (.count "lamp" 1 0)
#guard (plan.ledger (fun _ => hands) (fun a => (a.id,a.content.color)) (fun _ => [])).diagnose
  game [false,true] == some (.count ("lamp",1) 1 0)

private def combined (p : Plan) (opening : List String) :=
  p.replayAudit.combine ((stock p).audit opening)

#guard (combined plan []).findIssue game keys 0 == .found []
#guard (combined plan []).diagnose game [] == some (.inr (.count "lamp" 0 1))
#guard (combined plan ["lamp","lamp"]).diagnose game [] == some (.inr (.count "lamp" 2 1))
#guard (combined copied ["lamp"]).findIssue game keys 3 == .found [false]
#guard (combined copied ["lamp"]).diagnose game [false,false] == some (.inr (.count "lamp" 1 2))
#guard (combined broken ["lamp"]).diagnose game [false] ==
  some (.inl (.after (.atPath "body" ["right"] (.missingPart "body"))))
#guard (combined invalid []).diagnose game [] ==
  some (.inl (.before (.atPath "body" ["left"] (.rejected "lamp" (.palette [1,2])))))
#guard (combined plan ["lamp"]).findIssue game keys 3 == .found [false,false]
#guard (combined plan ["lamp"]).findIssue
  {game with step := fun s a => if s == 1 && !a then none else game.step s a}
  keys 3 == .unreachable

end GamelibTest.Mounts
