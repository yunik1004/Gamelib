import Gamelib.Verification.Mounts.Slots
import Gamelib.Verification.ReplayAudit.Changes
import Gamelib.Verification.Mounts.Ledger
import Gamelib.Presentation.Representation.Basic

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

-- A path change moves the error even when the invalid tint stays the same.
#guard (ReplayAudit.changes invalid.audit).timeline game [false,true] ==
  [.failed 0 0 false 1 []
    ⟨[.atPath "body" ["right"] (.rejected "lamp" (.palette [1,2]))],
     [.atPath "body" ["left"] (.rejected "lamp" (.palette [1,2]))]⟩]
#guard (ReplayAudit.regressions invalid.audit).findIssue game keys 1 == .found [false]
#guard (ReplayAudit.regressions plan.audit).findIssue game keys 2 == .unreachable
#guard plan.findIssue game keys 2 == .found [false,false]

private def assetIssue : MountIssue String String Rule → String ⊕ MountIssue String String Rule
  | .atPath _ _ (.rejected id (.palette _)) => .inl id
  | issue => .inr issue

-- The same palette violation moves with the lamp. A second copy of the rule
-- introduces one extra occurrence whose full diagnostic names the new hand.
#guard (ReplayAudit.changesBy assetIssue invalid.audit).timeline game [false,true] == []
private def repeated : Plan := {invalid with
  rules := fun s =>
    if s == 2 then plan.rules s ++ plan.rules s else plan.rules s}
#guard (ReplayAudit.regressionsBy assetIssue repeated.audit).findIssue game keys 2 ==
  .found [false,true]
#guard (ReplayAudit.regressionsBy assetIssue repeated.audit).inspect game [false,true] ==
  .failed 1 1 true 2 [true] [.atPath "body" ["right"] (.rejected "lamp" (.palette [1,2]))]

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

-- The ID error occurs on every move. Only the second move changes tint.
private def multiple : Plan := {plan with
  changes := fun s _ out => [⟨location s,location out.state,
    [.different .id,.same .color,.same .color]⟩]}
private abbrev Problem := MountChangeIssue String String Rule VisualRelation
private def tintChange : Problem → Option String
  | .comparison (.rejected _ _ _ id (.same .color)) => some id
  | _ => none
private def tints := multiple.fullAudit.filterEach tintChange

#guard (multiple.replayAudit.filterMap tintChange).findIssue game keys 3 == .unreachable
#guard tints.findIssue game keys 1 == .cutoff
#guard tints.findIssue game keys 2 == .found [false,true]
#guard tints.timeline game [false,true,false] ==
  [.failed 1 1 true 2 [true] ["lamp","lamp"],.rejected 2 2 false]
#guard tints.timeline game [true,false] == [.rejected 0 0 true]

private def badPose : Plan := {multiple with
  rules := fun s => [⟨"body",[slot s],[.geometry "orb",.palette [3]],none⟩]}
private def paletteOnly : Problem → Option String
  | .before (.atPath _ _ (.rejected _ (.palette _))) => some "old"
  | .after (.atPath _ _ (.rejected _ (.palette _))) => some "new"
  | _ => none

#guard (badPose.fullAudit.filterEach paletteOnly).findIssue game [] 0 == .found []
#guard (badPose.fullAudit.filterEach paletteOnly).timeline game [false] ==
  [.opening 0 ["old"],.failed 0 0 false 1 [] ["old","new"]]
-- A rejected snapshot prevents comparisons even if the filter skips its errors.
#guard (badPose.fullAudit.filterEach tintChange).findIssue game keys 3 == .unreachable
#guard swapped.fullAudit.diagnose game [false] ==
  some [.comparison (.missingLeft (location 1) (location 0)),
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
      if candidate.fullAudit.findIssue game keys 2 != .found expected then return false
      let selected := candidate.fullAudit.filterEach tintChange
      let changed : RouteResult Bool :=
        if tint 0 != 3 && tint 1 != 3 && tint 0 != tint 1 then .found [false]
        else if tint 1 != 3 && tint 2 != 3 && tint 1 != tint 2 then .found [false,false]
        else .unreachable
      if selected.findIssue game keys 2 != changed then return false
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

private def hidden : Plan := {plan with
  rules s := [⟨"body",[slot s],[.geometry "lantern"],some ["top"]⟩]
  parts s :=
    [⟨⟨"body","",⟨"body","cloth",0⟩⟩,[⟨slot s,"lamp"⟩,⟨"back","bag"⟩]⟩,
     ⟨⟨"bag","",⟨"bag","cloth",0⟩⟩,if s == 0 then [] else [⟨"pocket","lamp"⟩]⟩,
     ⟨⟨"lamp","",⟨"lantern","glass",1⟩⟩,[⟨"top","lid"⟩]⟩,
     ⟨⟨"lid","",⟨"cover","metal",0⟩⟩,[]⟩,
     ⟨⟨"spare","",⟨"lantern","glass",1⟩⟩,[]⟩]}

private def allLamps := hidden.attachmentLedger (fun _ => "body")
  (fun a => if a.content.geometry == "lantern" then some a.id else none) (fun _ => [])

#guard (stock hidden).diagnose game [false] == none
#guard hidden.diagnose game [false] == none
#guard allLamps.items 0 == ["lamp"]
#guard allLamps.items 1 == ["lamp","lamp"]
#guard (hidden.replayAudit.combine (allLamps.audit ["lamp"])).findIssue game keys 1 ==
  .found [false]
#guard allLamps.diagnose game [false] == some (.count "lamp" 1 2)
#guard (hidden.attachmentLedger (fun _ => "body") (some ∘ Asset.id) (fun _ => [])).items 1 ==
  ["lamp","lid","bag","lamp","lid"]
#guard ((hidden.parts 1).attachmentPaths "missing").isEmpty
#guard ((hidden.parts 1).attachmentPaths "lid").isEmpty
#guard ((hidden.parts 1).attachmentPaths "bag").map MountPath.path ==
  [["pocket"],["pocket","top"]]

-- The lantern moves between hands. The second move changes its color.
private abbrev Requirement := SlotExpectation String String Nat
private def tint (asset : Asset String Look) := asset.content.color
private def expectHand (name : String) (color : Option Nat) : Requirement :=
  ⟨⟨"body",[]⟩,name,color⟩
private def expected (s : Nat) : List Requirement :=
  [expectHand (if s == 0 then "right" else "left") none,expectHand (slot s) (some 1)]

#guard Assembly.findSlotIssue plan.parts tint expected game keys 1 == .cutoff
#guard Assembly.findSlotIssue plan.parts tint expected game keys 2 ==
  .found [false,true] 2 (expectHand "right" (some 1),.mismatch 1 (some 1) (some 2))
#guard Assembly.findSlotIssue plan.parts tint expected game [false,true] 2 ==
  .found [false,false] 2 (expectHand "right" (some 1),.mismatch 1 (some 1) (some 2))
#guard Assembly.findSlotIssue plan.parts tint expected game [true] 3 == .unreachable
#guard Assembly.findSlotIssue plan.parts tint (fun _ => []) game keys 3 == .unreachable
#guard Assembly.findSlotIssue broken.parts tint expected game keys 1 ==
  .found [false] 1 (expectHand "left" none,.broken 0 (.missingPart "body"))

-- A required empty slot can fail at depth zero. A missing parent also fails
-- when the final slot is meant to be empty.
private def nested : Requirement := ⟨⟨"body",["right"]⟩,"lens",none⟩
#guard Assembly.findSlotIssue plan.parts tint (fun _ => [expectHand "left" none,nested]) game [] 0 ==
  .found [] 0 (expectHand "left" none,.mismatch 0 none (some 1))
#guard Assembly.findSlotIssue plan.parts tint (fun _ => [nested]) game [] 0 ==
  .found [] 0 (nested,.broken 0 (.missingSlot "body" "right"))

-- Compare every ordered triple (including duplicates) to the full report.
private def matchesReport (s : Nat) (rs : List Requirement) : Bool :=
  let parts := plan.parts s
  let expectedPair := (parts.slotIssues tint rs).head?.bind fun issue =>
    rs[issue.index]?.map fun req => (req,issue)
  parts.firstSlotFailure? tint rs == expectedPair &&
    parts.index.firstSlotFailure? tint rs == expectedPair

private def checks := [nested,expectHand "left" none,expectHand "right" none,
  expectHand "left" (some 1),expectHand "right" (some 2)]
#guard [0,1,2].all fun s => checks.all fun a =>
  checks.all fun b => checks.all fun c => matchesReport s [a,b,c]

-- The final failure keeps the original requirement after a long passing prefix.
#guard (plan.parts 0).firstSlotFailure? tint
    (List.replicate 100000 (expectHand "right" none) ++ [nested]) ==
  some (nested,.broken 100000 (.missingSlot "body" "right"))

-- Search order breaks ties. The indexed search must also preserve cutoffs
-- and exclusions when some inputs are unavailable.
#guard [plan,broken].all fun p =>
  [keys,[false,true],[false],[true],[]].all fun actions =>
    (List.range 4).all fun n =>
      Assembly.Index.findSlotIssue (fun s => (p.parts s).index) tint expected game actions n ==
        Assembly.findSlotIssue p.parts tint expected game actions n

-- States 1 and 2 share the same links. Reusing state 1's original index
-- hides the new tint, while updating just the payload finds the failure.
private def beforeTint := (plan.parts 1).index
private def afterTint := beforeTint.mapContent fun id look =>
  if id == "lamp" then {look with color := 2} else look

#guard beforeTint.firstSlotFailure? tint (expected 2) == none
#guard afterTint.firstSlotFailure? tint (expected 2) ==
  some (expectHand "right" (some 1),.mismatch 1 (some 1) (some 2))
#guard Assembly.Index.findSlotIssue (fun s => if s == 0 then (plan.parts 0).index else beforeTint)
    tint expected game keys 3 == .unreachable
#guard Assembly.Index.findSlotIssue
    (fun s => if s == 0 then (plan.parts 0).index else if s == 1 then beforeTint else afterTint)
    tint expected game keys 3 == Assembly.findSlotIssue plan.parts tint expected game keys 3

-- Duplicate slot and asset declarations keep the first lookup result.
private def duplicateParts : Assembly Nat Nat Nat :=
  [⟨⟨0,"",0⟩,[⟨1,2⟩,⟨1,3⟩]⟩,⟨⟨2,"",4⟩,[]⟩,⟨⟨2,"",5⟩,[]⟩]
#guard duplicateParts.index.firstSlotFailure? Asset.content [⟨⟨0,[]⟩,1,some 4⟩] == none

-- Reuse one index across states. Only the last requirement changes.
private def manySlots (n : Nat) : Bool :=
  let ids := List.range n
  let parts : Assembly Nat Nat Unit :=
    ⟨⟨n,"",()⟩,ids.map fun i => ⟨i,i⟩⟩ :: ids.map fun i => ⟨⟨i,"",()⟩,[]⟩
  let idx := parts.index
  let ok : List (SlotExpectation Nat Nat Nat) := ids.map fun i => ⟨⟨n,[]⟩,i,some i⟩
  let bad : SlotExpectation Nat Nat Nat := ⟨⟨n,[]⟩,n-1,none⟩
  let requirements := fun s => if s == 2 then ok ++ [bad] else ok
  Assembly.Index.findSlotIssue (fun _ => idx) Asset.id requirements game keys 2 ==
    .found [false,true] 2 (bad,.mismatch n none (some (n-1)))

#guard manySlots 20000

end GamelibTest.Mounts
