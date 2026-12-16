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

private def loopParts : Assembly Nat Nat Unit := [⟨⟨0,"",()⟩,[⟨0,0⟩,⟨1,0⟩]⟩]
#guard (loopParts.attachmentPaths 0).isEmpty

-- Each slot is empty or points to a higher numbered part.
private def graph (code : Nat) : Assembly Nat Bool Unit :=
  (List.range 4).map fun i =>
    let base := 4 - i
    let digits := code / [1,16,144,576][i]!
    ⟨⟨i,"",()⟩,[false,true].filterMap fun side =>
      let offset := (if side then digits / base else digits) % base
      if offset == 0 then none else some ⟨side,i + offset⟩⟩

private def candidates : Nat → List (List Bool)
  | 0 => []
  | n+1 => [false,true].flatMap fun b => [b] :: (candidates n).map (b :: ·)

#guard Id.run do
  for code in [:576] do
    let parts := graph code
    for root in [:4] do
      let expected := (candidates 3).filter fun path => (parts.resolve root path).isSome
      if (parts.attachmentPaths root).map MountPath.path != expected then return false
  return true

private abbrev Party := MountPlan Nat Bool Bool String String Unit Unit Unit
private def party : Party where
  parts s :=
    [⟨⟨"ada","",()⟩,if s == 0 then [⟨"hand","lamp"⟩] else []⟩,
     ⟨⟨"bo","",()⟩,if s == 1 then [⟨"hand","lamp"⟩] else []⟩,
     ⟨⟨"lamp","",()⟩,[]⟩]
  accept _ _ := true
  rules _ := []
  compare _ _ _ := true
  changes _ _ _ := []

private def owners (_ : Nat) := ["ada","bo","ada"]
private def identify (a : Asset String Unit) := some a.id
private def costs (paid : Bool) : List (Exchange String) :=
  if paid then [⟨[("lamp",1)],[]⟩] else []
private def checkParty (p : Party) := p.attachmentAudit owners identify costs ["lamp"]

#guard (party.pooledLedger owners identify costs).items 0 == ["lamp"]
#guard (checkParty party).diagnose game [false,true] == none
#guard (checkParty party).diagnose game [false,false] == some (.inr (.count "lamp" 1 0))
#guard (checkParty party).findIssue game keys 2 == .found [false,false]
#guard (checkParty party).findIssue
  {game with step := fun s a => if s == 1 && !a then none else game.step s a}
  keys 3 == .unreachable

private def vanished : Party := {party with
  parts s := (party.parts s).filter fun p => s != 2 || p.asset.id != "bo"}
#guard (vanished.pooledLedger owners identify costs).diagnose game [false,true] == none
#guard (checkParty vanished).diagnose game [false,true] ==
  some (.inl (.after (.atPath "bo" [] (.missingPart "bo"))))
#guard (checkParty vanished).diagnose game [false,false] ==
  some (.inl (.after (.atPath "bo" [] (.missingPart "bo"))))
#guard (vanished.attachmentAudit owners identify costs []).findIssue
  {game with initial := 2} [] 0 == .found []
#guard (party.attachmentAudit owners identify costs []).findIssue
  {game with initial := 2} [] 0 == .unreachable

private def bothHold : Party := {party with
  parts _ := (party.parts 0).take 1 ++ (party.parts 1).drop 1}
#guard (checkParty bothHold).diagnose game [] == some (.inr (.count "lamp" 1 2))
#guard (party.attachmentAudit (fun s => [if s == 0 then "ada" else "bo"]) identify costs
  ["lamp"]).diagnose game [false,true] == none

private def roster (present held : Nat) : MountPlan Unit Unit Unit Nat Nat Unit Unit Unit where
  parts _ := [⟨⟨4,"",()⟩,[]⟩] ++ ((List.range 4).filter present.testBit).map fun i =>
    ⟨⟨i,"",()⟩,if held.testBit i then [⟨0,4⟩] else []⟩
  accept _ _ := true
  rules _ := []
  compare _ _ _ := true
  changes _ _ _ := []

private def idle : System Unit Unit Unit := ⟨(),fun _ _ => none⟩

-- Compare all four-owner masks with a direct count, including repeated owners.
#guard Id.run do
  for present in [:16] do
    for held in [:16] do
      for required in [:16] do
        let owners := (List.range 4).filter required.testBit
        let expected := (owners.filter held.testBit).length
        for stock in [:5] do
          let checks := (roster present held).attachmentAudit (fun _ => owners ++ owners.reverse)
            (some ∘ Asset.id) (fun _ => []) (List.replicate stock 4)
          let pass := (checks.diagnose idle []).isNone
          if pass != (owners.all present.testBit && stock == expected) then
            return false
  return true

private def records (spent : Bool) : List (Exchange (String × String)) :=
  if spent then [⟨[(("bo","lamp"),1)],[]⟩] else [.transfer "ada" "bo" "lamp" 1]

private def personal (p : Party) := p.ownerAudit owners identify records [("ada","lamp")]
private def logged : System Nat Bool Bool := {game with
  step := fun s a => if s == 0 && !a then some ⟨1,[false]⟩ else game.step s a}

-- Totals match even if the handoff event never arrived.
#guard (checkParty party).diagnose game [false] == none
#guard (personal party).findIssue game keys 1 == .found [false]
#guard (personal party).diagnose game [false] == some (.inr (.count ("ada","lamp") 1 0))
#guard (personal party).diagnose logged [false,true] == none
#guard (personal party).diagnose logged [false,false] == some (.inr (.unfunded 0))
#guard (personal vanished).diagnose logged [false,true] ==
  some (.inl (.after (.atPath "bo" [] (.missingPart "bo"))))

private def retained : Party := {party with parts := fun _ => party.parts 0}
#guard (checkParty retained).diagnose logged [false] == none
#guard (personal retained).diagnose logged [false] == some (.inr (.count ("ada","lamp") 0 1))
#guard (party.ownerLedger owners identify records).items 1 == [("bo","lamp")]

private def misdirected : Party := {party with parts := fun s =>
  (party.parts (if s == 1 then 2 else s)) ++
    [⟨⟨"cy","",()⟩,if s == 1 then [⟨"hand","lamp"⟩] else []⟩]}

private def trio (_ : Nat) := ["ada","bo","cy"]
#guard (misdirected.attachmentAudit trio identify costs ["lamp"]).diagnose logged [false] == none
#guard (misdirected.ownerAudit trio identify records [("ada","lamp")]).diagnose logged [false] ==
  some (.inr (.count ("cy","lamp") 0 1))

private abbrev Place := MountPath String String
private def hand : Place := ⟨"ada",["hand"]⟩
private def pocket (name : String) : Place := ⟨"ada",["bag",name]⟩
private def stow (name : String) : Party := {party with
  parts s :=
    [⟨⟨"ada","",()⟩,⟨"bag","pack"⟩ :: (if s == 0 then [⟨"hand","lamp"⟩] else [])⟩,
     ⟨⟨"pack","",()⟩,if s == 1 then [⟨name,"lamp"⟩] else []⟩,
     ⟨⟨"lamp","",()⟩,[]⟩]}

private def ada (_ : Nat) := ["ada","ada"]
private def lantern (a : Asset String Unit) := if a.id == "lamp" then some a.id else none
private def movement (spent : Bool) : List (Exchange (Place × String)) :=
  if spent then [⟨[((pocket "front","lamp"),1)],[]⟩]
  else [.transfer hand (pocket "front") "lamp" 1]
private def checkPocket (name : String) :=
  (stow name).placementAudit ada lantern movement [(hand,"lamp")]

#guard ((stow "back").ownerAudit ada lantern (fun _ => []) [("ada","lamp")]).diagnose
  logged [false] == none
#guard (checkPocket "back").findIssue logged keys 2 == .found [false]
#guard (checkPocket "back").diagnose logged [false] ==
  some (.inr (.count (pocket "back","lamp") 0 1))
#guard (checkPocket "front").diagnose logged [false,true] == none
#guard (checkPocket "front").diagnose game [false] == some (.inr (.count (hand,"lamp") 1 0))
#guard (checkPocket "front").diagnose logged [false,false] == some (.inr (.unfunded 0))
#guard ((stow "front").placementLedger ada lantern movement).items 1 == [(pocket "front","lamp")]
#guard ((stow "front").placementAudit ada lantern movement [(hand,"lamp"),(hand,"lamp")]).findIssue
  logged keys 0 == .found []

private def place (i : String) : Place := ⟨i,["hand"]⟩
#guard (party.placementAudit owners identify
  (fun _ => [.transfer hand (place "bo") "lamp" 1]) [(hand,"lamp")]).diagnose logged [false] == none

-- Compare two owners and two pockets each, sharing both item definitions.
private def packed (mask : Nat) : Party := {party with
  parts _ :=
    let people := [("ada","blue"),("bo","green")]
    let bags := people.zipIdx.map fun ((_,bag),i) =>
      let slots := ["front","back"].zipIdx.filterMap fun (name,j) =>
        if mask.testBit (2*i+j) then some (Mount.mk name "lamp") else none
      Part.mk ⟨bag,"",()⟩ slots
    (people.map fun (i,bag) => ⟨⟨i,"",()⟩,[⟨"bag",bag⟩]⟩) ++ bags ++
      [⟨⟨"lamp","",()⟩,[]⟩]}

private def pockets : List Place :=
  ["ada","bo"].flatMap fun i => ["front","back"].map fun side => ⟨i,["bag",side]⟩

#guard Id.run do
  for mask in [:16] do
    let items := ((packed mask).placementLedger owners lantern movement).items 0
    let expected := pockets.zipIdx.filterMap fun (q,i) =>
      if mask.testBit i then some (q,"lamp") else none
    if items != expected then return false
    for (src,i) in pockets.zipIdx do
      for (dst,j) in pockets.zipIdx do
        let next := if mask.testBit i then (mask - 2^i) ||| (2^j) else mask
        let after := ((packed next).placementLedger owners lantern movement).items 0
        let issue := Exchange.discrepancy? items after [.transfer src dst "lamp" 1]
        if issue.isNone != (mask.testBit i && (i == j || !mask.testBit j)) then return false
  return true

end GamelibTest.Mounts
