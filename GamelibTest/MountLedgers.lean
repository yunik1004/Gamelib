import Gamelib.Verification.Mounts.Ledger

namespace GamelibTest.MountLedgers
open Gamelib

private def game : System Nat Bool Bool where
  initial := 0
  step s change :=
    if s == 0 && !change then some ⟨1,[]⟩
    else if s == 1 then some ⟨2,[change]⟩ else none

private def keys := [true,false]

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

-- Both slots lead to the same next part. Each path still names a separate placement.
private def binaryPlan (depth : Nat) : MountPlan Unit Unit Unit Nat Bool Unit Unit Unit where
  parts _ := (List.range (depth+1)).map fun i =>
    ⟨⟨i,"",()⟩,if i < depth then [⟨false,i+1⟩,⟨true,i+1⟩] else []⟩
  accept _ _ := true
  rules _ := []
  compare _ _ _ := true
  changes _ _ _ := []

-- User paths repeat in the middle and at the end. Keep the first occurrence
-- of each path, including the two distinct paths to part 1.
#guard ((binaryPlan 2).parts ()).mountedItems
  [⟨0,[true]⟩,⟨0,[false,true]⟩,⟨0,[true]⟩,⟨0,[false]⟩,⟨0,[true,true]⟩,⟨0,[false,true]⟩]
  Asset.id == [1,2,1,2]

private def binaryLedgers (depth count : Nat) : Bool :=
  let p := binaryPlan depth
  let roots := fun _ : Unit => [0,0]
  let select := fun a : Asset Nat Unit => some a.id
  let paths := (candidates depth).map fun path => MountPath.mk 0 path
  let items := paths.map fun q => q.path.length
  paths.length == count && (p.parts ()).attachmentPaths 0 == paths &&
    (p.attachmentLedger (fun _ => 0) select (fun _ => [])).items () == items &&
    (p.pooledLedger roots select (fun _ => [])).items () == items &&
    (p.ownerLedger roots select (fun _ => [])).items () == items.map (0,·) &&
    (p.placementLedger roots select (fun _ => [])).items () == paths.zip items

#guard binaryLedgers 11 4094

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

-- A validity proof suffices even when the caller has no search result.
example (system : System Nat Bool Bool) (ok : (checkParty party).Valid system)
    {path : List Bool} {out : Change Nat Bool} (run : system.replay path = some out) :
    Exchange.run (Exchange.inventory ["lamp"]) (out.signals.flatMap costs) =
      some ((party.pooledLedger owners identify costs).stock out.state) := by
  have balance := (party.attachment_balance_of_valid owners system identify costs ["lamp"] ok run).2
  rw [← funext (party.pooledStock owners identify costs out.state)] at balance
  exact balance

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

-- All 4,094 placements survive a step that leaves the shared assembly unchanged.
#guard
  let opening := (candidates 11).map fun path => (MountPath.mk 0 path,path.length)
  let audit := (binaryPlan 11).placementAuditIndexed (fun _ => [0,0])
    (some ∘ Asset.id) (fun _ => []) opening
  let stay : System Unit Unit Unit := ⟨(),fun _ _ => some ⟨(),[]⟩⟩
  opening.length == 4094 && audit.inspect stay [()] == .passed ()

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

private def pooledIndex (p : Party) := p.attachmentAuditIndexed owners identify costs ["lamp"]
private def ownerIndex (p : Party) := p.ownerAuditIndexed owners identify records [("ada","lamp")]
private def pocketIndex (name : String) :=
  (stow name).placementAuditIndexed ada lantern movement [(hand,"lamp")]

-- A missing owner takes priority over a simultaneous count mismatch or failed transfer.
#guard (pooledIndex vanished).diagnose logged [false,false] ==
  some (.inl (.after (.atPath "bo" [] (.missingPart "bo"))))
#guard (ownerIndex vanished).diagnose logged [false,false] ==
  some (.inl (.after (.atPath "bo" [] (.missingPart "bo"))))
#guard (pooledIndex party).diagnose logged [false,false] == some (.inr (.count "lamp" 1 0))
#guard (ownerIndex party).diagnose logged [false,false] == some (.inr (.unfunded 0))
#guard (pocketIndex "back").diagnose logged [false] ==
  some (.inr (.count (pocket "back","lamp") 0 1))
#guard (pocketIndex "front").inspect logged [true] == .rejected 0 0 true
#guard (pocketIndex "front").inspect logged [false,true] == .passed 2

-- Compare full reports for every input sequence through length three.
#guard
  let paths := [] :: candidates 3
  [game,logged].all fun system => paths.all fun path =>
    ([party,vanished].all fun p =>
      (pooledIndex p).inspect system path == (checkParty p).inspect system path &&
      (ownerIndex p).inspect system path == (personal p).inspect system path) &&
    ["front","back"].all fun name =>
      (pocketIndex name).inspect system path == (checkPocket name).inspect system path

private def place (i : String) : Place := ⟨i,["hand"]⟩
#guard (party.placementAudit owners identify
  (fun _ => [.transfer hand (place "bo") "lamp" 1]) [(hand,"lamp")]).diagnose logged [false] == none

-- Both owners use the same pack. Ada also carries a lamp in her hand.
-- A dangling link outside either owner's subtree invalidates the whole assembly.
private def sharedPack : Party := {party with
  parts s :=
    [⟨⟨"ada","",()⟩,[⟨"hand","lamp"⟩,⟨"bag","pack"⟩]⟩,
     ⟨⟨"bo","",()⟩,[⟨"bag","pack"⟩]⟩,
     ⟨⟨"pack","",()⟩,[⟨"front","key"⟩,⟨"back","lamp"⟩]⟩,
     ⟨⟨"key","",()⟩,[]⟩,⟨⟨"lamp","",()⟩,[]⟩] ++
    (if s == 0 then [] else [⟨⟨"orphan","",()⟩,[⟨"hook","absent"⟩]⟩])}

private def reversedOwners (_ : Nat) := ["bo","ada","bo"]

#guard (sharedPack.pooledLedger reversedOwners identify costs).items 0 ==
  ["pack","key","lamp","lamp","pack","key","lamp"]
#guard (sharedPack.ownerLedger reversedOwners lantern records).items 0 ==
  [("bo","lamp"),("ada","lamp"),("ada","lamp")]
#guard (sharedPack.placementLedger reversedOwners lantern movement).items 0 ==
  [(⟨"bo",["bag","back"]⟩,"lamp"),(hand,"lamp"),(pocket "back","lamp")]
#guard (sharedPack.parts 1).issues != []
#guard (sharedPack.pooledLedger reversedOwners identify costs).items 1 == []
#guard (sharedPack.ownerLedger reversedOwners identify records).items 1 == []
#guard (sharedPack.placementLedger reversedOwners identify movement).items 1 == []

-- Resolve each root separately, then project the same placements onto each ledger.
private def checkLedgers (s : Nat) (ids : List String)
    (select : Asset String Unit → Option String) : Bool :=
  let roots := fun _ : Nat => ids
  let parts := sharedPack.parts s
  let placements := ids.eraseDups.flatMap fun root =>
    (parts.attachmentPaths root).filterMap fun q => do
      let item ← (parts.resolve root q.path).bind select
      return (q,item)
  (sharedPack.pooledLedger roots select costs).items s == placements.map Prod.snd &&
    (sharedPack.ownerLedger roots select records).items s ==
      placements.map (fun (q,item) => (q.root,item)) &&
    (sharedPack.placementLedger roots select movement).items s == placements

#guard
  let ids := ["ada","bo","pack","missing"]
  let extend := fun xs => xs.flatMap fun tail => ids.map (· :: tail)
  let pairs := extend (extend [[]])
  let rosters := [[]] ++ extend [[]] ++ pairs ++ extend pairs
  rosters.all fun roots => [0,1].all fun s =>
    checkLedgers s roots identify && checkLedgers s roots lantern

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

end GamelibTest.MountLedgers
