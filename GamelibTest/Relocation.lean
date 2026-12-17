import Gamelib.Verification.Relocation

namespace GamelibTest.Relocation
open Gamelib

private abbrev Place := MountPath String String
private abbrev Move := Gamelib.Relocation String String
private def roots := ["ada","bo"]
private def bag : Place := ⟨"ada",["back"]⟩
private def hand : Place := ⟨"bo",["hand"]⟩
private def pocket : Place := ⟨"bo",["hand","inside"]⟩
private def lamp : Place := ⟨"ada",["back","inside"]⟩
private def belt : Place := ⟨"bo",["belt"]⟩
private def give : Move := ⟨bag,hand⟩
private def unpack : Move := ⟨pocket,belt⟩
private def kit := [(bag,"pack"),(lamp,"lamp"),(⟨"ada",["back","inside","top"]⟩,"lid")]
private def done := [(belt,"lamp"),(⟨"bo",["belt","top"]⟩,"lid"),(hand,"pack")]

#guard Relocation.check roots kit done [give,unpack] == none
#guard Relocation.check roots kit done [unpack,give] == some (.missing 0 pocket)
#guard Relocation.check roots kit done [give,give] == some (.missing 1 bag)
#guard Relocation.check roots kit kit [⟨bag,bag⟩] == none
#guard Relocation.check roots kit kit [⟨bag,lamp⟩] == some (.recursive 0 ⟨bag,lamp⟩)
#guard Relocation.check roots kit kit [⟨lamp,bag⟩] == some (.occupied 0 bag)
#guard Relocation.check roots kit kit [⟨bag,pocket⟩] == some (.missing 0 hand)
#guard Relocation.check roots kit kit [⟨bag,⟨"cy",["back"]⟩⟩] == some (.missing 0 ⟨"cy",[]⟩)
#guard Relocation.check roots kit kit [⟨bag,⟨"bo",[]⟩⟩] == some (.root 0 ⟨"bo",[]⟩)
#guard Relocation.check roots kit kit [⟨⟨"ada",[]⟩,bag⟩] == some (.root 0 ⟨"ada",[]⟩)
#guard Relocation.check roots kit done [give] == some (.inventory (.count (pocket,"lamp") 1 0))
#guard Relocation.check roots kit (done ++ [(lamp,"lamp")]) [give,unpack] ==
  some (.inventory (.count (lamp,"lamp") 0 1))

#guard (Relocation.check roots kit done [give,give]).bind (·.index?) == some 1
#guard (Relocation.check roots kit done [give]).map (·.index?) == some none
#guard match Relocation.run roots kit [give,give,unpack] 7 with
  | .error issue => issue.index? == some 8
  | .ok _ => false

private def loadout (lost : Bool) : MountPlan Bool Unit Move String String Unit Unit Unit where
  parts moved :=
    [⟨⟨"ada","",()⟩,if moved then [] else [⟨"back","pack"⟩]⟩,
     ⟨⟨"bo","",()⟩,if moved then [⟨"hand","pack"⟩] else []⟩,
     ⟨⟨"pack","",()⟩,if moved && lost then [] else [⟨"inside","lamp"⟩]⟩,
     ⟨⟨"lamp","",()⟩,[]⟩]
  accept _ _ := true
  rules _ := []
  compare _ _ _ := true
  changes _ _ _ := []

private def game : System Bool Unit Move :=
  ⟨false,fun moved _ => if moved then none else some ⟨true,[give]⟩⟩
private def checkKit (lost : Bool) :=
  (loadout lost).relocationAudit roots Asset.id (fun move => [move])

#guard (checkKit false).findIssue game [()] 2 == .unreachable
#guard (checkKit true).findIssue game [()] 1 == .found [()]
#guard (checkKit true).diagnose game [()] == some (.inr (.inventory (.count (pocket,"lamp") 1 0)))

-- A second copy on a different owner shares the same slot and item names.
private def contents (owner slot mask : Nat) : List (MountPath Nat Nat × Nat) :=
  (⟨owner,[slot]⟩,0) :: (List.range 3).flatMap fun i =>
    if mask.testBit i then [(⟨owner,[slot,i]⟩,1),(⟨owner,[slot,i,0]⟩,2)] else []

#guard Id.run do
  for initial in [:8] do
    for other in [:8] do
      let before := contents 0 1 initial ++ contents 1 1 other
      for final in [:8] do
        for remaining in [:8] do
          let after := contents 1 1 remaining ++ contents 1 2 final
          let issue := Relocation.check [0,1] before after [⟨⟨0,[1]⟩,⟨1,[2]⟩⟩]
          if issue.isNone != (initial == final && other == remaining) then return false
  return true

private abbrev Edit := PlacementEdit String String String
private def simple := [(bag,"pack"),(lamp,"lamp")]
private def replaceLamp : List Edit :=
  [.move give,.consume pocket "lamp",.grant pocket "map"]
private def replaced := [(hand,"pack"),(pocket,"map")]

#guard PlacementEdit.check roots simple replaced replaceLamp == none
#guard PlacementEdit.check roots simple [] [.move give,.consume pocket "lamp",.consume hand "pack"] ==
  none
#guard PlacementEdit.check roots simple [] [.move give,.consume hand "pack"] ==
  some (.nonempty 1 hand)
#guard PlacementEdit.check roots simple [] [.move give,.consume pocket "map"] ==
  some (.wrongItem 1 pocket "map" "lamp")
#guard PlacementEdit.check roots simple [] [.move give,.consume lamp "lamp"] ==
  some (.missing 1 lamp)
#guard PlacementEdit.check roots simple [] [.move give,.grant pocket "map"] ==
  some (.occupied 1 pocket)
#guard PlacementEdit.check roots simple [] [.grant pocket "map"] == some (.missing 0 hand)
#guard PlacementEdit.check roots [] replaced [.grant bag "pack",.grant lamp "map",.move give] == none
#guard PlacementEdit.check roots simple [] [.consume lamp "lamp",.consume lamp "lamp"] ==
  some (.missing 1 lamp)
#guard PlacementEdit.check roots simple [(hand,"pack")] replaceLamp ==
  some (.inventory (.count (pocket,"map") 1 0))

private def supplies : System Nat Bool Edit where
  initial := 0
  step s ok :=
    if s == 0 then some ⟨1,[.move give,.consume pocket "lamp"]⟩
    else if s == 1 then some ⟨2,if ok then [.grant pocket "map"] else []⟩
    else none

private def packPlan : MountPlan Nat Bool Edit String String Unit Unit Unit where
  parts s :=
    [⟨⟨"ada","",()⟩,if s == 0 then [⟨"back","pack"⟩] else []⟩,
     ⟨⟨"bo","",()⟩,if s == 0 then [] else [⟨"hand","pack"⟩]⟩,
     ⟨⟨"pack","",()⟩,if s == 1 then [] else [⟨"inside",if s == 0 then "lamp" else "map"⟩]⟩,
     ⟨⟨"lamp","",()⟩,[]⟩,⟨⟨"map","",()⟩,[]⟩]
  accept _ _ := true
  rules _ := []
  compare _ _ _ := true
  changes _ _ _ := []

private def audit := packPlan.editAudit roots Asset.id (fun edit => [edit])
#guard audit.diagnose supplies [false,true] == none
#guard audit.diagnose supplies [true,false] == some (.inr (.inventory (.count (pocket,"map") 0 1)))
#guard audit.findIssue supplies [true,false] 1 == .cutoff
#guard audit.findIssue supplies [true,false] 2 == .found [true,false]
#guard audit.findIssue supplies [true] 3 == .unreachable

-- Compare four-edit sequences with a model of one pack and one pocket.
private def snapshot (side full : Bool) : List (Place × String) :=
  [(if side then hand else bag,"pack")] ++
    (if full then [(if side then pocket else lamp,"lamp")] else [])

private def actions : List Edit :=
  [.move give,.move ⟨hand,bag⟩,.grant lamp "lamp",.grant pocket "lamp",
   .consume lamp "lamp",.consume pocket "lamp"]

#guard Id.run do
  for start in [false,true] do
    for filled in [false,true] do
      for code in [:1296] do
        let mut side := start
        let mut full := filled
        let mut failed : Option Nat := none
        let mut edits := []
        for i in [:4] do
          let digit := code / (6^i) % 6
          edits := actions[digit]'(by unfold actions; simp; omega) :: edits
          let owner := digit % 2 == 1
          if owner != side then failed := failed.or (some i)
          if digit < 2 then side := !side
          else if digit < 4 then
            if full then failed := failed.or (some i)
            full := true
          else
            if !full then failed := failed.or (some i)
            full := false
        let issue := PlacementEdit.check roots (snapshot start filled) (snapshot side full)
          edits.reverse
        if issue.map (·.index?) != failed.map some then return false
  return true

private abbrev ChangeParty := RosterEdit String String String
private def handoff : List ChangeParty := [.join "bo",.equipment (.move give),.leave "ada"]
private def arrival := [(hand,"pack"),(pocket,"lamp")]
private def change := RosterEdit.check ["ada"] ["bo"] simple arrival

#guard change handoff == none
#guard change [.equipment (.move give),.join "bo",.leave "ada"] ==
  some (.equipment (.missing 0 ⟨"bo",[]⟩))
#guard change [.join "bo",.leave "ada",.equipment (.move give)] == some (.stillEquipped 1 bag)
#guard change [.join "bo",.join "bo"] == some (.alreadyPresent 1 "bo")
#guard change [.leave "bo"] == some (.absent 0 "bo")
#guard change [.join "bo",.equipment (.move give)] == some (.membership (.count "ada" 1 0))
#guard RosterEdit.check ["ada","ada"] ["bo","bo"] simple arrival handoff == none
#guard RosterEdit.check ["ada"] ["bo"] simple replaced (handoff ++
  [.equipment (.consume pocket "lamp"),.equipment (.grant pocket "map")]) == none
#guard RosterEdit.check ["ada"] [] simple [] [.equipment (.consume lamp "lamp"),
  .equipment (.consume bag "pack"),.leave "ada"] == none
#guard RosterEdit.check [] [] [] [] ([.join "bo",.leave "bo",
  .equipment (.grant hand "lamp")] : List ChangeParty) ==
  some (.equipment (.missing 2 ⟨"bo",[]⟩))

private def members (s : Nat) := if s == 0 then ["ada"] else ["bo"]
private def changing : MountPlan Nat Bool ChangeParty String String Unit Unit Unit where
  parts s := (packPlan.parts s).filter fun part =>
    part.asset.id != (if s == 0 then "bo" else "ada")
  accept _ _ := true
  rules _ := []
  compare _ _ _ := true
  changes _ _ _ := []

private def relay : System Nat Bool ChangeParty where
  initial := 0
  step s proper :=
    if s == 0 then some ⟨1,handoff ++ [.equipment (.consume pocket "lamp")]⟩
    else if s == 1 then some ⟨2,(if proper then [] else [.leave "bo"]) ++
      [.equipment (.grant pocket "map")]⟩
    else none

private def relayAudit := changing.rosterAudit members Asset.id (fun e => [e])
#guard relayAudit.findIssue relay [true] 3 == .unreachable
#guard relayAudit.findIssue relay [true,false] 2 == .found [true,false]
#guard relayAudit.diagnose relay [true,false] == some (.inr (.stillEquipped 0 hand))
#guard relayAudit.inspect relay [true,false,true] ==
  .failed 1 1 false 2 [.leave "bo",.equipment (.grant pocket "map")] (.inr (.stillEquipped 0 hand))
#guard relayAudit.inspect relay [true,true,false] == .rejected 2 2 false
#guard relayAudit.diagnose relay [true,true] == none
#guard (changing.rosterAudit (fun _ => roots) Asset.id (fun e => [e])).diagnose relay [] ==
  some (.inl (.before (.atPath "bo" [] (.missingPart "bo"))))

-- Each player is absent (0), present (1) or carrying the pack (2).
private def active (a b : Nat) :=
  (if a > 0 then ["ada"] else []) ++ (if b > 0 then ["bo"] else [])

private def gear (a b : Nat) :=
  (if a == 2 then [(bag,"pack")] else []) ++ (if b == 2 then [(hand,"pack")] else [])

private def partyActions : List ChangeParty :=
  [.join "ada",.join "bo",.leave "ada",.leave "bo",
   .equipment (.grant bag "pack"),.equipment (.grant hand "pack"),
   .equipment (.consume bag "pack"),.equipment (.consume hand "pack"),
   .equipment (.move give),.equipment (.move ⟨hand,bag⟩)]

#guard Id.run do
  for a in [:3] do
    for b in [:3] do
      for code in [:1000] do
        let mut left := a
        let mut right := b
        let mut failed : Option Nat := none
        let mut events := []
        for i in [:3] do
          let digit := code / (10^i) % 10
          events := partyActions[digit]'(by unfold partyActions; simp; omega) :: events
          let swap := digit % 2 == 1
          let src := if swap then right else left
          let dst := if swap then left else right
          let next := match digit / 2, src, dst with
            | 0, 0, _ => some (1,dst)
            | 1, 1, _ => some (0,dst)
            | 2, 1, _ => some (2,dst)
            | 3, 2, _ => some (1,dst)
            | 4, 2, 1 => some (1,2)
            | _, _, _ => none
          match next with
          | none => failed := failed.or (some i)
          | some (x,y) =>
            left := if swap then y else x
            right := if swap then x else y
        let issue := RosterEdit.check (active a b) (active left right)
          (gear a b) (gear left right) events.reverse
        if issue.map (·.index?) != failed.map some then return false
  return true

#guard (RosterEdit.check [] roots ([] : List (Place × String)) [] []).map (·.index?) == some none
#guard (RosterEdit.check roots roots kit [] []).map (·.index?) == some none
#guard match RosterEdit.run ["ada"] kit [.join "bo",.equipment (.move give),.leave "bo"] 7 with
  | .error issue => issue.index? == some 9
  | .ok _ => false

private def travel : Loadout String String :=
  [(["back","inside","top"],"lid"),(["back","inside"],"lamp"),(["back"],"pack")]

#guard RosterEdit.check [] ["ada"] [] kit (RosterEdit.joinWith "ada" travel) == none
#guard RosterEdit.check ["ada"] [] kit [] (RosterEdit.leaveWith "ada" travel.reverse) == none
#guard RosterEdit.check ["ada"] roots kit (kit ++ travel.placements "bo")
  (RosterEdit.joinWith "bo" travel) == none
#guard RosterEdit.check roots ["bo"] (kit ++ travel.placements "bo") (travel.placements "bo")
  (RosterEdit.leaveWith "ada" travel) == none
#guard RosterEdit.check [] [] [] [] (RosterEdit.joinWith "ada" travel ++
  RosterEdit.leaveWith "ada" travel) == none
#guard RosterEdit.check [] ["ada"] [] [] (RosterEdit.joinWith "ada" [(["back"],"pack"),
  (["back"],"case")]) == some (.equipment (.occupied 2 bag))
#guard RosterEdit.check [] ["ada"] [] [] (RosterEdit.joinWith "ada" [(["back","inside"],"lamp")]) ==
  some (.equipment (.missing 1 bag))
#guard RosterEdit.check ["ada"] [] kit [] (RosterEdit.leaveWith "ada" [(["back"],"pack")]) ==
  some (.equipment (.nonempty 0 bag))
#guard RosterEdit.check ["ada"] [] kit [] (RosterEdit.leaveWith "ada" (travel.take 2)) ==
  some (.stillEquipped 2 bag)
#guard RosterEdit.check ["ada"] [] kit [] (RosterEdit.leaveWith "ada" [(["back"],"case")]) ==
  some (.equipment (.wrongItem 0 bag "case" "pack"))
#guard RosterEdit.check [] ["ada"] [] [] (RosterEdit.joinWith "ada" [⟨([] : List String),"pack"⟩]) ==
  some (.equipment (.root 1 ⟨"ada",[]⟩))

private def variants : List (Loadout String String) := Id.run do
  let gear := travel ++ [(["spare"],"lamp")]
  let mut result := []
  for n in [:256] do
    let order := (List.range 4).map fun i => n / (4^i) % 4
    if order.Nodup then result := (order.filterMap fun i => gear[i]?) :: result
  return result

#guard variants.length == 24
#guard variants.all fun initial => variants.all fun final =>
  (RosterEdit.check [] [] [] [] (RosterEdit.joinWith "ada" initial ++
    RosterEdit.leaveWith "ada" final)).isNone

private def recruit : MountPlan Bool Bool Bool String String Unit Unit Unit where
  parts present := if present then (loadout false).parts false else []
  accept _ _ := true
  rules _ := []
  compare _ _ _ := true
  changes _ _ _ := []

private def cycleKit : Loadout String String := [(["back","inside"],"lamp"),(["back"],"pack")]
private def cycleEvents (join : Bool) :=
  if join then RosterEdit.joinWith "ada" cycleKit else RosterEdit.leaveWith "ada" cycleKit

private def cycleAudit :=
  recruit.rosterAudit (fun present => if present then ["ada"] else []) Asset.id cycleEvents

private def visits : System Bool Bool Bool :=
  ⟨false,fun present accurate => some ⟨!present,if accurate then [!present] else []⟩⟩

#guard cycleAudit.findIssue visits [true] 2 == .unreachable
#guard cycleAudit.findIssue visits [true,false] 2 == .found [false]
#guard cycleAudit.diagnose visits [true,true,true,true] == none
#guard cycleAudit.diagnose visits [true,false] == some (.inr (.membership (.count "ada" 1 0)))

end GamelibTest.Relocation
