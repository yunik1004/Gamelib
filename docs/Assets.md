# Character assets and assembly

[Module guide](Modules.md) · [Verification guide](Verification.md) · [Modeling guide](Modeling.md) · [Interacting systems](Systems.md)

Run each example in its own file with `lake env lean Check.lean`.

[Inventory rules and mounts](#inventory-rules-and-mounts) · [Catalog selection](#catalog-selection) · [Nested assets and revisions](#nested-assets-and-revisions)

## Inventory rules and mounts

### Require exactly one matching accessory

```lean
import Gamelib.Logic.Basic
open Gamelib

inductive Tag where
  | avatar | blue

def look : LinkRule Tag Unit :=
  ⟨.has .avatar,⟨1,1,by decide⟩,(),⟨1,1,by decide⟩,.has .blue⟩

def scene (ids : List Nat) : Graph Nat Tag Unit where
  nodes := ids
  has i tag := match tag with
    | .avatar => i == 0
    | .blue => i == 1
  link i _ j := i == 0 && j != 0

#guard (scene [0,1]).accepts look
#guard !(scene [0,1,2]).accepts look
#guard (scene [0,1,2]).wrongCounts look == [0]
#guard (scene [0,1,2]).wrongTargets look 0 == [2]
```

`Rule.needs` asks for at least one matching target. `Graph.accepts` also rejects duplicate node IDs, checks both inclusive count ranges and tests every target. Both operations inspect only registered nodes. Set the minimum source count to one when a missing source must fail.

Use `Assembly.mount` when the relation has a specific slot path. Unlike the first-match lookup in `resolve`, it rejects any assembly issue, including an unrelated cycle. A successful `Mounted` value carries evidence of the path, structural validity and the payload check.

### Check a character and its mounted assets

The courier carries a brass lantern in the right hand. Its glass must use one of two blue shades. Only the right hand may have an attachment on the courier, and nothing may attach to the glass.

```lean
import Gamelib.Presentation.Assembly
open Gamelib

inductive PartId where
  | courier | lamp | lens
  deriving DecidableEq
inductive Slot where
  | rightHand | leftHand | window
  deriving DecidableEq
inductive Shape where
  | body | lantern | pane
  deriving DecidableEq
inductive Surface where
  | cloth | brass | glass
  deriving DecidableEq

abbrev Look := VisualRule PartId Shape Surface RGB
def blue : RGB := ⟨0,100,220⟩
def ice : RGB := ⟨180,220,255⟩
def amber : RGB := ⟨230,160,50⟩

def courier (tint : RGB) : Assembly PartId Slot (Visual Shape Surface RGB) :=
  [⟨⟨.courier,"",⟨.body,.cloth,blue⟩⟩,[⟨.rightHand,.lamp⟩]⟩,
   ⟨⟨.lamp,"",⟨.lantern,.brass,amber⟩⟩,[⟨.window,.lens⟩]⟩,
   ⟨⟨.lens,"",⟨.pane,.glass,tint⟩⟩,[]⟩]

def outfit : List (MountSpec PartId Slot Look) :=
  [⟨.courier,[],[],some [.rightHand]⟩,
   ⟨.courier,[.rightHand],[.id .lamp,.geometry .lantern,.material .brass,.color amber],none⟩,
   ⟨.courier,[.rightHand,.window],[.material .glass,.palette [blue,ice]],some []⟩]

#guard (courier ice).audit VisualRule.accepts outfit == []
#guard (courier amber).audit VisualRule.accepts outfit ==
  [.atPath .courier [.rightHand,.window] (.rejected .lens (.palette [blue,ice]))]
```

Each `MountSpec` requires the full path to exist even when the rule list is empty. Use `[]` for the root path. The optional slot list restricts immediate children. Use `none` to allow any children and `some []` to require a leaf. Listing a slot permits it. Add a path through that slot to require it.

`Assembly.audit` checks the assembly structure once. If it finds structural errors, it returns those errors and skips path checks. Otherwise it reports the first missing step on each unresolved path, every failed rule and each unexpected child. Shared assets retain the path of each failed request.

`audit_iff` characterizes an empty report. By `audit_resolves`, all rules for a path hold on the same asset. Supply a custom rule type and a function from a rule and an asset to `Bool` for other payloads. These checks cover declared asset data. They do not inspect rendered pixels or infer properties from the intent string.

### Check a carried item across game states

The courier moves a lantern from one hand to the other. Either blue tint is valid in each pose. During a handoff, the lantern must keep its ID and color.

```lean
import Gamelib.Verification.Mounts
open Gamelib

abbrev Look := Visual String String RGB
abbrev Rule := VisualRule String String String RGB
abbrev Plan := MountPlan Bool Unit Unit String String Look Rule VisualRelation

def blue : RGB := ⟨0,100,220⟩
def ice : RGB := ⟨180,220,255⟩
def hand (right : Bool) := if right then "right" else "left"

def pose (right : Bool) (tint : RGB) : Assembly String String Look :=
  [⟨⟨"body","",⟨"courier","cloth",blue⟩⟩,[⟨hand right,"lamp"⟩]⟩,
   ⟨⟨"lamp","",⟨"lantern","glass",tint⟩⟩,[]⟩]

def carry (tint : RGB) : Plan where
  parts right := pose right (if right then tint else blue)
  accept := VisualRule.accepts
  rules s := [⟨"body",[hand s],[.geometry "lantern",.palette [blue,ice]],some []⟩]
  compare := VisualRelation.accepts
  changes s _ out := [⟨⟨"body",[hand s]⟩,⟨"body",[hand out.state]⟩,
    [.same .id,.same .color]⟩]

def game : System Bool Unit Unit := ⟨false,fun s _ => some ⟨!s,[]⟩⟩

#guard (carry ice).audit false == []
#guard (carry ice).audit true == []
#guard (carry ice).findIssue game [()] 2 == .found [()]
#guard (carry ice).diagnose game [()] ==
  some (.comparison (.rejected ⟨"body",["left"]⟩ ⟨"body",["right"]⟩
    "lamp" "lamp" (.same .color)))
#guard (carry blue).findIssue game [()] 2 == .unreachable
```

`MountPlan.changes` receives the prior state, action and full result. For example, require a different color when the action emits a dye event. Each pair resolves its left path before the action and its right path after it. Both paths must exist even when the comparison list is empty.

Use `auditStep` for all issues on a supplied transition. It calls `Assembly.auditChange` to check both snapshots first. Issues carry `.before` or `.after` tags. When both snapshots pass, `.comparison` identifies the two paths and the failed relation. A supplied transition need not be playable.

`findIssue` checks the opening state at depth zero and searches accepted transitions in input order. `diagnose` returns the first issue on a path. Rejected inputs end the branch. A cutoff excludes issues through the limit. An invalid certificate gives no guarantee.

`findIssue_spec` and `findIssue_last` prove that a shortest failing path either starts with an invalid assembly or ends on the reported transition. If the action list covers every enabled input, `findIssue_unreachable` proves all reachable snapshots and transitions satisfy their rules. It uses `System.findInputIssue_unreachable` to cover accepted transitions. The checks use declared asset data.

### Detect duplicated or lost attachments

A transfer can leave the same lantern in both hands. Comparing the old left hand with the new right hand alone would miss the duplicate. Use `attachmentLedger` to scan the entire outfit after each input. Use `ledger` to restrict the check to specific slots.

```lean
import Gamelib.Verification.Mounts
open Gamelib

def outfit : MountPlan Bool Unit Unit String String Unit Unit Unit where
  parts moved :=
    let slots := if moved then ["left","right"] else ["left"]
    [⟨⟨"body","",()⟩,slots.map fun s => ⟨s,"lamp"⟩⟩,⟨⟨"lamp","",()⟩,[]⟩]
  accept _ _ := true
  compare _ _ _ := true
  rules _ := []
  changes _ _ _ := []

def game : System Bool Unit Unit := ⟨false,fun _ _ => some ⟨true,[]⟩⟩
def lamps := outfit.attachmentLedger (fun _ => "body")
  (fun a => if a.id == "lamp" then some a.id else none) (fun _ => [])

#guard lamps.items false == ["lamp"]
#guard lamps.items true == ["lamp","lamp"]
def checks := outfit.replayAudit.combine (lamps.audit ["lamp"])
#guard checks.findIssue game [()] 1 == .found [()]
#guard checks.diagnose game [()] == some (.inr (.count "lamp" 1 2))
#guard checks.findIssue {game with initial := true} [] 0 == .found []
```

`Assembly.mountedItems` counts each distinct path once. Two different paths to one asset contribute two placements. Choose `Asset.id` to track IDs or a key such as `fun a => (a.id,a.content.color)` to track tinted variants. Supply [exchanges for events](Economy.md#reconcile-item-counts-with-events) that grant or remove items.

`Assembly.attachmentPaths` walks occupied slots in depth-first declaration order and excludes the root. If a bag contains another lamp, the check counts it even when the design never names the pocket. Returning `none` for the bag skips its own count and still visits its contents. Shared subtrees contribute once per placement, so a small catalog can produce many paths.

The walk stops at the number of parts, which bounds the depth of an acyclic assembly. A missing root or any structural issue yields an empty list. Require the root with a mount rule at `[]` if its absence should fail the check. For a fixed list of paths, use `outfit.ledger (fun _ => hands) Asset.id (fun _ => [])` and include optional slots even when empty.

The [combined audit](Verification.md#search-several-checks-in-one-pass) checks the mount plan first, then compares counts with the declared starting list and the event history. A broken link or missing required item gives `.inl`. A count mismatch or unpaid cost gives `.inr`. If both fail at the same step, the mount error takes priority.

After an exhaustive check with complete input coverage, apply `ReplayAudit.combine_valid` to separate the results. `MountPlan.replayAudit_valid` covers each reachable assembly and transition. `Ledger.balance_of_valid` relates the declared opening inventory to the final counts of every successful replay.

### Check inventory across several characters

A courier hands a lamp to a guide. The handoff changes the holder and preserves the party total. The design requires both characters to remain present, even when neither holds a lamp.

```lean
import Gamelib.Verification.Mounts
open Gamelib

def team : MountPlan Bool Unit Unit String String Unit Unit Unit where
  parts moved :=
    [⟨⟨"courier","",()⟩,if moved then [] else [⟨"hand","lamp"⟩]⟩,
     ⟨⟨"guide","",()⟩,if moved then [⟨"hand","lamp"⟩] else []⟩,
     ⟨⟨"lamp","",()⟩,[]⟩]
  accept _ _ := true
  rules _ := []
  compare _ _ _ := true
  changes _ _ _ := []

def handoff : System Bool Unit Unit := ⟨false,fun _ _ => some ⟨true,[]⟩⟩
def owners (_ : Bool) := ["courier","guide"]
def checkTeam (p : MountPlan Bool Unit Unit String String Unit Unit Unit) :=
  p.attachmentAudit owners (fun a => some a.id) (fun _ => []) ["lamp"]

#guard (checkTeam team).findIssue handoff [()] 2 == .unreachable

def missing : MountPlan Bool Unit Unit String String Unit Unit Unit :=
  {team with parts := fun s => if s then (team.parts s).drop 1 else team.parts s}

#guard (checkTeam missing).diagnose handoff [()] ==
  some (.inl (.after (.atPath "courier" [] (.missingPart "courier"))))
```

Use `attachmentAudit` to require each listed root, check the original mount rules and reconcile the pooled inventory. The missing courier has empty hands, so the inventory alone would still balance. For one required owner, pass `fun _ => ["courier"]`.

Choose the owner list from the design for each state. Deriving it from the parts you inspect can hide a missing character. An empty list requires no owners. Repeated IDs count once. Distinct roots count as separate instances, so listing both a character and their backpack counts the backpack contents twice. Use path rules to require a particular holder.

`MountPlan.attachmentAudit_valid` separates the three guarantees. After an exhaustive search covering all enabled inputs, `MountPlan.attachment_balance` proves that each successful replay ends with all required owners present and the sum of their counts equal to the opening stock adjusted by events.

Use `team.ownerAudit owners select entries opening` when the event stream specifies who should receive each item. Supply owner and item pairs in `opening` and record each handoff with [`Exchange.transfer`](Economy.md#verify-the-sender-and-recipient). A silent handoff then fails even if the party total stays constant. `MountPlan.owner_balance` relates the ordered events to each owner's final holdings for every successful replay of a valid audit. Moving an item between slots on the same character leaves their count unchanged. Use a [placement audit](#check-the-destination-slot-of-a-move) to verify the recorded slot.

### Check the destination slot of a move

A courier puts a lamp in a bag. The event names the front pocket. The courier still owns the lamp if it lands in the back pocket, so check the full path.

```lean
import Gamelib.Verification.Mounts
open Gamelib

abbrev Place := MountPath String String
def hand : Place := ⟨"courier",["hand"]⟩
def pocket (name : String) : Place := ⟨"courier",["bag",name]⟩

def outfit (destination : String) : MountPlan Bool Unit Unit String String Unit Unit Unit where
  parts moved :=
    [⟨⟨"courier","",()⟩,⟨"bag","pack"⟩ :: (if moved then [] else [⟨"hand","lamp"⟩])⟩,
     ⟨⟨"pack","",()⟩,if moved then [⟨destination,"lamp"⟩] else []⟩,
     ⟨⟨"lamp","",()⟩,[]⟩]
  accept _ _ := true
  rules _ := []
  compare _ _ _ := true
  changes _ _ _ := []

def stow : System Bool Unit Unit :=
  ⟨false,fun moved _ => if moved then none else some ⟨true,[()]⟩⟩

def checkMove (destination : String) :=
  (outfit destination).placementAudit (fun _ => ["courier"])
    (fun a => if a.id == "lamp" then some a.id else none)
    (fun _ => [.transfer hand (pocket "front") "lamp" 1]) [(hand,"lamp")]

#guard (checkMove "front").findIssue stow [()] 2 == .unreachable
#guard (checkMove "back").findIssue stow [()] 1 == .found [()]
#guard (checkMove "back").diagnose stow [()] ==
  some (.inr (.count (pocket "back","lamp") 0 1))
```

`placementLedger` tracks each selected item by root and slot sequence. `placementAudit` also checks required owners and mount rules. For exchanges that include grants or costs, record the changed path of each selected item. For pure moves, [move the whole container](#move-a-container-with-its-contents). The ledger checks the final positions after each accepted input. It checks affordability at each exchange within the input. Use separate inputs if intermediate placements must satisfy mount rules.

`MountPlan.placement_stock` gives the exact count at a path. A listed owner's nonempty path contributes one when it resolves to the selected item in a valid assembly, within the assembly depth bound. Other paths contribute zero. For a valid audit, `MountPlan.placement_balance` proves that the opening placements and ordered exchanges reproduce the final counts on every successful replay.

### Move a container with its contents

Ada hands Bo a pack containing a lamp. Record one move for the pack. The lamp must arrive in the same pocket, even when both characters still have the expected number of bags.

```lean
import Gamelib.Verification.Relocation
open Gamelib

abbrev Move := Relocation String String
def roots := ["ada","bo"]
def give : Move := ⟨⟨"ada",["back"]⟩,⟨"bo",["hand"]⟩⟩
def pocket : MountPath String String := ⟨"bo",["hand","inside"]⟩

def loadout (lost : Bool) : MountPlan Bool Unit Move String String Unit Unit Unit where
  parts moved :=
    [⟨⟨"ada","",()⟩,if moved then [] else [⟨"back","pack"⟩]⟩,
     ⟨⟨"bo","",()⟩,if moved then [⟨"hand","pack"⟩] else []⟩,
     ⟨⟨"pack","",()⟩,if moved && lost then [] else [⟨"inside","lamp"⟩]⟩,
     ⟨⟨"lamp","",()⟩,[]⟩]
  accept _ _ := true
  rules _ := []
  compare _ _ _ := true
  changes _ _ _ := []

def game : System Bool Unit Move :=
  ⟨false,fun moved _ => if moved then none else some ⟨true,[give]⟩⟩
def checkKit (lost : Bool) :=
  (loadout lost).relocationAudit roots Asset.id (fun move => [move])

#guard (checkKit false).findIssue game [()] 2 == .unreachable
#guard (checkKit true).findIssue game [()] 1 == .found [()]
#guard (checkKit true).diagnose game [()] == some (.inr (.inventory (.count (pocket,"lamp") 1 0)))
```

`relocationAudit` checks the listed roots and mount rules first. It reads the starting placements from the model. Use opening mount rules to require specific contents. Choose `Asset.id` to detect substitutions or include appearance properties in the key to check those too. The check covers all attachments under a fixed set of owners.

Each move replaces the source path prefix and preserves the remaining slots. The next move sees the updated paths. Moving to the same slot requires an existing source. Moving a root, moving into a descendant, using a missing parent or filling an occupied slot fails at the zero-based move index within the input. Inventory errors compare the predicted placements with the observed ones after the input. Mount rules apply at input boundaries.

Use `Relocation.check` directly on complete placement lists with one entry per occupied path. `Relocation.check_iff` proves that success requires the same placements and multiplicities in any order. `MountPlan.relocation_preserves_items` proves that a valid audit preserves the initial item counts in every reachable state. Use [ordered edits](#mix-moves-with-grants-and-consumption) to add grants or consumption to a container move.

### Mix moves with grants and consumption

Ada gives Bo a pack. Bo uses the lamp inside and receives a map in the same pocket. The game records three edits in order. The pack move carries the lamp to Bo's pocket.

```lean
import Gamelib.Verification.Relocation
open Gamelib

abbrev Place := MountPath String String
abbrev Edit := PlacementEdit String String String
def bag : Place := ⟨"ada",["back"]⟩
def hand : Place := ⟨"bo",["hand"]⟩
def pocket : Place := ⟨"bo",["hand","inside"]⟩
def before := [(bag,"pack"),(MountPath.mk "ada" ["back","inside"],"lamp")]
def after := [(hand,"pack"),(pocket,"map")]
def give : Edit := .move ⟨bag,hand⟩
def edits : List Edit := [give,.consume pocket "lamp",.grant pocket "map"]

#guard PlacementEdit.check ["ada","bo"] before after edits == none
#guard PlacementEdit.check ["ada","bo"] before [] [give,.consume hand "pack"] ==
  some (.nonempty 1 hand)
#guard PlacementEdit.check ["ada","bo"] before after [give,.grant pocket "map"] ==
  some (.occupied 1 pocket)
```

Use `plan.editAudit roots Asset.id editsForSignal` to check all accepted inputs. Return an ordered list of edits for each signal. The audit reads the initial placements from the model and checks mount rules at input boundaries. It requires a fixed roster and includes every attachment under each listed root. For direct calls to `PlacementEdit.check`, supply complete snapshots with one item per occupied path.

Grant a container before granting its contents. Move or consume its children before consuming the container. A consumption must name the current item at the specified path. The first invalid edit reports its zero-based index within the input. After all edits, the check compares predicted and observed paths and item keys in any order.

`PlacementEdit.run_moves` proves that a sequence of moves behaves like `Relocation.run`. For every successful replay under a valid audit, `MountPlan.edit_balance` proves that each item's final count plus consumption equals its starting count plus grants.

### Check joins and departures during a handoff

Bo joins before Ada hands over a pack. Ada can leave once the transfer succeeds. Both the pack and its contents must appear under Bo's hand.

```lean
import Gamelib.Verification.Relocation
open Gamelib

abbrev Event := RosterEdit String String String
def bag : MountPath String String := ⟨"ada",["back"]⟩
def hand : MountPath String String := ⟨"bo",["hand"]⟩
def give : Event := .equipment (.move ⟨bag,hand⟩)
def owners (moved : Bool) := if moved then ["bo"] else ["ada"]

def team : MountPlan Bool Bool Event String String Unit Unit Unit where
  parts moved :=
    [⟨⟨if moved then "bo" else "ada","",()⟩,
       [⟨if moved then "hand" else "back","pack"⟩]⟩,
     ⟨⟨"pack","",()⟩,[⟨"inside","lamp"⟩]⟩,
     ⟨⟨"lamp","",()⟩,[]⟩]
  accept _ _ := true
  rules _ := []
  compare _ _ _ := true
  changes _ _ _ := []

def game : System Bool Bool Event where
  initial := false
  step moved safe :=
    if moved then none
    else some ⟨true,if safe then [.join "bo",give,.leave "ada"]
                     else [.join "bo",.leave "ada",give]⟩

def checks := team.rosterAudit owners Asset.id (fun e => [e])
#guard checks.diagnose game [true] == none
#guard checks.findIssue game [true,false] 1 == .found [false]
#guard checks.diagnose game [false] == some (.inr (.stillEquipped 1 bag))
```

`rosterAudit` reads the initial roster and placements from the model. Supply the active owner IDs for each state. Order and duplicate IDs in this list do not affect membership. Each listed owner must exist in the assembly. Parts outside the roster can remain in the catalog.

The individual `.join` and `.leave` edits require empty hands. Use a [loadout](#bring-equipment-into-and-out-of-the-party) to record an equipped arrival or departure in one event. Before departure, transfer or consume all attachments. Repeated joins and departures of absent owners fail at the offending edit. The index starts at zero for each input and includes equipment edits. The final roster must agree with the recorded changes even if nobody carries anything.

`RosterEdit.check_iff` characterizes agreement of both the roster and the complete placement list. For each successful replay under a valid audit, `MountPlan.roster_members` accounts for joins and departures per owner. `MountPlan.roster_balance` accounts for grants and consumption per item across changes of ownership.

### Bring equipment into and out of the party

A recruit arrives with a pack and a lamp. List the lamp first if that matches the design sheet. Both paths are relative to the recruit.

```lean
import Gamelib.Verification.Relocation
open Gamelib

def kit : Loadout String String :=
  [(["back","inside"],"lamp"),(["back"],"pack")]

inductive Event where
  | arrive | depart

def edits : Event → List (RosterEdit String String String)
  | .arrive => RosterEdit.joinWith "ada" kit
  | .depart => RosterEdit.leaveWith "ada" kit

#guard RosterEdit.check [] ["ada"] [] (kit.placements "ada") (edits .arrive) == none
#guard RosterEdit.check ["ada"] [] (kit.placements "ada") [] (edits .depart) == none
#guard RosterEdit.check ["ada"] [] (kit.placements "ada") []
  (RosterEdit.leaveWith "ada" [(["back"],"pack")]) ==
    some (.equipment (.nonempty 0 ⟨"ada",["back"]⟩))
```

Pass `edits` to `plan.rosterAudit owners Asset.id edits`. Use the expected equipment for each event. If a recruit gives away the lamp before leaving, remove it from the departure list.

`joinWith` joins the owner and grants items in increasing path depth. `leaveWith` consumes items in reverse order and then removes the owner. Both keep duplicate entries so the check can report a repeated path. An empty list describes an unequipped owner. An empty path names the owner and fails as an item location. Diagnostic indices count the expanded edits from zero.

The item balance counts arriving equipment as grants and departing equipment as consumption. `RosterEdit.run_joinWith` and `RosterEdit.run_leaveWith` account for the exact changes to the placement list. `RosterEdit.leaveWith_exact` proves that a successful departure lists every item the owner carried at departure, including repeated item keys at distinct paths.

### Require a matching asset in either hand

Exactly one hand must hold a blue brass lantern. A blue bag in one hand and an amber lantern in the other fail the rule.

```lean
import Gamelib.Presentation.Assembly
open Gamelib

abbrev Look := Visual String String RGB
abbrev RuleForPart := VisualRule String String String RGB
def blue : RGB := ⟨0,100,220⟩
def amber : RGB := ⟨230,160,50⟩

def courier (left right : String) : Assembly String String Look :=
  [⟨⟨"body","",⟨"body","cloth",blue⟩⟩,[⟨"left",left⟩,⟨"right",right⟩]⟩,
   ⟨⟨"bag","",⟨"bag","cloth",blue⟩⟩,[]⟩,
   ⟨⟨"warm","",⟨"lantern","brass",amber⟩⟩,[]⟩,
   ⟨⟨"cool","",⟨"lantern","brass",blue⟩⟩,[]⟩]

def oneLamp : MountQuota String String RuleForPart where
  paths := [⟨"body",["left"]⟩,⟨"body",["right"]⟩]
  rules := [.geometry "lantern",.material "brass",.color blue]
  count := ⟨1,1,by decide⟩

#guard (courier "bag" "cool").auditQuotas VisualRule.accepts [oneLamp] == []
#guard (courier "bag" "warm").auditQuotas VisualRule.accepts [oneLamp] == [.count 0 0 []]
#guard match (courier "bag" "warm").explainQuota VisualRule.accepts oneLamp with
  | .ok report =>
    report.shortage == 1 && report.misses == [
      .atPath "body" ["left"] (.rejected "bag" (.geometry "lantern")),
      .atPath "body" ["left"] (.rejected "bag" (.material "brass")),
      .atPath "body" ["right"] (.rejected "warm" (.color blue))]
  | .error _ => false
#guard (courier "cool" "cool").mountCount VisualRule.accepts oneLamp == 2
#guard (courier "cool" "cool").mountCount VisualRule.accepts {oneLamp with unit := .asset} == 1
```

`MountQuota` counts distinct candidate paths by default. Set `unit := .asset` to count distinct asset IDs across those paths. Repeating a path never increases the count. Both bounds are inclusive. An empty rule list counts every resolved candidate. A missing path contributes zero. Use `Assembly.audit` as well when a particular path must exist.

`auditQuotas` reports structural errors first and skips counting on invalid assemblies. Each failed quota reports its zero-based index, actual count and all matching path and ID pairs. Several paths can identify the same asset even when it counts once. `matchingMounts` and `mountCount` skip structural validation.

Use `explainQuota` to inspect a single quota. The left hand holds a bag with the wrong shape and material. The right hand holds a lantern with the wrong color. Recoloring that lantern would meet the quota.

The report gives the actual count, shortage below the minimum, excess above the maximum and matching paths with asset IDs. Its `misses` list shows the first missing part or slot on each unresolved path and every failed rule on resolved paths. A passing quota can still have misses. Structural errors return `.error` with the assembly issues.

`explainQuota_spec` proves that the hits and count agree with the quota checks and that the misses agree with auditing every distinct candidate individually. `explainQuota_ok_iff` proves that the quota passes exactly when shortage and excess are both zero.

`auditQuotas_iff` characterizes an empty report. `mem_matchingMounts` and `mountCount_pos` prove that each match resolves to one asset that meets every rule.

### Check details under every matching mount

The courier can carry a lantern in either hand. Require exactly one lantern, a brass frame and a blue glass pane. The bag in the other hand needs no pane.

```lean
import Gamelib.Presentation.Assembly
open Gamelib

abbrev Look := Visual String String RGB
abbrev RuleForPart := VisualRule String String String RGB
def blue : RGB := ⟨0,100,220⟩
def amber : RGB := ⟨230,160,50⟩

def outfit (hand : String) (tint : RGB) : Assembly String String Look :=
  [⟨⟨"body","",⟨"body","cloth",blue⟩⟩,
    [⟨hand,"lamp"⟩,⟨if hand == "left" then "right" else "left","bag"⟩]⟩,
   ⟨⟨"bag","",⟨"bag","cloth",blue⟩⟩,[]⟩,
   ⟨⟨"lamp","",⟨"lantern","brass",amber⟩⟩,[⟨"window","pane"⟩]⟩,
   ⟨⟨"pane","",⟨"pane","glass",tint⟩⟩,[]⟩]

def lamp : MountGroup String String RuleForPart where
  quota := {
    paths := [⟨"body",["left"]⟩,⟨"body",["right"]⟩]
    rules := [.geometry "lantern"]
    count := ⟨1,1,by decide⟩ }
  each := [⟨[],[.material "brass"],some ["window"]⟩,
           ⟨["window"],[.material "glass",.color blue],some []⟩]

#guard (outfit "left" blue).auditGroups VisualRule.accepts [lamp] == []
#guard (outfit "right" blue).auditGroups VisualRule.accepts [lamp] == []
#guard (outfit "right" amber).auditGroups VisualRule.accepts [lamp] ==
  [.detail 0 ⟨"body",["right"]⟩ "lamp" ["window"] (.rejected "pane" (.color blue))]
```

Use `quota.rules` to select the parts to count. Put properties that every selected part must have in `each`. This separation lets a lantern with the wrong frame count as a lantern and produce a material error. A detail with path `[]` checks the selected part itself. Longer paths start there. To make lanterns optional, set the minimum count to zero.

`auditGroups` checks the assembly structure first. On a valid assembly, each group reports its count failure, if any, followed by all detail failures. The report keeps the zero-based group index, original path, selected ID and relative path. Repeated paths count once. With `unit := .asset`, a shared lantern counts once but each distinct hand still receives its own detail checks.

`auditGroups_iff` characterizes an empty report. `auditGroups_resolves` proves that every required detail resolves under the selected asset and satisfies all its rules.

### Compare mounted assets

Three costume badges must use distinct asset IDs and the same enamel color. The designer can change the color without editing the rule. A shared asset fails the ID check even when the slots differ.

```lean
import Gamelib.Presentation.Assembly
open Gamelib

def badges (last : Nat) : Assembly Nat Nat (Visual Unit Unit RGB) :=
  let enamel : Visual Unit Unit RGB := ⟨(),(),⟨24,60,150⟩⟩
  [⟨⟨0,"costume",enamel⟩,[⟨1,10⟩,⟨2,20⟩,⟨3,last⟩]⟩,
   ⟨⟨10,"left",enamel⟩,[]⟩,⟨⟨20,"right",enamel⟩,[]⟩,⟨⟨30,"center",enamel⟩,[]⟩]

def paths : List (MountPath Nat Nat) := [⟨0,[1]⟩,⟨0,[2]⟩,⟨0,[3]⟩]
def checks : List (MountPair Nat Nat VisualRelation) :=
  MountPair.allPairs [.different .id,.same .color] paths

#guard (badges 30).auditPairs VisualRelation.accepts checks == []
#guard (badges 10).auditPairs VisualRelation.accepts checks ==
  [.rejected ⟨0,[1]⟩ ⟨0,[3]⟩ 10 10 (.different .id)]
```

Use one `MountPair` to compare two paths, even across different roots in the same assembly. Both paths must resolve. Each failed comparison includes both paths, both resolved IDs and the rule. Structural errors take precedence. Use `VisualRelation.same` or `VisualRelation.different` with `.id`, `.geometry`, `.material` or `.color`. For other relations, supply a function that takes a rule and two assets in left-to-right order.

`auditPairs_iff` proves that an empty report requires a valid structure and all comparisons to hold. `MountPair.allPairs` compares each earlier position with each later one, including repeated paths. The theorem `auditPairs_allPairs_iff` connects this check to Lean's `List.Pairwise`. An empty or singleton list generates no pairs. Use `Assembly.audit` to require individual paths regardless of group size.

## Catalog selection

### Select compatible assets from a catalog

The costume needs three enamel badges with distinct IDs and a shared color. Two blue badges and one red badge can fill any two slots. A third blue badge makes the full costume possible.

```lean
import Gamelib.Presentation.Selection.Basic
open Gamelib

abbrev Badge := Asset String (Visual Unit String RGB)
abbrev Rule := VisualRule String Unit String RGB
def blue : RGB := ⟨24,60,150⟩
def red : RGB := ⟨190,30,20⟩
def badge (name : String) (color : RGB) : Badge :=
  ⟨name,"",⟨(),"enamel",color⟩⟩

def stock := [badge "wave" blue,badge "leaf" red,badge "star" blue]
def slots := ["left","right","center"]
def plan (catalog : List Badge) :=
  AssetPlan.ofRules catalog VisualRule.accepts VisualRelation.accepts
    (fun _ => [.material "enamel"] : String → List Rule)
    (fun _ _ => [.different .id,.same .color])

#guard (plan stock).canAssign ["left","right"]
#guard !((plan stock).canAssign slots)
#guard match (plan stock).select slots with
  | .conflict core => core == slots
  | _ => false
#guard (plan stock).viableIds ["left","right"] "left" == some ["wave","star"]
#guard (plan stock).viableIds slots "left" == some []

def available := plan (stock ++ [badge "moon" blue])
#guard match available.select slots with
  | .selected bs => bs.map (fun b => (b.1,b.2.id)) ==
    [("left","wave"),("right","star"),("center","moon")]
  | _ => false

def costume : Badge := ⟨"costume","",⟨(),"cloth",blue⟩⟩
#guard (available.assemble costume slots).any fun parts =>
  parts.issues.isEmpty &&
  (parts.resolve "costume" ["center"]).any (·.id == "moon") &&
  (parts.auditPairs VisualRelation.accepts
    (MountPair.allPairs [.same .color,.different .id]
      (slots.map fun s => ⟨"costume",[s]⟩))).isEmpty
```

Supply a rule list for each slot and a relation list for each ordered pair of distinct slots. The search checks both directions. For a one-way requirement, return an empty list in the other direction. Assets can fill multiple slots unless a rule forbids reuse. The same predicates work with `Assembly.audit` and `Assembly.auditPairs` after mounting. Selection alone does not check the mount hierarchy.

Use `assemble` to attach the selected assets directly to a root. The search excludes candidates with the root ID before choosing a combination. If assembly returns `none`, use `(available.forRoot costume).select slots` for the corresponding diagnostic. Duplicate IDs anywhere in the catalog still cause failure.

`assemble_iff` characterizes success by unique IDs, unique slots and a feasible selection with the root reserved. `assemble_valid` proves that the assembly passes structural checks and each requested path resolves to the complete selected asset. `assemble_exact` rules out extra slots, unused assets and duplicate entries. Several slots can share one leaf. The root comes first, followed by the used assets in catalog order.

For nested instances, use [path-based selection](#assemble-nested-assets). You can also construct the parts and child lists directly. To prove structural validity with `Assembly.issues_eq_nil_of_rank`, show that IDs and sibling slots are unique, every child exists, and a natural number assigned to each ID strictly decreases along each link. Each rank must be at most the number of parts.

`select` checks for duplicate catalog IDs before duplicate slot names. It then tries eligible assets in catalog order. `select_sound` proves that a successful result fills every requested slot in order. A conflict identifies a failing sublist of slots. Every proper sublist of that conflict admits a selection. Other conflicts may remain elsewhere.

Use `candidates` for local eligibility. `choices` pairs each candidate with its slot. `compatible` checks both directed relations between two bindings. `fits_iff` connects the resulting assignment problem to `AssetPlan.Fits` and `feasible_iff` gives the same equivalence for existence.

Use `canAssign` to test whether the catalog can fill all slots together. It returns false for duplicate catalog IDs, duplicate slots or an unsatisfiable selection. It skips conflict analysis. Use `select` when you need the bindings or a reason for failure.

Use `viableIds` for IDs that occur in at least one complete selection, as proved by `viableIds_iff`. An unknown slot or duplicate identifiers give `none`. A valid slot list with no solution gives `some []`. Each candidate can require a separate search, and the worst case is exponential in the number of slots.

### Select assets under a shared quota

A courier carries a bag and a blue lantern. Either hand can hold either item. The bag comes first in the catalog, so selecting each hand independently would give the courier two bags.

```lean
import Gamelib.Presentation.Selection
open Gamelib

abbrev Look := Visual String String RGB
def blue : RGB := ⟨0,100,220⟩
def body : Asset String Look := ⟨"courier","",⟨"body","cloth",blue⟩⟩
def gear : AssetPlan String String Look where
  catalog := [⟨"bag","",⟨"bag","cloth",blue⟩⟩,
              ⟨"lamp","",⟨"lantern","brass",blue⟩⟩]
  eligible _ _ := true

def hands := ["left","right"]
def lamp : MountQuota String String (VisualRule String String String RGB) where
  paths := hands.map fun hand => ⟨body.id,[hand]⟩
  rules := [.geometry "lantern",.color blue]
  count := ⟨1,1,by decide⟩

def ready (parts : Assembly String String Look) :=
  (parts.auditQuotas VisualRule.accepts [lamp]).isEmpty

def oneBlueLamp : Assignment.CountRule (String × Asset String Look) :=
  ⟨fun b => lamp.rules.all (fun r => VisualRule.accepts r b.2),lamp.count⟩

#guard (gear.assembleCounted body hands [oneBlueLamp]).any ready

inductive Loadout where
  | oneLamp
  | twoBags

def countRule : Loadout → Assignment.CountRule (String × Asset String Look)
  | .oneLamp => oneBlueLamp
  | .twoBags => ⟨fun b => b.2.id == "bag",⟨2,2,by decide⟩⟩

#guard gear.diagnoseCounts body hands countRule [.oneLamp,.twoBags]
  matches .conflict [.oneLamp,.twoBags]
#guard gear.diagnoseCounts body hands countRule [.oneLamp,.twoBags] ready
  matches .conflict [.twoBags]

def penalty : Loadout → Nat
  | .oneLamp => 5
  | .twoBags => 2

#guard (gear.repairCounts body hands countRule penalty [] [.oneLamp,.twoBags]).any
  fun (parts,unmet,total) => ready parts && (unmet matches [.twoBags]) && total == 2
#guard gear.repairCounts body hands countRule penalty [.twoBags] [.oneLamp]
  matches some (_, [.oneLamp], 5)

def prices : List (Assignment.CountCost (String × Asset String Look)) :=
  [⟨oneBlueLamp,5,1⟩, ⟨countRule .twoBags,3,0⟩]

#guard (gear.balanceCounts body hands [] prices).any fun (parts,total) =>
  ready parts && total == 3
#guard (gear.balanceCounts body hands [countRule .twoBags] prices).map Prod.snd == some 5

def mounting : Assignment.Objective (String × Asset String Look) :=
  .additive fun (hand,item) => if hand == "right" && item.id == "lamp" then 4 else 0

#guard (gear.minimizeWith body hands [oneBlueLamp]
    (mounting.add (.counts prices))).any fun (parts,total) =>
  total == 3 && (parts.resolve body.id ["left"]).any (·.id == "lamp")

#guard (gear.assemble body hands).any (fun parts => !ready parts)
#guard (gear.assembleWhere body hands ready).any fun parts =>
  (parts.resolve body.id ["left"]).any (·.id == "bag") &&
  (parts.resolve body.id ["right"]).any (·.id == "lamp")
```

`assembleWhere` reserves the root ID and fills each requested slot with a direct attachment. It tries slots in the supplied order and candidates in catalog order. It checks eligibility and both directions of each pairwise relation before applying the final predicate to a complete assembly. A failed predicate sends the search back to the remaining choices. The number of complete combinations can grow exponentially. Put single-slot checks in `eligible` and pairwise checks in `relates` to prune candidates early.

`assembleWhere_spec` proves that a returned assembly has valid links, resolves every selected asset and passes the final check. By `assembleWhere_iff`, failure means duplicate catalog IDs, duplicate slots or no satisfying assignment. `AssetPlan.joined` builds the assembly from given bindings without checking them. For other kinds of assignments, use `Assignment.solveWhere` with a predicate on the selected list.

Use `assembleCounted` when the rule counts slots. Each `Assignment.CountRule` tests a slot and its proposed asset. A shared asset counts once per matching slot. Include the slot in the test to restrict the count to selected locations. To count distinct IDs, pass a final predicate using `MountQuota` with `unit := .asset`.

For each count rule, the search adds the current count to the number of remaining slots where every candidate matches. This gives a lower bound. Counting slots with at least one matching candidate gives the corresponding upper bound. If the resulting range misses the required interval, the search skips the entire branch. Other constraints may still rule out counts inside that range.

`Assignment.solveCounted_eq` proves that pruning returns the same first assignment as testing the counts on complete combinations with `solveWhere`. `AssetPlan.assembleCounted_spec` proves that a returned assembly meets all counts and the optional final predicate. With unique catalog IDs and slots, `none` rules out every assignment meeting those conditions.

Use `diagnoseCounts` to find which named counts conflict. Two hands can hold one lamp or two bags. Requiring both fails. When the final check `ready` already requires a lamp, the two-bag rule alone causes the conflict.

The result distinguishes duplicate catalog IDs, duplicate slots, failure even without counts (`.impossible`), a valid assembly (`.assembled`) and a nonempty list of conflicting labels (`.conflict`). The search keeps the root, slots, base constraints and final check fixed. On failure it can repeat the search once per label.

`diagnoseCounts_spec` proves that the reported labels form an infeasible sublist and every proper sublist is feasible. Input order can affect which conflict you see. Another conflict may have fewer labels.

Use `repairCounts` to keep mandatory counts and minimize the total penalty for missed preferences. In the example, skipping the lamp costs 5 and skipping the two-bag rule costs 2. When both are preferences, the solver picks a lamp and a bag. Making the two bags mandatory forces a penalty of 5.

The result contains the assembly, missed labels in input order and the total penalty. Each missed occurrence costs its full weight regardless of the shortage or excess. Zero-cost misses still appear in the list. Equal totals can have different solutions. Duplicate IDs, repeated slots or infeasible mandatory checks return `none`. The search can explore exponentially many preference subsets and assignments.

`AssetPlan.repairCounts_spec` proves the assembly passes the final check, meets all required counts and has minimum penalty across all eligible combinations. For arbitrary rows of choices, `Assignment.repairCounts` gives the same guarantee under the supplied compatibility and final checks.

Use `balanceCounts` when the size of a shortage matters. Each `Assignment.CountCost` specifies a preferred count interval, a cost per missing unit and a cost per excess unit. Counts inside the interval cost zero. The example charges 5 for a missing lamp, 1 for each extra lamp and 3 for each missing bag.

| Contents | Lamp penalty | Bag penalty | Total |
| --- | ---: | ---: | ---: |
| Two bags | 5 | 0 | 5 |
| One lamp and one bag | 0 | 3 | 3 |
| Two lamps | 1 | 6 | 7 |

The first call picks one lamp and one bag. The second requires two bags, so the missing lamp costs 5. Both calls return the assembly and total cost. Duplicate catalog IDs, repeated slots or infeasible mandatory checks return `none`.

`Assignment.balanceCounts_spec` and `AssetPlan.balanceCounts_spec` prove that the total is minimal among all assignments passing the required counts and final check. The search keeps the first solution in input order on ties. It bounds each count using the remaining slots that must or could contribute, then skips branches whose minimum possible cost cannot improve the best result so far. In the worst case it visits every combination.

#### Combine mounting costs and quotas

The example requires one blue lamp. Mounting it on the right costs four extra units. The left hand has no mounting charge, so the cheapest assembly places the lamp there and pays three units for the missing second bag.

`AssetPlan.minimizeWith` checks the same slot, catalog, count and final assembly requirements as `balanceCounts`. `Assignment.minimizeWith` works on arbitrary candidate rows. Both return the first minimum in search order. Their `minimizeWith_spec` theorems prove that the reported score is minimal.

- `Objective.additive` charges each selected occurrence. Its lower bound includes the cheapest remaining choice in each unfilled row.
- `Objective.counts` charges for missing and excess units.
- `Objective.shared` charges once per resource key across the selection.
- `Objective.ofScore` prices a complete selection, for example by comparing the final layout to a reference. Its lower bound is zero.
- `Objective.add` sums two scores and their lower bounds.

A custom `Objective` supplies a score, a lower bound and a proof that the bound holds for every completion. The bound receives the selected prefix in reverse order and the remaining rows after compatibility filtering. Better bounds can skip more combinations. The search can still visit every complete assignment.

#### Charge once for shared resources

A menu needs a confirm sound and a cancel sound. The standalone clips cost four units each. The alternate clips use one shared bank that costs six units. Both choices in each row also use a common mixer that costs one unit.

```lean
import Gamelib.Verification.Assignment.Shared
open Gamelib

abbrev Clip := String × List String

def clips : List (List Clip) :=
  [[("confirm",["mixer","a"]), ("confirm-alt",["mixer","bank"])],
   [("cancel",["mixer","b"]), ("cancel-alt",["mixer","bank"])]]

def size : String → Nat
  | "mixer" => 1
  | "bank" => 6
  | _ => 4

def memory : Assignment.Objective Clip := .shared Prod.snd size

#guard Assignment.forcedKeys Prod.snd clips == ["mixer"]
#guard (Assignment.minimizeWith (fun _ _ => true) clips [] memory).any fun (chosen,total) =>
  chosen.map Prod.fst == ["confirm-alt","cancel-alt"] &&
    Assignment.sharedKeys Prod.snd chosen == ["mixer","bank"] && total == 7

def threeKeys : Assignment.Limit Clip := .distinct Prod.snd ⟨3,3,by decide⟩
#guard (Assignment.minimizeWithin (fun _ _ => true) clips [] [threeKeys] memory).any
  fun (chosen,total) => Assignment.sharedKeys Prod.snd chosen == ["mixer","a","b"] && total == 9
```

`Objective.shared` charges each resource key once across the whole selection, including keys repeated within an item. Supply a stable key and one price per resource. The example assumes that the two sounds stay loaded together. If each occurrence also needs its own buffer, add an `Objective.additive` charge for that buffer.

`Limit.distinct` sets an inclusive range for the number of keys. Requiring three keys excludes the two clips that share the bank. The solver drops a branch if selected and forced keys exceed the maximum or if all remaining candidates together cannot supply enough keys. Each row contributes at most the largest number of new keys offered by one candidate. The solver also checks this upper bound. Both bounds can still overestimate the number of keys when choices in different rows conflict.

`sharedKeys` lists the selected keys in order of first use. `forcedKeys` finds keys common to every candidate of at least one nonempty row. With nonempty rows, `mem_forcedKeys_iff` proves that these are exactly the keys used by every independent selection. Extra constraints can force more keys. The search combines forced keys with those already selected to bound the cost of each branch.

#### Minimize peak memory across loading windows

The menu texture stays loaded through tick 4. Both transition variants reuse it during the fade. The first variant loads the next texture at tick 3, while the second waits until tick 5. The two textures cost four and six units.

```lean
import Gamelib.Verification.Residency
open Gamelib

inductive Scene where
  | menu | early | late
  deriving BEq

def windows : Scene → List (Booking Unit String)
  | .menu => [⟨(),"menu",⟨0,5,by decide⟩⟩]
  | .early => [⟨(),"menu",⟨3,5,by decide⟩⟩,⟨(),"next",⟨3,9,by decide⟩⟩]
  | .late => [⟨(),"menu",⟨3,5,by decide⟩⟩,⟨(),"next",⟨5,9,by decide⟩⟩]

def pool : Capacity String := ⟨7,fun key => if key == "menu" then 4 else 6⟩
def objective := Assignment.Objective.peakShared () windows pool.cost

#guard objective.score [.menu,.early] == 10
#guard Assignment.minimizeWith (fun _ _ => true) [[.menu],[.early,.late]] [] objective
  == some ([.menu,.late],6)

def early := [Scene.menu,.early].flatMap windows
#guard (pool.sharedOverloadWindows () early).map (fun (p : Window × List String) => (p.1.start,p.1.stop,p.2))
  == [(3,5,["menu","next"])]

def selected := [Scene.menu,.late].flatMap windows
#guard (pool.sharedOverloadWindows () selected).isEmpty
def tick := Capacity.peakTimeBy () selected pool.sharedLoad
#guard tick == 5
#guard (Capacity.activeAt () selected tick).eraseDups == ["next"]
```

The early transition exceeds the limit on ticks 3 and 4. The late transition fits even though two bookings reference the menu texture on those ticks. `sharedOverloadWindows` splits intervals at every booking boundary in the pool and lists each active key once in booking order. `sharedOverloadWindows_iff` proves the report covers exactly the over-budget ticks and gives the distinct keys at each tick.

A booking names the pool, resource key and half-open window. A key costs its full size whenever at least one booking for it is active in that pool. Releasing one reference leaves the resource loaded while another reference remains. Adjacent windows for different keys share no tick.

`Capacity.peakBy` accepts a score on the active list. It checks tick zero and each start and stop, so the time horizon can span large gaps. `peakBy_spec` proves the maximum and earliest peak tick. Use `sharedLoad` to charge shared keys once. For a sum that charges every occurrence, `Capacity.peak` uses a faster sweep.

`Assignment.peakShared_le_iff` proves that the score fits a limit exactly when every tick fits. The search bounds peak memory using selected and forced keys at each boundary. It can still visit every assignment. Include loading delays and any time the engine keeps an unused resource in the booking windows.

#### Minimize cumulative memory under a peak limit

Two loading plans peak at six MiB. Loading at tick 7 instead of tick 5 saves twelve MiB-ticks over the first ten ticks. A third plan uses fewer MiB-ticks but overlaps the menu and exceeds the peak limit.

```lean
import Gamelib.Verification.Residency
open Gamelib

inductive Plan where
  | menu | preload | onDemand | overlap
  deriving BEq

def schedule : Plan → List (Booking Unit String)
  | .menu => [⟨(),"menu",⟨0,5,by decide⟩⟩]
  | .preload => [⟨(),"scene",⟨5,10,by decide⟩⟩]
  | .onDemand => [⟨(),"scene",⟨7,10,by decide⟩⟩]
  | .overlap => [⟨(),"scene",⟨4,6,by decide⟩⟩]

def size (key : String) := if key == "menu" then 4 else 6
def peak := Assignment.Objective.peakShared () schedule size
def total := Assignment.Objective.totalShared () schedule size 10
def rows := [[Plan.menu],[.preload,.onDemand,.overlap]]

#guard total.score [.menu,.preload] == 50
#guard total.score [.menu,.onDemand] == 38
#guard total.score [.menu,.overlap] == 32
#guard Assignment.minimizeWithin (fun _ _ => true) rows [] [⟨peak,6⟩] total
  == some ([.menu,.onDemand],38)
```

`Assignment.totalShared_eq` equates the score with the sum of distinct resource sizes at each tick in `[0, stop)`. The peak constraint covers the entire schedule, including ticks after the scoring period. Choose a stop time that covers the period you want to compare.

For a custom cost, `Capacity.integralBy` multiplies the score of each active list by the number of ticks until the next boundary or the end of the period. The score for an empty list applies to idle ticks. `integralBy_eq` proves that this calculation matches a tick-by-tick sum.

#### Choose between keeping and reloading an asset

The map opens twice. Keeping its four MiB texture loaded between visits saves a second load and costs eight extra MiB-ticks. With a budget of 24 MiB-ticks the optimizer keeps the texture. At 23 it releases the texture between visits.

```lean
import Gamelib.Verification.Residency
open Gamelib

inductive Visit where
  | first | second | keep | release
  deriving BEq

def windows : Visit → List (Booking Unit String)
  | .first => [⟨(),"map",⟨0,2,by decide⟩⟩]
  | .second => [⟨(),"map",⟨4,6,by decide⟩⟩]
  | .keep => [⟨(),"map",⟨2,4,by decide⟩⟩]
  | .release => []

def loads := Assignment.Objective.acquisitions () windows (fun _ => 1)
def memory := Assignment.Objective.totalShared () windows (fun _ => 4) 6
def choose (limit : Nat) := Assignment.minimizeWithin (fun _ _ => true)
  [[Visit.first],[.second],[.release,.keep]] [] [⟨memory,limit⟩] loads

#guard choose 24 == some ([.first,.second,.keep],1)
#guard choose 23 == some ([.first,.second,.release],2)
#guard choose 15 == none
#guard Capacity.acquisitions () ([Visit.first,.second].flatMap windows)
  == [(0,"map"),(4,"map")]
```

`Capacity.acquisitions` assumes an empty pool before tick zero. It returns one time and key pair whenever a key becomes active after being absent on the preceding tick. Adjacent and overlapping bookings share a load. The report covers the entire schedule. `mem_acquisitions`, `acquisitions_nodup` and `acquisitions_order` prove which pairs appear, their uniqueness and their time order.

Use `Capacity.acquisitionCost` to sum a price per key across all loads. Give `Assignment.Objective.acquisitions` the same prices to minimize that cost. The search counts each required key once in its lower bound because a later choice can fill an idle interval and remove a reload.

#### Carry assets across a scene transition

The previous scene ends with the map and title textures in memory. The next scene uses the map immediately, closes it for two ticks and reopens it. The title leaves memory at tick zero. The map loads once at tick 4.

```lean
import Gamelib.Verification.Residency
open Gamelib

def previous : List (Booking Unit String) :=
  [⟨(),"map",⟨3,8,by decide⟩⟩,⟨(),"title",⟨0,8,by decide⟩⟩]
def initial := Capacity.activeAt () previous 7

def visits : List (Booking Unit String) :=
  [⟨(),"map",⟨0,2,by decide⟩⟩,⟨(),"map",⟨4,6,by decide⟩⟩]

#guard Capacity.acquisitionsFrom () visits initial == [(4,"map")]
#guard Capacity.releasesFrom () visits initial == [(0,"title"),(2,"map"),(6,"map")]
#guard Capacity.acquisitionCostFrom () visits initial (fun _ => 10) == 10

def schedule (keep : Bool) :=
  if keep then ⟨(),"map",⟨2,4,by decide⟩⟩ :: visits else visits

def loads := Assignment.Objective.acquisitionsFrom () schedule initial (fun _ => 1)
#guard Assignment.minimizeWith (fun _ _ => true) [[false,true]] [] loads == some ([true],0)
```

Pass the keys active on the tick immediately before the transition for the same pool. Duplicate references count once. An initial key needs a booking from tick zero to stay resident. Include any idle time you intend to cover in that booking. Memory budgets use the new schedule's bookings.

`Capacity.active_iff_changes` proves that removing the released keys and adding the loaded keys at each tick gives exactly the scheduled set. Both reports include each time and key pair once, in time order. `releasesFrom` includes releases at the final stop, so use the last tick before that stop when handing assets to the next scene.

#### Limit loading costs across consecutive ticks

A scene loads six MiB of terrain at tick 2 and needs four MiB of music by tick 2. The budget allows six MiB in any two consecutive ticks. Loading the music at tick 1 separates the loads but still exceeds the budget. Moving it to tick 0 works.

```lean
import Gamelib.Verification.Residency
open Gamelib

inductive Asset where
  | terrain | musicAtZero | musicAtOne | musicAtTwo
  deriving BEq

def schedule : Asset → List (Booking Unit String)
  | .terrain => [⟨(),"terrain",⟨2,8,by decide⟩⟩]
  | .musicAtZero => [⟨(),"music",⟨0,8,by decide⟩⟩]
  | .musicAtOne => [⟨(),"music",⟨1,8,by decide⟩⟩]
  | .musicAtTwo => [⟨(),"music",⟨2,8,by decide⟩⟩]

def budget : Capacity String := ⟨6,fun k => if k == "terrain" then 6 else 4⟩
def plan := [Asset.terrain,.musicAtOne]
def windows := Capacity.acquisitionWindows () (plan.flatMap schedule) [] 2
#guard (budget.overloadWindows () windows).map
  (fun (p : Window × List String) => (p.1.start,p.1.stop,p.2)) == [(2,3,["music","terrain"])]

def rolling := Assignment.Objective.peakAcquisitions () schedule [] 2 budget.cost
def memory := Assignment.Objective.totalShared () schedule budget.cost 8
#guard Assignment.minimizeWithin (fun _ _ => true)
  [[Asset.terrain],[.musicAtTwo,.musicAtOne,.musicAtZero]] [] [⟨rolling,budget.limit⟩] memory
  == some ([.terrain,.musicAtZero],68)
```

`Capacity.acquisitionWindows` counts a load at tick `s` toward the budget at ticks in `[s, s + width)`. The report above flags tick 2, when loads from ticks 1 and 2 count together. Use `Capacity.overloadWindows` to charge each reload even if a key appears twice in one window. These windows describe budget accounting. The original bookings determine how long assets occupy memory.

Pass the keys already resident before tick zero in place of `[]`. A width of one checks simultaneous loads. Zero counts no loads. `Assignment.peakAcquisitions_le_iff` proves that the score fits the limit exactly when the sum of acquisition costs fits at every tick.

#### Keep a rolling budget across scene transitions

A title card loads four MiB at tick 1 and leaves memory at tick 2. The game switches scenes just before tick 3. The card still counts against a three-tick loading budget for the first tick of the new scene. Delaying a six MiB terrain load by one tick keeps the peak at six MiB.

```lean
import Gamelib.Verification.Residency
open Gamelib

def title : List (Booking Unit String) :=
  [⟨(),"card",⟨1,2,by decide⟩⟩]

def terrain (delay : Bool) : List (Booking Unit String) :=
  if delay then [⟨(),"terrain",⟨1,6,by decide⟩⟩]
  else [⟨(),"terrain",⟨0,6,by decide⟩⟩]

def nextScene := (LoadBudget.start () 3 []).advance title 3
def pool : Capacity String := ⟨6,fun k => if k == "card" then 4 else 6⟩
def peak := Assignment.Objective.peakAcquisitionsWithHistory terrain nextScene pool.cost

#guard nextScene.initial.isEmpty
#guard Capacity.activeAt () (nextScene.windows (terrain false)) 0 == ["card","terrain"]
#guard peak.score [false] == 10
#guard Assignment.minimizeWith (fun _ _ => true) [[false,true]] [] peak == some ([true],6)
```

Call `advance scene cut` before tick `cut` on the current scene's clock. Pass the returned budget to the next scene, whose clock starts at zero. A zero-length scene preserves the budget. Loads scheduled at or after the cut in the outgoing scene never enter the next budget.

`LoadBudget.advance_initial` identifies the keys still resident at the transition. `LoadBudget.active_prior` proves which earlier charges remain at each new tick. `LoadBudget.load_windows` adds those charges to the new loads, including repeat loads of the same key. The objective scores the new scene and the remaining charges. Check earlier peaks in the scene where they occurred.

#### Find the earliest affordable transition

A title screen loads a four MiB card at ticks 0 and 5. The next scene loads five MiB of terrain immediately. The budget allows seven MiB in any four consecutive ticks. A cut at tick 4 works because the first card load has expired. Waiting until tick 6 brings the second card load into the budget, so the next opportunity is tick 9.

```lean
import Gamelib.Time.Transition
open Gamelib

def title : List (Booking Unit String) :=
  [⟨(),"card",⟨0,1,by decide⟩⟩,⟨(),"card",⟨5,6,by decide⟩⟩]
def level : List (Booking Unit String) :=
  [⟨(),"terrain",⟨0,10,by decide⟩⟩]
def pool : Capacity String := ⟨7,fun k => if k == "card" then 4 else 5⟩
def budget : LoadBudget Unit String := .start () 4

#guard budget.earliestTransition title level pool 1 10 == some 4
#guard budget.earliestTransition title level pool 5 5 == some 5
#guard budget.earliestTransition title level pool 6 8 == none
#guard budget.earliestTransition title level pool 6 10 == some 9
```

Both search bounds are inclusive. At the cut the new scene replaces the outgoing scene, so a cut at tick 5 skips the second card load. `LoadBudget.FitsAt` checks every outgoing tick before the cut and every incoming tick with the carried charges. `earliestTransition_spec` proves that the answer is the first feasible cut, or that no cut in the range works.

The search splits the range at booking boundaries, load times and overload starts. Within each part, delaying a cut can only reduce the remaining charges. `Threshold.firstBetween?` uses binary search within each part. For a custom test, a break at tick `n` allows it to change from passing to failing at `n + 1`.

#### Find a cut that fits graphics, audio and cue timing

Graphics can switch at tick 4, and audio can switch at tick 6. A second graphics load at tick 5 blocks ticks 6 through 8. The first common cut is tick 9. The cue allows the switch at tick 10.

```lean
import Gamelib.Verification.Residency
open Gamelib

def graphics := (LoadBudget.start () 4 ([] : List Nat)).transitionRule
  [⟨(),0,⟨0,1,by decide⟩⟩,⟨(),0,⟨5,6,by decide⟩⟩]
  [⟨(),1,⟨0,2,by decide⟩⟩] ⟨7,fun key => if key == 0 then 4 else 5⟩

def audio := (LoadBudget.start () 6 ([] : List String)).transitionRule
  [⟨(),"menu",⟨0,1,by decide⟩⟩] [⟨(),"level",⟨0,2,by decide⟩⟩] ⟨1,fun _ => 1⟩

def cue := TransitionRule.during [⟨1,8,by decide⟩,⟨10,12,by decide⟩]
#guard (TransitionRule.all [graphics,audio]).earliest? 1 12 == some 9
#guard (TransitionRule.all [graphics,audio,cue]).earliest? 1 12 == some 10

inductive CheckId where
  | graphics | audio | cue
  deriving BEq

def rule : CheckId → TransitionRule
  | .graphics => graphics
  | .audio => audio
  | .cue => cue

#guard match TransitionRule.resolve rule 1 8 [.cue,.graphics,.audio] with
  | .error failed => failed == [.graphics,.audio]
  | .ok _ => false
```

Each rule uses the same clock. Asset types, prices and rolling widths can differ. `TransitionRule.during` accepts any tick in the listed half-open windows. An empty list of windows accepts no tick. `TransitionRule.all []` accepts every tick.

Use `TransitionRule.resolve` to get the earliest common cut or the items that conflict. In the example, graphics and audio already conflict by tick 8, so the report omits the cue. `resolve_spec` proves that every proper sublist of the conflict admits a cut. Input order can affect which conflict appears. If the lower bound exceeds the upper bound, the range itself is empty and the conflict is `[]`.

#### Allow for a delayed scene change

A scene change can take effect up to two ticks after the request. The cue permits ticks 4 and 5, then ticks 9 through 11. A request at tick 4 can miss the first window if it takes effect at tick 6. Tick 9 is the earliest request that covers every possible delay.

```lean
import Gamelib.Time.Transition
open Gamelib

def cue := TransitionRule.during [⟨4,6,by decide⟩,⟨9,12,by decide⟩]

#guard cue.firstFailure? 4 == some 6
#guard (cue.tolerate 1).earliest? 0 9 == some 4
#guard (cue.tolerate 2).earliest? 0 9 == some 9
#guard (cue.tolerate 5).test 4 == false
#guard (cue.longestWindow? 0 11).map (fun w => (w.start,w.stop)) == some (9,12)
```

`tolerate d` checks every tick from the request through the request plus `d`, including both endpoints. At tick 4 a five-tick delay ends at tick 9. Both endpoints pass, but the gap between them rules out the request. Apply `tolerate` to `TransitionRule.all` to protect a combination of loading budgets and timing rules.

The bounds passed to `earliest?` constrain the request. To enforce a deadline on the actual cut, include that deadline in the rule before applying `tolerate`. `longestWindow?` instead keeps the entire run inside the inclusive search bounds and returns a half-open window. Equal lengths favor the earliest start. It returns `none` if no tick passes.

`firstFailure_spec` identifies the first failure at or after a given tick, or proves all later ticks pass. `tolerate_iff` and `longestWindow_spec` prove coverage and optimal length. The search checks possible resets and uses binary search for the length, so large tick gaps need no per-tick scan.

#### Minimize the cost of missed transition cues

The player must finish reading before the scene changes. A music beat falls at tick 6 and a camera cut at tick 4. Missing the beat costs three points. Missing the camera cut costs one. The lowest-cost transition is at tick 6.

```lean
import Gamelib.Verification.Residency
open Gamelib

inductive Cue where
  | readingDone | beat | camera
  deriving BEq

def rule : Cue → TransitionRule
  | .readingDone => TransitionRule.during [⟨4,9,by decide⟩]
  | .beat => TransitionRule.during [⟨6,7,by decide⟩]
  | .camera => TransitionRule.during [⟨4,5,by decide⟩]

def price (cue : Cue) := if cue == .beat then 3 else 1

#guard match TransitionRule.prefer rule 0 8 price [.readingDone] [.beat,.camera] with
  | .ok choice => choice.tick == 6 && choice.missed == [.camera] && choice.total == 1
  | .error _ => false

#guard TransitionRule.tradeoffs rule 0 8 price [.readingDone] [.beat,.camera] ==
  [⟨4,[.beat],3⟩,⟨6,[.camera],1⟩]

def allowance := TransitionRule.withinPenalty [(rule .beat,3),(rule .camera,1)] 3
#guard (TransitionRule.all [rule .readingDone,allowance]).earliest? 0 8 == some 4
```

`prefer` enforces every required rule, then minimizes the sum of prices for missed preferences. Equal totals favor the earliest tick. The report preserves preference order, repeated entries and zero-price misses. If the required rules conflict, the error contains a conflicting sublist of those rules. `prefer_spec` proves the cost, tie order and conflict guarantees.

`tradeoffs` lists the first feasible cut and each subsequent cut that lowers the total cost. Waiting from tick 4 to tick 6 saves two points. Tick 5 misses both cues, so it adds no option. The list is empty if no cut satisfies the required rules.

`mem_tradeoffs_iff` proves that a cut appears exactly when it is feasible and every earlier feasible cut costs more. Each search starts after the previous result and requires a strictly lower cost. Large gaps between ticks or prices do not require a scan of every intermediate value.

Use `withinPenalty` when the maximum acceptable cost is fixed. The example allows three points, so the earlier camera cut becomes feasible. Both operations accept loading budgets built with `LoadBudget.transitionRule` alongside timing windows.

#### Reserve memory while waiting for a beat

The game needs a four MiB map texture ready for tick 9. Preparation takes two to four ticks, and the result can wait for up to four ticks. A request at tick 3 could finish at tick 5 while a five MiB preview still occupies memory. A request at tick 4 avoids that overlap and reuses the map already present at ticks 6 and 7.

```lean
import Gamelib.Time.Preparation
open Gamelib

def pool : Capacity String := ⟨7,fun key => if key == "map" then 4 else 5⟩
def scene : List (Booking Unit String) :=
  [⟨(),"preview",⟨5,6,by decide⟩⟩,⟨(),"map",⟨6,8,by decide⟩⟩]
def room := pool.roomFor () scene ["map"]
def request := TransitionRule.during [⟨2,5,by decide⟩]
def cut := TransitionRule.during [⟨8,12,by decide⟩]
def duration : Interval Nat := ⟨2,4,by decide⟩
def beats : List Cycle := [⟨1,4,by decide⟩,⟨3,6,by decide⟩]

#guard request.bufferedPlan? cut duration beats 8 11 4 == some ⟨3,9⟩
def selected := request.storedPlan? cut room duration beats 8 11 4
#guard selected == some ⟨4,9⟩
#guard selected.any fun p =>
  (pool.sharedOverloadWindows () (scene ++ p.reserve () ["map"] duration.first)).isEmpty
```

`Capacity.roomFor` counts each key once in the chosen pool. `storedPlan?` checks the storage rule at every waiting tick for every possible preparation time. It chooses the earliest cut and then the earliest request. A result that finishes exactly at the cut needs no waiting space.

`Plan.reserve` books the half-open interval from completion to the cut. Use the shortest possible duration to reserve the longest wait. `Stored.reserve_fits` proves that adding these reservations preserves the shared memory limit when the original scene fits.

#### Budget all three transition phases

The staging buffer needs three MiB until the map is ready. The map stays in memory until the cut. The next scene displays the preview for three ticks. At tick 5 the staging buffer and the preview need eight MiB together. At tick 9 both scenes use the same preview, so it costs five MiB in total.

```lean
import Gamelib.Time.Preparation
open Gamelib

def pool (limit : Nat) : Capacity String :=
  ⟨limit,fun key => if key == "map" then 4 else if key == "staging" then 3 else 5⟩
def scene : List (Booking Unit String) :=
  [⟨(),"preview",⟨5,6,by decide⟩⟩,⟨(),"map",⟨6,8,by decide⟩⟩,
   ⟨(),"preview",⟨9,11,by decide⟩⟩]
def phases : TransitionRule.Resources String :=
  { preparing := ["staging"], waiting := ["map"], playing := ["preview"], playTicks := 3 }
def selectPlan (limit : Nat) :=
  phases.plan? () scene (pool limit) (.during [⟨2,5,by decide⟩])
    (.during [⟨8,12,by decide⟩]) ⟨2,4,by decide⟩ [⟨9,12,by decide⟩] 8 11 4

#guard selectPlan 8 == some ⟨4,9⟩
#guard selectPlan 7 == none
#guard Capacity.activeAt () (phases.bookings () ⟨4,9⟩ 3) 7 == ["map"]
```

`Resources.bookings` takes the actual preparation duration. With a request at tick 4 and a duration of three ticks, the map replaces the staging buffer at tick 7. The preview replaces the map at tick 9. Empty phases add no bookings. Include later use in the scene schedule if it continues beyond `playTicks`.

`Resources.plan_spec` proves that the selected plan fits every allowed duration and minimizes the cut tick, then the request tick. A result of `none` rules out every plan under the given constraints. This includes cases where the original scene alone exceeds the limit at any tick.

#### Resume a schedule and find its remaining peak

A texture loads at tick 1 and leaves memory at tick 3. Its charge lasts through tick 4. Resuming at tick 3 preserves that charge, so a second load at tick 4 brings the four-tick total to ten.

```lean
import Gamelib.Time.Acquisition
open Gamelib

def scene : List (Booking Unit String) :=
  [⟨(),"texture",⟨1,3,by decide⟩⟩,⟨(),"music",⟨4,8,by decide⟩⟩]
def pool : Capacity String := ⟨8,fun key => if key == "texture" then 6 else 4⟩
def budget : LoadBudget Unit String := .start () 4
def original := budget.windows scene
def resumed := (budget.advance scene 3).windows (Booking.suffixAt 3 scene)

#guard pool.peakAfter () original 3 == 10
#guard pool.peakTimeAfter () original 3 == 4
#guard pool.peak () resumed == 10
#guard pool.peakTime () resumed == 1
#guard pool.peakAfter () original 5 == 4
#guard pool.peakTimeAfter () original 5 == 5
```

`Booking.suffixAt cut` discards bookings ending at or before the cut, clips ongoing bookings and shifts the remaining schedule to start at tick zero. Use `peakAfter` and `peakTimeAfter` on the original bookings to keep the original clock. They include the cut itself. If demand stays at zero, the earliest peak is the cut.

`LoadBudget.loadAt_advance_suffixAt` proves equal cost at every corresponding tick for any schedule and cut. `LoadBudget.peak_advance_suffixAt` proves that both calculations give the same maximum and that adding the cut to the resumed peak time recovers the earliest peak on the original clock.

#### Keep several budgets while minimizing delay

A transition can preload its textures to reduce delay. The fastest variant uses too much texture memory. The next variant plays too many voices. The third reaches both limits exactly. The fourth is cheaper to run but takes another tick.

```lean
import Gamelib.Verification.Residency
open Gamelib

structure Variant where
  texture : Nat
  voices : Nat
  delay : Nat
  deriving DecidableEq

def variants : List Variant := [⟨8,1,0⟩,⟨6,3,1⟩,⟨6,2,2⟩,⟨4,1,3⟩]

def bookings (v : Variant) : List (Booking Unit Variant) :=
  [⟨(),v,⟨2,7,by decide⟩⟩]

def selectVariant (memory voices : Nat) :=
  Assignment.minimizeWithin (fun _ _ => true) [variants] []
    [⟨.peakShared () bookings Variant.texture,memory⟩,⟨.additive Variant.voices,voices⟩]
    (.additive Variant.delay)

#guard (selectVariant 6 2).map Prod.snd == some 2
#guard (selectVariant 6 3).map Prod.snd == some 1
#guard (selectVariant 8 2).map Prod.snd == some 0
#guard (selectVariant 3 2).isNone

inductive Budget where
  | memory | voices | delay | storage

def cap : Budget → Assignment.Limit Variant
  | .memory => ⟨.peakShared () bookings Variant.texture,6⟩
  | .voices => ⟨.additive Variant.voices,1⟩
  | .delay => ⟨.additive Variant.delay,2⟩
  | .storage => ⟨.additive Variant.texture,10⟩

#guard Assignment.diagnoseLimits (fun _ _ => true) [variants] [] cap
  [.memory,.storage,.voices,.delay] matches .conflict [.memory,.voices,.delay]
#guard Assignment.diagnoseLimits (fun _ _ => true) [variants] [] cap
  [.memory,.voices] matches .assigned _
#guard Assignment.diagnoseLimits (fun _ _ => true) [variants] [] cap
  [.memory] (fun xs => xs.isEmpty) matches .impossible

def unitPrice : Budget → Nat
  | .memory => 1
  | .delay => 3
  | _ => 0

#guard Assignment.repairLimits (fun _ _ => true) [variants] [] cap unitPrice
  [.voices,.storage] [.memory,.delay] matches some ([⟨8,1,0⟩],[(.memory,2)],2)
#guard Assignment.repairLimits (fun _ _ => true) [variants] [] cap unitPrice
  [.memory,.voices,.storage] [.delay] matches some ([⟨4,1,3⟩],[(.delay,1)],3)
#guard (Assignment.repairLimits (fun _ _ => true) [variants] [] cap unitPrice
  [.memory,.voices,.delay] []).isNone

def charge : Budget → Charge
  | .memory => (Charge.fixed 1).add (.blocks 4 5)
  | .delay => .tiered [(1,3)] 8
  | _ => .linear 0

#guard Assignment.repairLimitsWith (fun _ _ => true) [variants] [] cap charge
  [.voices,.storage] [.memory,.delay] matches some ([⟨4,1,3⟩],[(.delay,1)],3)
#guard (charge .memory).cost 2 == 6
#guard (charge .memory).cost 5 == 11
#guard (charge .delay).cost 2 == 11
```

Each `Assignment.Limit` pairs a measure with an inclusive maximum. Only the final objective determines which feasible assignment wins. Each variant here uses its own texture. For several slots, give different textures distinct keys even when they have the same size.

The solver checks each limit's lower bound before exploring a branch and its exact score at the end. It keeps the best feasible selection and its cost together. When that cost reaches the lower bound for a partial selection, the solver skips all remaining alternatives for the next slot. The first minimum in candidate order wins ties.

`Assignment.minimizeWithin_spec` proves feasibility and minimum cost, or that no assignment fits. `AssetPlan.minimizeWithin` applies these checks to direct attachments. A duplicate catalog ID or slot also yields `none` there. Pass an empty list of limits to recover `minimizeWith`.

#### Compare the cost of slot alternatives

Two sleeves must use the same fabric. Each catalog entry gives a per-sleeve cost. The budget covers both sleeves.

```lean
import Gamelib.Presentation.Selection.Budgets
import Gamelib.Presentation.Selection.Preferences
open Gamelib

def coat : Asset String Nat := ⟨"coat","",0⟩
def sleeves : AssetPlan String String Nat where
  catalog := [⟨"linen","",2⟩,⟨"cotton","",2⟩,⟨"wool","",3⟩,⟨"silk","",5⟩]
  eligible _ _ := true
  relates _ _ a b := a.id == b.id

def cost : Assignment.Objective (String × Asset String Nat) :=
  .additive (fun b => b.2.content)

def options (budget : Nat) :=
  sleeves.minimumById coat ["left","right"] "left" [] [⟨cost,budget⟩] cost

#guard options 6 == some [("linen",4),("cotton",4),("wool",6)]
#guard (options 6).map Assignment.cheapestKeys == some ["linen","cotton"]
#guard options 3 == some []

def assemblies :=
  sleeves.assembliesById coat ["left","right"] "left" [] [⟨cost,6⟩] cost

#guard assemblies.any fun results =>
  (results.map fun (id,parts,total) =>
    (id,(parts.resolve coat.id ["right"]).map Asset.id,total)) ==
    [("linen",some "linen",4),("cotton",some "cotton",4),("wool",some "wool",6)]

#guard sleeves.optimalIds coat ["left","right"] [] [⟨cost,6⟩] cost ==
  some (4,[("left",["linen","cotton"]),("right",["linen","cotton"])])

#guard match sleeves.classifyMinimum coat ["left","right"] [] [⟨cost,6⟩] cost with
  | some (.multiple xs ys) =>
    xs.map (fun b => b.2.id) == ["linen","linen"] &&
    ys.map (fun b => b.2.id) == ["cotton","cotton"]
  | _ => false

def choose (r : String × String) : AssetPlan.Requirement String String Nat :=
  .atSlot r.1 (fun a => a.id == r.2)

def checkRequests := sleeves.requestCost choose coat ["left","right"] [] [⟨cost,6⟩] cost

#guard checkRequests [("left","cotton")] matches some (.priced 4 _ 4 [])
#guard checkRequests [("left","wool")] matches some (.priced 4 _ 6 [("left","wool")])
#guard checkRequests [("left","linen"),("right","cotton")] matches
  some (.conflict [("left","linen"),("right","cotton")])
```

Each number is the minimum cost of the whole assembly with that ID in the requested slot. Switching the left sleeve to wool forces the right sleeve to change too. Silk would cost ten and exceeds the budget. A missing slot, duplicate slot or duplicate catalog ID gives `none`. A valid request with no feasible assembly gives `some []`.

`Assignment.cheapestKeys` keeps all ties in list order. A single cheapest ID means every minimum-cost assembly uses that ID in this slot. Choices from separate slots may require different assemblies, so check compatibility before combining them.

Use `AssetPlan.optimalIds` to get the minimum cost and every slot's alternatives together. It returns slots in request order and IDs in catalog order. A slot with one ID is fixed across all minimum-cost assemblies. Both sleeves above allow linen and cotton, but a linen left sleeve still requires a linen right sleeve. Duplicate IDs, repeated slots and infeasible constraints all give `none`.

Use `AssetPlan.requestCost` to check several requests together. Cotton keeps the total at four. Wool raises it to six. The two different fabrics conflict because the sleeves must match. The same check accepts directed `Requirement.between` rules. Duplicate catalog IDs, repeated slots and invalid slot references give `none`. See [request costs](Modeling.md#explain-the-cost-of-combined-requests) for the meaning of each result.

Use `AssetPlan.classifyMinimum` to check whether the entire list of asset IDs is fixed at minimum cost. The example returns two lists of slot bindings, one for linen and one for cotton. Wool meets the budget but costs more. A unique minimum gives `some (.unique bindings)`. Infeasible constraints give `some .impossible`, while duplicate catalog IDs or repeated slots give `none`.

Use `AssetPlan.assembliesById` when you need the other slots too. Each entry holds the requested ID, one complete assembly and its cost. The search keeps the first minimum for each ID in candidate order. `assembliesById_sound` proves that the requested slot resolves to that ID and every other binding resolves to its selected asset. `assembliesById_costs` proves that dropping the assemblies gives exactly the list from `minimumById`.

For other assignments, `Assignment.minimumByKey` groups candidates at a zero-based row by a key you supply. It runs one constrained search per distinct key, keeping the original count rules, limits and final predicate. `mem_minimumByKey` and `AssetPlan.minimumById_spec` prove that each reported cost is attainable and minimal for its key. Use `Assignment.solutionsByKey` to keep the full selection for each key.

#### Isolate conflicting budgets

In the example, every pair of the memory, voice and delay limits admits a variant. All three together exclude every variant. The storage limit permits all four, so it drops out of the conflict.

Pass labels and a function from labels to limits to `Assignment.diagnoseLimits`. A successful result gives one feasible assignment. Use `minimizeWithin` to optimize it. The diagnostic keeps compatibility, required counts and the final predicate fixed throughout the search.

- `.impossible` means the fixed rules fail even with no limits.
- `.conflict core` gives a nonempty sublist of the labels that fails on its own. Every proper sublist of that core is feasible. Label order can change which conflict appears. Other limits outside the core may still conflict.

`AssetPlan.diagnoseLimits` checks duplicate catalog IDs and duplicate slots before searching. On success it returns an assembled asset. Both `diagnoseLimits_spec` theorems prove the conflict and feasibility guarantees. Isolating a conflict can require one additional search per label.

#### Price the smallest budget increases

Keep the voice and storage limits fixed. Raising the memory limit from six to eight costs two units. Allowing a third tick of delay costs three. The first call to `repairLimits` selects the faster variant and reports a memory increase of two. Fixing memory as well leaves only the delay increase.

Pass the fixed labels first, followed by the flexible labels. `Assignment.repairLimits` returns the selection, the positive increases in flexible label order and their total price. `AssetPlan.repairLimits` returns the assembled parts with the same report. An increase is the amount to add to a cap. A free increase still appears in the report. Repeated flexible labels incur repeated charges.

`Limit.excess_le_iff` proves that each increase is the smallest one that admits the selected combination. Both `repairLimits_spec` theorems prove that no other eligible selection and sufficient increases cost less. The result minimizes total price. Depending on the prices, several small increases can cost less than changing a single cap. For a combined objective, add `Objective.overages` to another cost with `Objective.add`.

#### Charge for blocks and tiers

The last example changes the optimal choice. Memory costs one setup unit plus five units for each started block of four. Increasing memory by two costs six. The first extra tick costs three, so the solver now chooses the delay increase.

Use `repairLimitsWith` on an assignment or asset plan to supply a `Charge` per label. The report still lists the minimum extra quantities needed. A block charge rounds the bill up without rounding the reported quantity.

- `Charge.fixed fee` charges once for a positive quantity.
- `Charge.linear price` multiplies the quantity by the unit price.
- `Charge.blocks width price` charges for each started block. The width must be positive.
- `Charge.tiered [(2,3),(4,1)] 5` charges three each for the first two units, one each for the next four and five each thereafter. Tier widths count units within that tier.
- `Charge.add` combines two charges on the same quantity.

Custom charges must prove zero cost at zero and a nondecreasing total cost. Unit prices can fall between tiers. A discount that lowers the total bill when quantity increases violates the assumption behind `repairLimitsWith_spec`.

### Identify conflicting asset rules

A costume has two ribbons. The left ribbon must be blue, the right ribbon must be red, and the two ribbons must match. Each pair of requirements works. All three together fail. A fourth request for silk has no bearing on the conflict.

```lean
import Gamelib.Presentation.Selection.Preferences
open Gamelib

inductive Request where
  | blueLeft | redRight | matchColors | silkLeft
  deriving DecidableEq

abbrev Ribbon := Visual Unit String RGB
def blue : RGB := ⟨24,60,150⟩
def red : RGB := ⟨190,30,20⟩
def ribbons : AssetPlan String String Ribbon where
  catalog := [⟨"sky","",⟨(),"silk",blue⟩⟩,⟨"rose","",⟨(),"silk",red⟩⟩]
  eligible := fun _ _ => true

def rule : Request → AssetPlan.Requirement String String Ribbon
  | .blueLeft => .atSlot "left" (VisualRule.accepts (.color blue))
  | .redRight => .atSlot "right" (VisualRule.accepts (.color red))
  | .matchColors => .between "right" "left" (VisualRelation.accepts (.same .color))
  | .silkLeft => .atSlot "left" (VisualRule.accepts (.material "silk"))

#guard match ribbons.diagnose rule ["left","right"]
    [.blueLeft,.silkLeft,.redRight,.matchColors] with
  | .conflict core => core == [.blueLeft,.redRight,.matchColors]
  | _ => false

#guard (ribbons.constrain rule [.redRight,.matchColors]).viableIds
  ["left","right"] "left" == some ["rose"]

def penalty : Request → Nat
  | .blueLeft => 2
  | .redRight => 7
  | _ => 1

#guard match ribbons.repair rule penalty ["left","right"]
    [.matchColors] [.blueLeft,.redRight,.silkLeft] with
  | some (bs,unmet,total) =>
    bs.map (fun b => b.2.id) == ["rose","rose"] &&
    unmet == [.blueLeft] && total == 2
  | none => false
```

Use `AssetPlan.diagnose` to keep every slot and base condition fixed. It checks duplicate catalog IDs, duplicate slots, then the first request with an unknown slot or a relation from a slot to itself. A valid request list yields a selection, an impossible base plan or a conflict among the requests.

`diagnose_sound` proves that every proper sublist of the reported conflict works. Other conflicts can remain in the full list. Request order can change which conflict appears. The search can try one additional selection per request.

Use `constrain` to pass a revised plan to selection or assembly. It assumes the same slot names you validated with `diagnose`. An absent slot never triggers its predicate.

Use `repair` when some requests can yield. The example requires matching colors. Giving up blue costs 2 and giving up red costs 7, so both slots get the red ribbon. `repair_spec` proves that the selection meets every hard requirement and minimizes the total penalty across all such selections.

The result lists unmet preferences in input order. Repeated preferences count separately, including entries with zero cost. Ties favor satisfying earlier preferences. Invalid slot references, duplicate identifiers or infeasible hard requirements yield `none`. Use `diagnose` to check the hard requirements and `Requirement.valid` to check each preference.

`Preference.minimize` also works with a custom solver. Each search step first tries all remaining preferences together. If that fails, the solver checks each preference against the current requirements. It adds the cost of every impossible preference once per occurrence and branches on the first remaining choice. It skips relaxing that choice when the penalty alone would meet or exceed the cost of keeping it. The worst case takes exponentially many solver calls. To use `minimize_spec`, prove `Preference.SolverSpec` for the supplied solver, base condition and request predicate.

## Nested assets and revisions

### Assemble nested assets

Two lamps use the same frame asset. The left lamp has a blue lens and the right one has an amber lens. Each instance has its own children because the mounting path identifies the instance.

```lean
import Gamelib.Presentation.Hierarchy.Optimization
import Gamelib.Verification.Assignment.Shared
open Gamelib

inductive Slot where
  | left | right | lens
  deriving DecidableEq
open Slot

abbrev Model := Visual String Unit RGB
abbrev Rule := VisualRule String String Unit RGB
def blue : RGB := ⟨0,90,255⟩
def amber : RGB := ⟨255,150,10⟩
def stock : List (Asset String Model) :=
  [⟨"stand","",⟨"base",(),amber⟩⟩,⟨"frame","",⟨"lamp",(),amber⟩⟩,
   ⟨"cool","",⟨"glass",(),blue⟩⟩,⟨"warm","",⟨"glass",(),amber⟩⟩]

def rules : List Slot → List Rule
  | [] => [.id "stand"]
  | [left,lens] => [.geometry "glass",.color blue]
  | [right,lens] => [.geometry "glass",.color amber]
  | _ => [.id "frame"]

def plan := AssetPlan.ofRules stock VisualRule.accepts VisualRelation.accepts rules
  (fun p q => if p == [left] && q == [right] then [.same .id] else [])

def paths := [[],[left],[right],[left,lens],[right,lens]]
#guard match plan.assembleTree paths with
  | .built parts =>
    (plan.auditTree paths parts.reverse).isEmpty &&
    (parts.source [left,lens]).map Asset.id == some "cool" &&
    (parts.source [right,lens]).map Asset.id == some "warm"
  | _ => false
#guard match plan.assembleTree [[],[left,lens]] with
  | .missingPath [left] => true
  | _ => false

abbrev Binding := List Slot × Asset String Model

def options := {plan with catalog := stock ++ [(⟨"compact","",⟨"glass",(),blue⟩⟩ : Asset String Model)]}
def memory : Assignment.Objective Binding :=
  .shared (fun b => [b.2.id]) (fun id => if id == "cool" then 4 else 1)
def qualityLoss : Assignment.Objective Binding :=
  .additive fun b => if b.2.id == "compact" then 1 else 0

def build (budget : Nat) := options.minimizeTree paths qualityLoss [] [⟨memory,budget⟩]

#guard (build 7).map Prod.snd == some 0
#guard (build 4).any fun (parts,loss) =>
  loss == 1 && (parts.source [left,lens]).map Asset.id == some "compact" &&
    (options.auditTree paths parts).isEmpty
#guard (build 3).isNone

def singleLamp := AssetPlan.completePaths [[left,lens]]
def layouts := AssetPlan.pathLayouts [[left,lens]] [[right,lens]]
#guard layouts == [[[],[left],[left,lens],[right],[right,lens]],singleLamp]
def chooseLayout (budget : Nat) :=
  options.minimizeTrees layouts qualityLoss [] [⟨memory,budget⟩]

#guard (chooseLayout 7).map Prod.fst == layouts.head?
#guard (chooseLayout 6).any fun (ps,parts,loss) =>
  ps == singleLamp && loss == 0 && (options.auditTree ps parts).isEmpty
#guard (chooseLayout 2).isNone

def noAmberLens := {options with catalog := options.catalog.filter (·.id != "warm")}
def inStock := noAmberLens.feasibleLayouts [[left,lens]] [[right,lens]]
#guard inStock == [singleLamp]
#guard (noAmberLens.minimizeTrees inStock qualityLoss).map Prod.fst == some singleLamp
```

Include the root `[]` and every intermediate path exactly once. Paths can appear in any order. The search checks for a missing root first, then missing parents in input order, duplicate catalog IDs and duplicate paths. A `.conflict` lists incompatible selection requirements. That sublist can omit parents because it describes a conflict among choices.

`assembleTree_iff` proves that a tree exists exactly when the paths are complete, both sets of identifiers are unique and the selection is feasible. `assembleTree_sound` proves structural validity, preservation of the path list and recovery of every chosen source asset. Use `parts.source path` to retrieve the original ID and payload. In the underlying assembly the instance ID is the full path and the content is the original asset. For example, `Assembly.resolve parts [] [left]` returns the left instance.

### Select catalog parts with relative mount rules

Both hands use the same lantern model. Each instance needs a blue pane. The catalog offers a cheaper amber pane, so cost alone would choose the wrong color.

```lean
import Gamelib.Presentation.Hierarchy
open Gamelib

abbrev Look := Visual String String RGB
abbrev RuleForPart := VisualRule String String String RGB
def blue : RGB := ⟨0,100,220⟩
def amber : RGB := ⟨230,160,50⟩

def plan : AssetPlan String (List String) Look where
  catalog := [
    ⟨"courier","",⟨"body","cloth",blue⟩⟩,
    ⟨"lamp","",⟨"lantern","brass",amber⟩⟩,
    ⟨"warm","",⟨"pane","glass",amber⟩⟩,
    ⟨"cool","",⟨"pane","glass",blue⟩⟩]
  eligible path a := a.content.geometry == match path.length with
    | 0 => "body"
    | 1 => "lantern"
    | _ => "pane"

def lamps : MountGroup (List String) String RuleForPart where
  quota := {
    paths := [⟨[],["left"]⟩,⟨[],["right"]⟩]
    rules := [.geometry "lantern"]
    count := ⟨1,1,by decide⟩
    unit := .asset }
  each := [⟨[],[.id "lamp",.material "brass"],none⟩,
           ⟨["window"],[.color blue],some []⟩]

def paths := [[],["left"],["right"],["left","window"],["right","window"]]
def price : Assignment.Objective (List String × Asset String Look) :=
  .additive fun b => if b.2.id == "cool" then 2 else 1

def missingPane := paths.erase ["right","window"]
#guard (plan.screenLayout VisualRule.accepts [lamps] missingPane).candidates ["right"] |>.isEmpty
#guard (plan.minimizeTree paths price).map Prod.snd == some 5
#guard (plan.minimizeGroupedTree VisualRule.accepts [lamps] paths price).any fun (parts,total) =>
  total == 7 && (parts.auditSourceGroups VisualRule.accepts [lamps]).isEmpty &&
    (parts.source ["left","window"]).map Asset.id == some "cool" &&
    (parts.source ["right","window"]).map Asset.id == some "cool"
```

Use `[]` for the root instance. In `Hierarchy.acceptsGroups`, rules inspect the source asset, so `.id "lamp"` refers to the catalog ID. The quota counts distinct source IDs with `.asset` and distinct matching paths with `.path`. A path is a pair of a root and a relative path. For example, `⟨[],["left","window"]⟩` and `⟨["left"],["window"]⟩` count as two paths and one asset when both resolve to the same pane. Repeating either pair adds nothing. Both choices check the details at every matched position. Here the layout and eligibility rules require both hands to carry lanterns. The quota alone would also allow a single lantern.

`minimizeGroupedTree` first checks the layout. A missing window or a child attached to a pane excludes the lantern at that position. Other assets can still fill the position if their own rules allow it. The solver checks brass when it considers a lantern and checks blue when it pairs the lantern with a pane. During search, `groupLimits` applies a distinct-key limit for each quota. The solver checks the full group again on the finished assembly. `minimizeGroupedTree_spec` proves minimum cost against the original plan with all group rules and any extra `accept` predicate.

For a fixed layout, use `plan.screenLayout VisualRule.accepts [lamps] paths` with `rebuildWithin`. For multiple layouts, use `plan.screenGroups VisualRule.accepts [lamps]` with `minimizeTrees` or `rebuildLayouts`. A missing path in one layout may exist in another. In both cases add `AssetPlan.groupLimits VisualRule.accepts [lamps]` to `limits` for early quota checks and pass `AssetPlan.Hierarchy.acceptsGroups VisualRule.accepts [lamps]` as `accept`. Screening alone skips the final group check.

To diagnose a supplied hierarchy, use `auditSourceGroups` for group failures and `auditTree` for catalog and layout consistency. Failure IDs in the group report are instance paths.

For other assembly types, `Assembly.auditGroupsBy` takes a key function on instance IDs. Only distinct-asset counts use that key. `auditGroupsBy_iff` characterizes a clean report and `auditGroupsBy_resolves` proves detail resolution for each match.

### Isolate conflicting assembly rules

Two lights share a memory budget. The left light must be blue, at least one must be amber, and the budget covers only one distinct color. Any two of these requirements can hold together.

```lean
import Gamelib.Presentation.Hierarchy.Repair
open Gamelib

inductive Request where
  | leftBlue | amber | memory | bothLights
  deriving DecidableEq
open Request

def plan : AssetPlan String (List Nat) Unit where
  catalog := [⟨"base","",()⟩,⟨"blue","",()⟩,⟨"amber","",()⟩]
  eligible p a := p.isEmpty == (a.id == "base")

def rules : Request → AssetPlan.TreeRules String Nat Unit String
  | leftBlue => { groups := [{
      quota := { paths := [⟨[],[0]⟩], rules := ["blue"], count := ⟨1,1,by decide⟩ }
      each := [] }] }
  | amber => { counts := [⟨fun b => b.2.id == "amber",⟨1,2,by decide⟩⟩] }
  | memory => { limits := [⟨.shared (fun b => [b.2.id]) (fun _ => 1),2⟩] }
  | bothLights => { counts := [⟨fun b => !b.1.isEmpty,⟨2,2,by decide⟩⟩] }

def check (color : String) (a : Asset String Unit) := a.id == color
def paths := [[],[0],[1]]
#guard match plan.diagnoseTree check paths rules [bothLights,leftBlue,amber,memory] with
  | .conflict labels => labels == [leftBlue,amber,memory]
  | _ => false
#guard match plan.diagnoseTree check paths rules [leftBlue,amber] with
  | .built parts => (parts.source [1]).map Asset.id == some "amber"
  | _ => false

def penalty : Request → Nat
  | leftBlue => 5
  | amber => 2
  | _ => 1

#guard (plan.repairTree check paths rules penalty [memory] [leftBlue,amber]).any
  fun (parts,missed,total) =>
    missed == [amber] && total == 2 &&
    (parts.source [0]).map Asset.id == some "blue" &&
    (parts.source [1]).map Asset.id == some "blue"

def old := (plan.repairTree check paths rules penalty [memory,amber] []).map Prod.fst
#guard old.any fun parts =>
  (plan.repairRebuild check [[[],[0]],paths] rules (fun _ => 1) [memory]
    [leftBlue,amber] parts (fun _ => 3) (fun _ => 1)).any fun (edit,missed,total) =>
      missed == [leftBlue] && total == 1 && edit.paths == paths &&
      edit.changed.isEmpty && edit.removed.isEmpty && edit.total == 0
```

The base consumes one of the two memory units. Sharing a color costs one more unit. The two different colors required together cost two more. The layout already requires both lights, so the solver drops `bothLights` from the conflict.

Each label can bundle several groups, counts and limits. `diagnoseTree` holds the catalog, layout, eligibility, relations and optional `accept` predicate fixed. It reports missing parents or a missing root before duplicate catalog IDs and duplicate paths. For valid inputs, `.built` gives a feasible assembly and `.impossible` means the fixed constraints fail even without labels.

`diagnoseTree_spec` proves that the reported conflict fails on its own and every proper sublist succeeds. Input order can change which conflict the solver reports. Other conflicts may contain fewer labels or persist after a label is removed from the full request.

### Minimize penalties for unmet assembly rules

In the [two-light example](#isolate-conflicting-assembly-rules), `repairTree` keeps the memory budget fixed. Two blue lights miss the amber preference at a cost of 2. Two amber lights miss the left blue preference at a cost of 5. The solver returns the two blue lights, the list `[amber]` and the penalty `2`.

Pass required labels first, then preferences. The optional `accept` predicate always applies. A preference incurs its cost once per occurrence if any rule in its bundle fails. The returned list preserves input order, duplicates and missed preferences with zero cost. To charge once for each label, supply unique preferences.

`repairTree_spec` proves that no feasible assembly has a lower penalty. A tie can yield multiple optimal assemblies. If the result is `none`, run `diagnoseTree` with the required labels and the same final predicate to check the layout, catalog and required rules.

`TreeRules.accepts` evaluates one bundle on an assembly. `Hierarchy.bindings` reads its path and source pairs in storage order. Generated assemblies follow the supplied path order. For imported assemblies, check that order before applying an order-sensitive limit.

### Break preference ties across layouts

The [two-light example](#isolate-conflicting-assembly-rules) starts the rebuild with two amber lights. Both color preferences now have weight 1. Keeping both lights, removing one or switching both to blue each misses one preference. Keeping both amber lights costs nothing to edit, so the solver keeps them.

Use `repairLayouts` with a secondary `Assignment.Objective` such as memory use. The solver finds the lowest penalty for each feasible layout. It revisits all layouts tied for the lowest penalty and considers every way to attain that penalty, including different sets of missed labels. Ties on both scores favor the first layout. `LayoutRepair.penalty` records the preference cost and `LayoutRepair.score` records the secondary cost.

Use `repairRebuild` to minimize edit cost after preference cost. Supply separate prices for changing or adding a path and for removing one. The result contains a `RebuildResult`, the missed labels and the preference penalty. `RebuildResult.total` covers edits alone. A cheaper edit cannot justify a higher preference penalty. Use a single layout in the list to keep the paths fixed.

`repairLayouts_spec` and `repairRebuild_spec` prove both minima. Both solvers skip invalid or infeasible target layouts and return `none` if none qualify. `repairRebuild` also returns `none` if the old assembly has structural errors. Inspect those with `Assembly.issues`.

### Optimize nested assets under a budget

The lamp example adds a compact blue lens. The stand, shared frame and amber lens each cost one memory unit. The original blue lens costs four more. A budget of seven preserves full quality. At four units the solver switches to the compact lens. The shared frame costs one unit even though the design mounts it twice.

`AssetPlan.minimizeTree` takes the paths and a cost objective. Optional arguments supply count rules, hard limits and a final check on the assembled hierarchy. The root participates in the selection. Count rules and additive costs apply per path, including repeated uses of an asset. Use `Objective.shared` to charge once per source ID. The returned number is the objective score, which measures quality loss in this example.

`minimizeTree_spec` proves that a solution meets the constraints and has minimum cost. With unique catalog IDs and complete, unique paths, `none` rules out every selection satisfying the checks. `minimizeTree_audit` proves that the result passes `auditTree`. `Hierarchy.ofBindings` builds instances from supplied bindings without validating them.

### Choose optional branches

Use `AssetPlan.missingPath?` to check a path list before choosing assets. It reports the root first if absent, then the first missing parent in child order. A result of `none` means the path list is closed. Check for duplicates separately.

Pass the required endpoints to `AssetPlan.completePaths` to add the root and all missing ancestors. With no endpoints you get just the root. Use `AssetPlan.pathLayouts required optional` to try subsets of optional endpoints. Here the left lens is required. Choosing the right lens adds its frame too. Include the frame in `required` if it must stay when the lens is absent.

The full layout visits required paths first, then optional paths, adding ancestors before children and keeping the first occurrence of each path. Every smaller layout preserves that order. The search tries inclusion before omission for each optional endpoint in input order. It removes duplicate layouts at each step. Independent branches can still produce exponentially many layouts.

`mem_pathLayouts` characterizes the results by the chosen subset. `pathLayouts_valid` proves that every layout includes all required paths and their ancestors, has no duplicate paths and stays within the full design. `pathLayouts_nodup` rules out repeated layouts.

Use `minimizeTrees` to compare the layouts. At seven units both layouts can use the blue lens at full quality. The first layout wins the tie. At six units only the single lamp can keep that lens. The search skips malformed and infeasible layouts. It runs `minimizeTree` once per supplied layout and returns the winning paths, instances and cost. `minimizeTrees_spec` proves optimality across all valid bindings for the supplied layouts. If none qualify, the result is `none`.

### Skip layouts the catalog cannot fill

Use `plan.feasibleLayouts required optional` when many combinations lack compatible assets. In the lamp example, removing the amber lens rules out every layout that includes the right lens. The generator also checks whether all slots can satisfy their relations together. For example, three lamps that require distinct lens colors cannot share a catalog of two colors, even though every pair can.

`mem_feasibleLayouts` proves that the result contains exactly the generated layouts that `assembleTree` can build. Duplicate catalog IDs rule out every layout. The check runs during generation, so it can save work when conflicts are common. If most layouts work, `pathLayouts` avoids a separate assignment search for each new candidate.

Pass the surviving layouts to `minimizeTrees` for quotas, resource limits and final checks. `minimizeTrees_feasibleLayouts` proves that the optimizer returns the same result as it would with every layout, including ties and failure.

### Limit paths during generation

Use `pathLayoutsWithin` when each mounted instance has a known cost before asset selection. The design supports up to two lamps. Each lamp needs a frame and a lens. The stand takes no space in this limit. With three slots, the optional right lamp cannot fit.

```lean
import Gamelib.Presentation.Hierarchy.Paths
open Gamelib.AssetPlan

#guard missingPath? [[],["left","lens"]] == some ["left"]
#guard missingPath? (completePaths [["left","lens"]]) == none

def slots (p : List String) := if p.isEmpty then 0 else 1
def lamps (limit : Nat) :=
  pathLayoutsWithin [["left","lens"]] [["right","lens"]] slots limit

#guard lamps 1 == []
#guard lamps 3 == [[[],["left"],["left","lens"]]]
#guard (lamps 4).length == 2
```

The generator charges each distinct path once, including the root and any parents it inserts. It stops expanding a layout when its cost exceeds the limit. `pathLayoutsWithin_eq` proves that this gives the same layouts in the same order as filtering the full list. Pass the result to `minimizeTrees` for limits that depend on the selected assets, such as memory shared across instances.

For other checks, `pathLayoutsWhere` requires a proof that every sublist of a passing layout also passes. An upper bound on the number of paths qualifies. A minimum count can fail on a partial layout and pass after another branch joins it. Apply minimum counts during asset selection. `pathLayoutsWhere_eq` proves the same filtering guarantee for custom checks.

### Check a supplied assembly against the plan

Use `auditTree` on a hierarchy supplied by another tool or assembled by hand. In this example the frame and the lens have the right IDs. Changing the recorded lens color without updating the catalog triggers a `.changed` issue.

```lean
import Gamelib.Presentation.Hierarchy.Basic
open Gamelib

def frame : Asset String RGB := ⟨"frame","",⟨40,40,40⟩⟩
def lens : Asset String RGB := ⟨"lens","",⟨0,90,255⟩⟩
def plan : AssetPlan String (List String) RGB where
  catalog := [frame,lens]
  eligible path a := a.id == (if path.isEmpty then "frame" else "lens")

def received (color : RGB) : AssetPlan.Hierarchy String String RGB :=
  [⟨⟨["glass"],"",{lens with content := color}⟩,[]⟩,
   ⟨⟨[],"",frame⟩,[⟨"glass",["glass"]⟩]⟩]

#guard plan.auditTree [[],["glass"]] (received lens.content) == []
#guard plan.auditTree [[],["glass"]] (received ⟨255,150,10⟩) ==
  [.changed ["glass"] "lens"]
```

The audit accepts any part order and any selection that satisfies the plan. Structural errors, duplicate identifiers and missing parent declarations take precedence. The remaining checks report extra or unresolved paths, links to the wrong instance, unknown or changed source assets, ineligible choices and incompatible pairs. Each directed relation can fail independently.

The audit requires decidable equality on the payload. It compares the source ID, intent string and payload with the catalog entry. The outer instance's intent string is independent. `auditTree_iff` characterizes an empty report. `assembleTree_audit` proves that every successful automatic assembly passes this audit.

### Rebuild a costume after a rule change

The two sleeve patches used to match. A new rule requires distinct colors. Replacing the left patch costs eight points and replacing the right one costs two. The new assembly keeps the left patch.

```lean
import Gamelib.Presentation.Hierarchy.Rebuild
open Gamelib

def coat : Asset String RGB := ⟨"coat","",⟨40,40,40⟩⟩
def blue : Asset String RGB := ⟨"blue","",⟨0,90,255⟩⟩
def gold : Asset String RGB := ⟨"gold","",⟨255,180,0⟩⟩
def original : AssetPlan String (List String) RGB where
  catalog := [coat,blue,gold]
  eligible path a := if path.isEmpty then a.id == "coat" else a.id != "coat"

def revised := { original with relates := fun p q a b =>
  p.isEmpty || q.isEmpty || a.content != b.content }
def price (p : List String) := if p == ["left"] then 8 else 2
def paths := [[],["left"],["right"]]

#guard match original.assembleTree paths with
  | .built old =>
    match revised.rebuild old price paths with
    | some (parts,changed,total) =>
      changed == [["right"]] && total == 2 &&
      parts.source ["left"] == some blue && parts.source ["right"] == some gold
    | none => false
  | _ => false

abbrev Binding := List String × Asset String RGB
def embroidery : Assignment.Objective Binding :=
  .additive fun b =>
    if b.2.id != "gold" then 0 else if b.1 == ["right"] then 4 else 2

def updateCoat (budget : Nat) :=
  match original.assembleTree paths with
  | .built old => revised.rebuildWithin old price paths [] [⟨embroidery,budget⟩]
  | _ => none

#guard (updateCoat 4).map Prod.snd == some ([["right"]],2)
#guard (updateCoat 2).map Prod.snd == some ([["left"]],8)
#guard (updateCoat 1).isNone

def compareCoats (removalFee : Nat) :=
  match original.assembleTree paths with
  | .built old =>
    revised.rebuildLayouts old price (fun _ => removalFee) [paths,[[],["left"]]]
  | _ => none

#guard (compareCoats 1).any fun r =>
  r.changed.isEmpty && r.removed == [["right"]] && r.total == 1
#guard (compareCoats 2).any fun r =>
  r.changed == [["right"]] && r.removed.isEmpty && r.total == 2
```

Pass the old hierarchy, a cost per path and the target path list. `rebuild` returns the new hierarchy, the changed paths in target order and their total cost. A change to a source ID, intent string or payload incurs the full cost of that path. New paths also count. Removed paths incur no cost. Two instances of one asset count separately. Equal costs can yield several optimal results.

`rebuild_valid` proves that the result passes `auditTree` and minimizes total cost across all hierarchies that pass it. By `rebuild_iff`, failure means the old assembly has structural issues or the new plan admits no hierarchy. Check `Assembly.issues old` and `revised.assembleTree paths` to diagnose failures. The old selection can violate the revised rules.

For a flat selection or a custom definition of change, use `plan.prefer keep cost slots`. The predicate `keep slot asset` identifies choices that incur no cost. The theorem `prefer_spec` covers the returned bindings, missed preferences and minimum cost. Both searches can take exponential time.

### Rebuild under a budget

In the coat example, gold embroidery uses four units of thread on the right sleeve and two on the left. With four units available, changing the right patch costs two points. With only two units of thread, the solver must change the left patch for eight points. One unit cannot cover either patch.

`rebuildWithin` takes the same inputs as `rebuild`, followed by optional count rules, hard limits and a final check. Counts and limits apply to the entire target assembly, including unchanged parts. The final check sees the new instances in target path order. `rebuildWithin_spec` proves that the returned assembly passes the audit and the supplied checks, the reported paths match the changes and the replacement cost is minimal. Failure means the old assembly has structural errors or no target assignment qualifies.

Use `old.changeCost price` as an objective or a hard limit in `minimizeTree` when you want to combine replacement costs with another measure. The objective alone does not validate the old assembly.

### Compare replacement and removal costs

Use `rebuildLayouts` to choose between keeping both patches and removing the right one. A removal fee of one point makes the single-patch coat cheaper. At two points the layouts tie, so the first layout wins and the right patch changes color.

The solver takes separate price functions for changes and removals, a list of target layouts and the same optional checks as `rebuildWithin`. Each new or replaced source costs one change fee. Each old path absent from the target costs one removal fee, including parents that disappear with a branch. Moving an instance to a new path incurs both fees.

The result includes the winning `paths`, assembled `parts` and combined `total`. The `changed` list follows target path order and the `removed` list follows old assembly order. Both include edits priced at zero. `rebuildLayouts_spec` proves that the total matches these lists and is minimal across all qualifying layouts and assignments. Use `old.editCost price remove` as a separate budget when optimizing another objective.
