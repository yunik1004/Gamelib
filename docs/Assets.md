# Character assets and assembly

[Module guide](Modules.md) · [Verification guide](Verification.md) · [Modeling guide](Modeling.md) · [Interacting systems](Systems.md)

Run each example in its own file with `lake env lean Check.lean`.

[Inventory rules and mounts](#inventory-rules-and-mounts) · [Animation layers](#layer-a-landing-over-a-walk-cycle) · [Catalog selection](#catalog-selection) · [Loading and scene transitions](Transitions.md) · [Nested assets and revisions](#nested-assets-and-revisions)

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

### Repair a payload shared by several paths

Two slots show the same light. The first permits blue or ice. The second permits green or ice. Trying blue at the first slot would leave the second one wrong. The only color that works for both is ice.

```lean
import Gamelib.Presentation.ContentRepair
import Gamelib.Presentation.Revision
open Gamelib

inductive Tint where
  | amber | blue | green | ice
  deriving DecidableEq

abbrev Look := Visual Unit Unit Tint
abbrev Requirement := VisualRule Nat Unit Unit Tint

def display (tint : Tint) : Assembly Nat Nat Look :=
  [⟨⟨0,"panel",⟨(),(),.amber⟩⟩,[⟨1,1⟩,⟨2,1⟩]⟩,
   ⟨⟨1,"light",⟨(),(),tint⟩⟩,[]⟩]

def limits : List (MountSpec Nat Nat Requirement) :=
  [⟨0,[1],[.palette [.blue,.ice]],none⟩,
   ⟨0,[2],[.palette [.green,.ice]],none⟩]

def recolor (_ : Nat) (old : Look) :=
  [Tint.blue,.green,.ice].map fun c => {old with color := c}

def before := display .amber
def repaired := before.repairContent VisualRule.accepts recolor limits

#guard repaired.toOption == some (display .ice)
#guard (repaired.toOption.map fun after => before.contentDiff after) ==
  some [⟨⟨1,[]⟩,⟨(),(),.ice⟩⟩]

def incompatible : List (MountSpec Nat Nat Requirement) :=
  [⟨0,[1],[.geometry (),.color .amber],none⟩,
   ⟨0,[2],[.color .green],none⟩]

#guard (before.contentConflicts VisualRule.accepts recolor limits).toOption == some []
#guard (before.contentConflicts VisualRule.accepts recolor incompatible).toOption ==
  some [⟨⟨1,"light",⟨(),(),.amber⟩⟩,
    [(⟨0,[1]⟩,.color .amber),(⟨0,[2]⟩,.color .green)]⟩]

#guard (before.contentAlternatives VisualRule.accepts recolor incompatible 1).toOption ==
  some [⟨⟨(),(),.amber⟩,[(⟨0,[2]⟩,.color .green)]⟩,
        ⟨⟨(),(),.green⟩,[(⟨0,[1]⟩,.color .amber)]⟩]

def exceptions : List (MountWaiver Nat Nat Requirement) :=
  [⟨1,⟨0,[1]⟩,.color .amber⟩]

#guard before.staleWaivers incompatible exceptions == []
#guard before.auditWithWaivers VisualRule.accepts incompatible exceptions ==
  [.atPath 0 [2] (.rejected 1 (.color .green))]
#guard (before.repairWithWaivers VisualRule.accepts recolor incompatible exceptions).toOption ==
  some (display .green)
#guard before.staleWaivers limits exceptions == exceptions

#guard (before.reviewWaivers VisualRule.accepts incompatible exceptions).toOption ==
  some ⟨[],exceptions,[]⟩
#guard ((display .green).reviewWaivers VisualRule.accepts incompatible
  (exceptions ++ exceptions)).toOption == some ⟨exceptions,[],[]⟩
#guard (before.reviewWaivers VisualRule.accepts limits exceptions).toOption ==
  some ⟨[],[],exceptions⟩
```

`repairContent` checks the current payload first. When it fails, the function tries the candidates for that ID in order. It selects the first one that passes every rule on every path to the ID. The panel stays amber, and `contentDiff` reports one edit for the shared light.

The function runs a final audit and returns either the complete assembly or a list of mount issues. If no candidate fits an ID, the audit reports failures against its original payload. A report can therefore omit rules that the original passes but a candidate would fail. Missing mounts and unexpected children require structural edits.

`repairContent_sound` proves the result passes the audit and uses only the original or listed payloads. `repairContent_complete` proves the search preserves any asset that another permitted repair could leave unchanged. By `repairContent_iff`, failure rules out every combination of the supplied choices. These guarantees cover independent payload rules in `MountSpec`. For constraints between different assets, use [catalog selection](#select-compatible-assets-from-a-catalog).

### Explain conflicting rules on a shared asset

In the previous example, the amber light passes the first slot’s color rule. The ordinary audit flags only the second slot. Changing the light to green would break the first rule. `contentConflicts` identifies both paths and drops the unrelated geometry check.

The result is an `Except`. Structural errors, unresolved paths and unexpected children produce `.error` with the corresponding audit issues. Otherwise `.ok` lists one conflict per unrepairable asset in first reference order. Each entry includes the original asset and a list of path and rule pairs. Use `contentRules` to see the full set for an ID.

`contentConflicts_minimal` proves that none of the original or listed payloads can satisfy the reported rules together. Removing any one rule from that group makes the rest of the group satisfiable. Other conflicts can remain in the full specification, and a smaller conflicting group may exist. `contentConflicts_iff` proves that `.ok []` means exactly that `repairContent` succeeds.

### Compare exceptions for one asset

Use `contentAlternatives test options specs id` to compare the original payload and its replacements against every rule for that ID. In the light example, keeping amber requires an exception at slot 2. Switching to green requires one at slot 1. Blue and ice would violate both rules, so neither appears.

Each row contains a proposed `value` and its `rejected` path and rule pairs. The list keeps a candidate when no other choice violates a strict subset of those pairs. Two choices can both matter even when one violates more rules. Equal sets keep the original first, then the earliest replacement. Repeated rules remain visible in the report and count as a single exception at the same path. Rules must support `DecidableEq`.

`contentAlternatives_spec` proves that each row reports its exact failures and every omitted choice has a representative with the same or fewer failures by inclusion. By `contentAlternatives_waive`, a proposed set of exceptions suffices for this ID exactly when it covers every rejection in at least one row. These reports leave the assembly and the requirements unchanged. Invalid structure, unresolved paths, unexpected children and unknown IDs produce errors.

### Apply an exception at one path

In the example above, `exceptions` permits asset 1 at slot 1 of root 0 to skip the amber requirement. Slot 2 still requires green. `auditWithWaivers` reports that violation, and `repairWithWaivers` finds a green replacement. Passing the original specifications to `audit` still checks both colors.

Use `row.proposedWaivers id` with the ID passed to `contentAlternatives` to turn a row’s rejections into proposed exceptions. Each `MountWaiver` matches an asset ID, a root and slot path, and a rule. It covers repeated occurrences of that rule at that path. Changing the payload alone keeps the exception active. Replacing the mounted ID or removing the rule makes it stale. Restoring the original ID and rule reactivates it.

`staleWaivers` lists exceptions whose target or rule no longer matches. It does not check the assembly structure. `mem_auditWithWaivers` proves that only matching rule rejections disappear. Structural issues, missing paths and unexpected children remain visible. `repairWithWaivers_iff` proves the search succeeds exactly when some permitted combination passes that audit.

For a custom selection policy, `filterRules` retains rules by root, path, resolved ID and rule. Recompute its output whenever links change. `filterRules_mapContent` proves that edits limited to payloads preserve the selection.

### Review exceptions after an edit

Run `reviewWaivers` on the assembly you intend to ship. It returns three lists in first occurrence order, with duplicate exceptions removed.

| Field | Meaning |
|---|---|
| `active` | The rule fails at the specified path and ID. The exception suppresses a rejection. |
| `satisfied` | The rule still applies and the asset passes it without the exception. |
| `stale` | The path, ID or rule no longer matches the declaration. |

The amber exception in the example starts in `satisfied`. Recoloring the light green moves it to `active`. Replacing the exact color rule with a palette moves it to `stale`. If the assembly has structural errors, missing paths or unexpected children, the review returns those issues instead of classifying exceptions.

`reviewWaivers_minimum` proves that keeping only `active` preserves the full ordered audit report. Every list producing the same report must include those exceptions. This applies to the current assembly and specifications. Removing a satisfied exception before a repair can change which replacement the search selects. The review itself makes no edits.

### Review exceptions across game states

A signal starts at level zero. One input raises it to level one. The opening rule requires zero in both states. An exception looks unnecessary at the opening but suppresses a rejection after the input.

```lean
import Gamelib.Verification.MountWaivers
open Gamelib

abbrev ExceptionList := List (MountWaiver Nat Nat Nat)

def plan : MountPlan Nat Unit Unit Nat Nat Nat Nat Unit where
  parts s := [⟨⟨0,"signal",s⟩,[]⟩]
  accept level a := a.content == level
  rules _ := [⟨0,[],[0],none⟩]
  compare _ a b := a.content == b.content
  changes _ _ _ := [⟨⟨0,[]⟩,⟨0,[]⟩,[()]⟩]

def game : Gamelib.System Nat Unit Unit := ⟨0,fun _ _ => some ⟨1,[]⟩⟩
def exceptions : ExceptionList := [⟨0,⟨0,[]⟩,0⟩]

#guard plan.reviewWaivers exceptions [0,1] ==
  .reviewed [(0,⟨[],exceptions,[]⟩),(1,⟨exceptions,[],[]⟩)] exceptions
#guard plan.activeWaivers exceptions [0,1] == .active exceptions
#guard plan.activeReachable exceptions game [()] 1 == .exact (.active exceptions)
#guard plan.reviewReachable exceptions game [()] 0 ==
  .throughLimit (.reviewed [(0,⟨[],exceptions,[]⟩)] [])
#guard (plan.withWaivers exceptions).audit 1 == []
#guard (plan.withWaivers exceptions).findIssue game [()] 1 == .found [()]
#guard plan.findWaiverUse game ⟨0,⟨0,[]⟩,0⟩ [()] 1 == .found [()]
#guard plan.findWaiverChange exceptions game [] [()] 0 == .cutoff
#guard plan.findWaiverChange exceptions game [] [()] 1 == .found [()]
#guard plan.waiverChanges exceptions [] 1 == exceptions
```

`MountPlan.reviewWaivers` takes an explicit state list. A successful `.reviewed rows active` contains a review for each state in input order. The shared list keeps each exception needed anywhere in those states once, in exception declaration order. A structural or path error returns `.blocked state issues` at the first affected state. `reviewWaivers_order` proves this ordering, including repeated states.

The survey removes duplicate exceptions once before checking the states. It keeps a review for every listed state, so memory still grows with the number of rows. For a custom traversal, `Assembly.reviewDistinctWaivers` accepts a precomputed list and a proof that it has no duplicates.

Use `activeWaivers` or `activeReachable` when you only need the shared list. Both discard each state’s audit after checking it. They keep checking for structural errors even after every exception has matched. `activeWaivers_eq` and `activeReachable_eq` prove that the exception order and first failure agree with the full survey. Reachability still stores the checked states.

`reviewReachable` uses `System.checkedStates`. An `.exact` result covers every state reachable with the listed actions. A `.throughLimit` result covers only paths up to the given input count. The order of those states is unspecified. An `.invalidCertificate` result gives no recommendation. In the example, the empty list at depth zero misses the exception needed at depth one.

`withWaivers` applies exceptions to each state's own rules. The transition still fails because the comparison requires the signal level to stay constant. `reviewReachable_spec` proves the shared list is the least set preserving all state audits in scope. `SurveySpec.auditStep_eq` extends that guarantee to the full transition report when both endpoints are in scope.

### Replay the first use of an exception

In the signal example, `findWaiverUse` returns the shortest input sequence ending in a state where the original audit rejects the specified rule at that path and asset ID. The query works before the exception has been granted. It searches for an actual rejection. If a structural issue prevents the rule check, use `reviewReachable` to investigate the blocked review.

Use `findWaiverChange old game new actions limit` to compare two exception lists. It detects differences anywhere in the state report, even if both versions fail on the same first rule. Replay a returned path and pass its final state to `waiverChanges old new state` to list the exceptions responsible. Reordering or repeating entries alone cannot change the report.

A result of `.found []` points to the opening state. A `.cutoff` rules out differences through the inclusive limit. An `.unreachable` result rules them out at every depth for the listed actions. With coverage of every enabled action, `findWaiverChange_unreachable` extends this guarantee to all reachable state and transition reports. An `.invalidCertificate` result gives no guarantee.

### Keep mounted assets in one theme

A courier has two outfits. The river outfit pairs a blue scarf with a silver clasp. The autumn outfit pairs an amber scarf with a brass clasp. Checking each part against its own list of allowed values would also admit a blue scarf with a brass clasp.

```lean
import Gamelib.Presentation.Assembly
open Gamelib

inductive Theme where
  | river | autumn
  deriving DecidableEq

abbrev Look := Visual String String RGB
abbrev Rule := VisualRule String String String RGB
def blue : RGB := ⟨0,100,220⟩
def amber : RGB := ⟨230,160,50⟩

def outfit (color : RGB) (metal : String) : Assembly String String Look :=
  [⟨⟨"body","",⟨"coat","cloth",blue⟩⟩,[⟨"neck","scarf"⟩]⟩,
   ⟨⟨"scarf","",⟨"scarf","silk",color⟩⟩,[⟨"pin","clasp"⟩]⟩,
   ⟨⟨"clasp","",⟨"clasp",metal,amber⟩⟩,[]⟩]

inductive Detail where
  | coat | scarf | clasp
  deriving DecidableEq

def spec (theme : Theme) : Detail → MountSpec String String Rule
  | .coat => ⟨"body",[],[.geometry "coat"],none⟩
  | .scarf => ⟨"body",["neck"],[.color (if theme == .river then blue else amber)],none⟩
  | .clasp => ⟨"body",["neck","pin"],
      [.material (if theme == .river then "silver" else "brass")],some []⟩

def checkOutfit (color : RGB) (metal : String) :=
  (outfit color metal).matchVariants VisualRule.accepts [.river,.autumn] spec
    [.coat,.scarf,.clasp]

#guard checkOutfit blue "silver" == .matches [.river]
#guard checkOutfit amber "brass" == .matches [.autumn]
#guard checkOutfit blue "brass" == .conflict [.scarf,.clasp]

def price (_ : Theme) : Detail → Nat
  | .coat => 0
  | .scarf => 5
  | .clasp => 2

def rankOutfits := (outfit blue "brass").preferVariants VisualRule.accepts
  [.river,.autumn] spec

#guard rankOutfits [.coat] [.scarf,.clasp] price ==
  .matches [⟨.river,[(.clasp,[.atPath "body" ["neck","pin"]
    (.rejected "clasp" (.material "silver"))])],2⟩]
#guard rankOutfits [.coat,.clasp] [.scarf] price ==
  .matches [⟨.autumn,[(.scarf,[.atPath "body" ["neck"]
    (.rejected "scarf" (.color amber))])],5⟩]
```

`Assembly.matchVariants` checks the assembly structure first. An invalid assembly returns `.invalid` even when the variant list is empty. With a valid assembly, an empty list of variants returns `.noVariants`. An empty list of requirements admits every supplied variant. Matches retain input order and duplicates.

`matchVariants_spec` proves that every returned variant satisfies all requirements and every qualifying variant appears. When no variant works, the conflict contains only requirements that are necessary for that particular conflict. Every proper sublist admits a variant. Another conflict may involve fewer requirements. In the example the coat drops out because both themes accept it.

Use `preferVariants` to separate required details from preferences. With only the coat required, the river outfit wins because replacing the clasp costs two points and recoloring the scarf costs five. Requiring the existing brass clasp leaves only autumn. The report names the missing amber color and the path to the scarf. It scores the existing assembly and leaves all assets unchanged.

`preferVariants_spec` proves that the result includes every eligible variant tied for the lowest cost, in input order. If required details conflict, the report isolates those details before scoring preferences. A zero price permits a mismatch and keeps it in the report. Put a detail in the required list to forbid a mismatch.

Each preference entry incurs its price once if any of its checks fail. Repeating the entry repeats the charge. `variantReport_cost` proves this accounting rule and `variantReport_issues` shows that the reported failures agree with a full audit of the preferred details.

### Revise a shared asset and check every required path

Both sleeves use the same cuff asset. Recoloring the left cuff also changes the right cuff. The first edit fails because the right sleeve still requires blue. The second succeeds because both sleeves allow amber.

```lean
import Gamelib.Presentation.Revision
open Gamelib

abbrev Look := Visual String String RGB
abbrev Detail := VisualRule String String String RGB
def blue : RGB := ⟨0,100,220⟩
def amber : RGB := ⟨230,160,50⟩

def jacket : Assembly String String Look :=
  [⟨⟨"coat","",⟨"jacket","cloth",blue⟩⟩,[⟨"left","cuff"⟩,⟨"right","cuff"⟩]⟩,
   ⟨⟨"cuff","trim",⟨"band","silk",blue⟩⟩,[]⟩]

def recolor (right : RGB) :=
  jacket.reviseAt VisualRule.accepts "coat" ["left"] (fun look => {look with color := amber})
    ([⟨"coat",["left"],[.color amber],none⟩,
      ⟨"coat",["right"],[.color right],none⟩] : List (MountSpec String String Detail))

#guard match recolor blue with
  | .error errors => errors == [.atPath "coat" ["right"] (.rejected "cuff" (.color blue))]
  | _ => false
#guard match recolor amber with
  | .ok updated =>
    updated.resolve "coat" ["right"] == some ⟨"cuff","trim",⟨"band","silk",amber⟩⟩
  | _ => false
#guard jacket.needs "coat" ["left"] (fun look => look.color == blue)

def edits (right : RGB) : List (ContentEdit String String Look) :=
  [⟨⟨"coat",[]⟩,⟨"jacket","linen",blue⟩⟩,
   ⟨⟨"coat",["left"]⟩,⟨"band","silk",amber⟩⟩,
   ⟨⟨"coat",["right"]⟩,⟨"band","silk",right⟩⟩]

def required : List (MountSpec String String Detail) :=
  [⟨"coat",[],[.material "linen"],none⟩,⟨"coat",["right"],[.color amber],none⟩]

#guard match jacket.reviseMany VisualRule.accepts (edits blue) required with
  | .error e => e == .conflict "cuff" ⟨"coat",["left"]⟩ ⟨"coat",["right"]⟩
  | _ => false
#guard match jacket.reviseMany VisualRule.accepts (edits amber) required with
  | .ok updated => updated.needs "coat" [] (fun look => look.material == "linen") &&
      updated.needs "coat" ["left"] (fun look => look.color == amber)
  | _ => false

def original : List (MountSpec String String Detail) :=
  [⟨"coat",[],[.material "cloth"],none⟩,⟨"coat",["right"],[.color blue],none⟩]

#guard match jacket.reviseMany VisualRule.accepts (edits amber) required with
  | .ok updated =>
    let undo := updated.contentDiff jacket
    undo == [⟨⟨"coat",[]⟩,⟨"jacket","cloth",blue⟩⟩,⟨⟨"cuff",[]⟩,⟨"band","silk",blue⟩⟩] &&
      (updated.reviseMany VisualRule.accepts undo original).toOption.any
        (fun restored => (restored.contentDiff jacket).isEmpty)
  | _ => false
```

`reviseAt` returns a new Lean assembly. It leaves the original assembly and external files unchanged. Pass every mount requirement that must hold after the edit. A missing target fails even with an empty requirement list. Structural errors take precedence over missing paths and rule failures. `reviseAt_iff` states the exact conditions for success.

For coordinated changes, `reviseMany` resolves all targets on the original assembly and checks the final combination. Each `ContentEdit` supplies a complete replacement payload. Both sleeve paths must specify the same value for the shared cuff. The example changes the jacket material and cuff color together.

An invalid structure takes priority. Next, the first unresolved path or conflicting replacement in input order stops the batch. A conflict identifies the asset ID, the first path and the path that disagrees. If the final audit fails, `.rejected` carries the mount errors. No error returns a partial assembly. `reviseMany_sound` proves all requested replacements and supplied requirements hold on success. `reviseMany_shared` covers other paths to the same ID.

`reviseMany_iff` characterizes success. The original assembly must be valid, each target must resolve, all edits to the same ID must agree and the final assembly must satisfy the supplied requirements. `Assembly.Applies` specifies the replacement for each ID and keeps untouched content unchanged.

`reviseMany_congr` proves that reordering or repeating edits and requirements preserves the successful result. On failure, the first diagnostic can change with the order. `reviseMany_idempotent` proves that applying the same successful batch to its output returns that output again. This holds for complete replacements. A function passed to `reviseAt` can change the result each time it runs.

Use `before.contentDiff after` to replay the changes and `after.contentDiff before` to undo them. The two sleeve edits share one cuff ID, so restoring the jacket takes only two replacements. Each replacement uses the asset ID as the root and an empty path. Check the restored version against its original requirements.

For a successful `reviseMany` batch, `reviseMany_replay` proves that replay produces the exact edited assembly. `reviseMany_undo` proves that undo restores the original assembly when it passes the supplied restoration checks. Between arbitrary assemblies, `contentDiff` compares only payloads for shared IDs. It ignores added or removed parts, intent, links and ordering. An empty difference alone cannot establish assembly equality.

Use `editContent` when you already know the ID, or `mapContent` to change several assets by ID in one pass. These operations skip validation. An unknown ID has no effect. `resolve_editContent` proves that all paths to the edited ID see the new content and other paths keep their previous results. `issues_mapContent` proves that content changes preserve structural diagnostics.

### Replace parts and rewire mounts

The courier keeps the same coat and badge, replaces a pouch with a lamp and moves the badge to a new slot. The new assembly lists the badge first.

```lean
import Gamelib.Presentation.Revision
open Gamelib

def gear (id : String) (children : List (Mount String String)) : Part String String Unit :=
  ⟨⟨id,"",()⟩,children⟩
def before : Assembly String String Unit :=
  [gear "coat" [⟨"belt","pouch"⟩,⟨"chest","badge"⟩],gear "pouch" [],gear "badge" []]
def mounts : List (Mount String String) := [⟨"belt","lamp"⟩,⟨"collar","badge"⟩]
def after : Assembly String String Unit :=
  [gear "badge" [],gear "coat" mounts,gear "lamp" []]
def hasId (id : String) (asset : Asset String Unit) := asset.id == id
def checks : List (MountSpec String String String) :=
  [⟨"coat",["belt"],["lamp"],none⟩,⟨"coat",["collar"],["badge"],none⟩]

def patch := before.partDiff after
#guard patch == [.keep "badge",.relink "coat" mounts,.put (gear "lamp" [])]
#guard Assembly.payloadCount patch == 1
#guard (before.applyPatch hasId patch checks).toOption == some after
#guard (after.applyPatch hasId (after.partDiff before) []).toOption == some before

def changedBadge : Assembly String String Unit :=
  [gear "coat" [],⟨⟨"badge","updated",()⟩,[]⟩]
#guard changedBadge.patchConflicts before patch == [.keep "badge"]
#guard match changedBadge.applyPatchFrom hasId before patch checks with
  | .error (.stale [.keep "badge"]) => true
  | _ => false

def detached : Assembly String String Unit := [gear "badge" [],gear "coat" []]
#guard (detached.applyPatchFrom hasId before patch checks).toOption == some after
```

Each entry produces one part in output order. `.keep` copies the source part by ID. `.relink` retains its asset and replaces the entire list of child links. `.put` supplies a complete part for a new ID or a changed asset, including a change of intent. Omitting the pouch removes it. An empty patch requests an empty assembly.

Use `applyPatch` on the original assembly. If the assembly has changed, pass the original as the base to `applyPatchFrom`. It reports all stale entries in patch order before running the usual checks. The changed badge conflicts because `.keep` reads the whole part. Detaching the badge succeeds because `.relink` replaces the coat’s links. The patch discards omitted parts, including any new parts added since the base.

If the patch succeeded on the base, `applyPatchFrom_exact` proves that every successful replay produces exactly the same assembly. Replay wraps ordinary patch errors in `.failed`, including an invalid current assembly or a missing reference. The final audit checks duplicate IDs, occupied slots, missing children, cycles and every supplied mount requirement. Pass the original requirements when applying the reverse patch if restoration must meet them.

`applyPatch_partDiff` proves exact reconstruction when the source is valid and the target passes its audit. `partDiff_minimal` proves that no successful patch producing that target uses fewer `.put` entries. This counts complete parts, regardless of their byte sizes.

### Merge independent assembly changes

Two designers start with the same courier. One dyes the coat blue and adds a belt pouch. The other attaches a badge at the collar. Pass the shared starting point first so the merge can tell an unchanged value from a replacement.

```lean
import Gamelib.Presentation.Merge
open Gamelib

abbrev Outfit := Assembly String String String
def coat (color : String) (links : List (Mount String String)) : Part String String String :=
  ⟨⟨"coat","outerwear",color⟩,links⟩
def pouch : Part String String String := ⟨⟨"pouch","storage","tan"⟩,[]⟩
def badge : Part String String String := ⟨⟨"badge","rank","gold"⟩,[]⟩
def base : Outfit := [coat "gray" []]
def left : Outfit := [coat "blue" [⟨"belt","pouch"⟩],pouch]
def right : Outfit := [coat "gray" [⟨"collar","badge"⟩],badge]
def colorIs (c : String) (a : Asset String String) := a.content == c
def checks : List (MountSpec String String String) :=
  [⟨"coat",[],["blue"],none⟩,⟨"coat",["collar"],["gold"],none⟩]

#guard (base.mergeChanges left right colorIs checks).toOption ==
  some [coat "blue" [⟨"belt","pouch"⟩,⟨"collar","badge"⟩],pouch,badge]
#guard match base.mergeChanges left [coat "red" []] colorIs checks with
  | .error (.conflicts [.content "coat"]) => true
  | _ => false
```

Use `mergeChanges` to preserve edits from both sides. Use [patch replay](#replace-parts-and-rewire-mounts) to reproduce a specific target.

The merge checks the base, left and right assemblies for structural errors in that order. It compares intent, content and each slot independently on existing parts. Content counts as one value even when it contains several fields. Equal edits agree. Different edits to the same value conflict. Deleting an edited part or adding different parts under the same ID produces a `.part` conflict. The result lists all conflicts together.

For both part IDs and slots, the merge follows the right order if the left key list is unchanged. Otherwise it keeps the left order and appends right-only keys in right order. Deleted keys disappear. If one entire assembly is unchanged or both edits agree, `mergeChanges_agree` proves exact list equality for a valid base and an edited assembly that passes the audit.

Even independent edits can form a cycle or leave a link to a deleted part. The final audit returns `.rejected` for these errors or failed mount requirements. `mergeChanges_sound` proves that every successful result has valid links and meets all supplied requirements.

### Merge fields inside an asset

One artist changes the coat material while another changes its color. Pass `Visual.mergeFields?` to `mergeChangesWith` to keep both changes. The mount requirements check the combined appearance.

```lean
import Gamelib.Presentation.Merge
open Gamelib

abbrev Look := Visual String String String
def outfit (fabric tint : String) : Assembly String String Look :=
  [⟨⟨"coat","outerwear",⟨"long",fabric,tint⟩⟩,[]⟩]
def base := outfit "wool" "gray"
def left := outfit "linen" "gray"
def right := outfit "wool" "blue"
def result := base.mergeChangesWith left right (fun _ => Visual.mergeFields?)
  VisualRule.accepts [⟨"coat",[],[.material "linen",.color "blue"],none⟩]
#guard result.toOption == some (outfit "linen" "blue")
#guard match base.mergeChangesWith right (outfit "wool" "red")
    (fun _ => Visual.mergeFields?) VisualRule.accepts [] with
  | .error (.conflicts [.content "coat"]) => true
  | _ => false
```

The resolver receives the part ID followed by the base, left and right content. It runs only when both sides changed the content of an existing part differently. Return `some value` to use that value or `none` to report a content conflict. A resolver cannot override a slot conflict or skip the final audit. Choose requirements that capture any restrictions on the combined fields.

For a project record, use `Assembly.mergeField` once per independent value. Group fields that must change together. Here the atlas and frame index form one value because indices depend on the atlas.

```lean
import Gamelib.Presentation.Merge
open Gamelib

structure Sprite where
  frame : String × Nat
  opacity : Nat
  deriving DecidableEq

def mergeSprite (b l r : Sprite) : Option Sprite := do
  return ⟨← Assembly.mergeField b.frame l.frame r.frame,
    ← Assembly.mergeField b.opacity l.opacity r.opacity⟩

def base : Sprite := ⟨("idle",0),100⟩
#guard mergeSprite base ⟨("walk",0),100⟩ ⟨("idle",0),80⟩ == some ⟨("walk",0),80⟩
#guard mergeSprite base ⟨("walk",0),100⟩ ⟨("idle",1),100⟩ == none
```

`Visual.mergeFields?` compares geometry, material and color. [Audio.mergeFields?](Audio.md#merge-clip-and-mix-edits) compares clip, bus and gain. Each type’s `mergeFields_iff` theorem characterizes success by the three field results.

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

## Layer a landing over a walk cycle

Keep the walk cycle running while a landing lowers the hips. A jump at tick 3 cancels the landing. The arm continues to follow the walk throughout.

```lean
import Gamelib.Presentation.Animation
open Gamelib Gamelib.Animation

inductive Channel where
  | hips | arm
  deriving DecidableEq

def pose (height angle : Rat) : Channel → Rat
  | .hips => height
  | .arm => angle

def walk : Animation Nat (Channel → Rat) :=
  ⟨[⟨0,pose 10 0⟩,⟨2,pose 12 20⟩,⟨3,pose 11 10⟩]⟩
def landing : Animation Nat (Channel → Rat) :=
  ⟨[⟨0,pose 0 0⟩,⟨1,pose (-3) 5⟩,⟨3,pose 0 0⟩]⟩

def trace : Option (List (Rat × Rat)) := do
  let cycle ← walk.prepare 4
  let impact ← landing.prepare 4
  let base : Layer Channel :=
    {clip := cycle, slot := ⟨0,12,by decide⟩, looping := true, mode := .override}
  let lower : Layer Channel :=
    {clip := impact, slot := ⟨1,5,by decide⟩, mode := .additive,
     mask := (· == .hips), cut := some 3}
  let playback := prepareLayers [base,lower]
  return (List.range 5).map fun t =>
    let p := playback.poseAt (pose 0 0) t
    (p .hips,p .arm)

#guard trace == some [(10,0),(11,10),(9,20),(11,10),(10,0)]
```

At tick 2 the walk sets the hips to 12 and the arm to 20. The landing adds −3 to the hips. The mask excludes its arm offset of 5. At tick 3 the cut removes the landing immediately. The walk reaches its last key and wraps at tick 4.

`Animation.prepare` accepts exactly the clips that pass `Animation.fits` for their actual frame count. Use strictly increasing local key times starting at zero and ending before the duration. Preparation returns `none` for malformed clips. `Clip.sample` accepts a local tick within the clip. It preserves every key and holds the final pose until the end. Choose `.linear` for scalar interpolation or `.hold` for stepped changes. A loop jumps back to the first key without interpolating across the seam.

`poseAt` applies layers in list order. An override moves the current value toward the key value. An additive layer adds an offset. Both scale the change by the layer weight times its scheduled fade gain. Each mask selects channels independently. Choose a consistent unit per channel.

For repeated playback, call `prepareLayers` once and reuse `playback.poseAt` with the current base pose and global tick. Each layer stores an array of keys. Binary search locates its active segment even when ticks arrive out of order. The playback evaluates the segment and fade once per active layer for each pose. Bind the returned `Pose` before reading several channels. Call it as a function or pass `p.read` where a channel function is required. `prepareLayers_poseAt` proves equality with `poseAt` for every channel. Rebuild the playback when the layer list or its settings change.

The slot and optional cut use global ticks with exclusive ends. A one-shot also ends when the clip runs out. A loop repeats inside its slot. The fade spans the scheduled slot and keeps its timing when a cut interrupts playback. `Layer.before_cut` proves that setting a future cut preserves earlier poses. `poseAt_masked` proves that a stack leaves any channel excluded by every mask unchanged.

### Emit footsteps across playback updates

Use local markers for sounds or effects tied to a clip. The walk below repeats every four ticks starting at global tick 10. An update from tick 11 to tick 17 crosses a loop boundary. A cut at tick 16 cancels the second right step.

```lean
import Gamelib.Presentation.Markers
open Gamelib Gamelib.Animation

def walk : Animation Nat (Unit → Rat) := ⟨[⟨0,fun _ => 0⟩,⟨2,fun _ => 1⟩]⟩

def steps : Option (Timeline Nat String) := do
  let clip ← walk.prepare 4
  let markers ← (clip.markers [⟨2,"right"⟩,⟨0,"left"⟩,⟨2,"dust"⟩]).toOption
  let layer : Layer Unit := {
    clip, slot := ⟨10,30,by decide⟩, looping := true, mode := .override, cut := some 16 }
  return layer.events markers 10 11 ++ layer.events markers 11 17

#guard steps == some [⟨10,"left"⟩,⟨12,"right"⟩,⟨12,"dust"⟩,⟨14,"left"⟩]
```

`Clip.markers` accepts local ticks from zero up to the exclusive clip duration. Markers can fall between pose keys. On failure the error contains every invalid entry in input order. Prepare the markers once and reuse them with the layer. The example converts the error to `none` for brevity.

`Layer.events markers start stop` includes the start tick and excludes the stop tick. Equal or reversed endpoints yield an empty list. Pass the same endpoint twice while paused. To resume, use the previous stop as the next start. `events_append` proves that adjacent updates give the same list as a single update. The function calculates the first relevant repetition by division and sorts emitted events by global tick. Ties preserve declaration order, including duplicates.

The slot, loop setting, clip duration and cut determine which ticks play. `events_at` relates every returned tick to `localTick`. Masks, fades and zero pose weight leave markers active.

### Change playback speed

At 1.5× speed, playback tick 2 reaches source tick 3. The pose skips tick 2, but the step at tick 2 still plays before the dust effect at tick 3.

```lean
import Gamelib.Presentation.Markers
import Gamelib.Time.PlaybackRate
open Gamelib Gamelib.Animation

def rate : PlaybackRate := .mk 3 2
#guard (List.range 5).map rate.sourceAt == [0,1,3,4,6]

def cues : Option (Timeline Nat String) := do
  let walk : Animation Nat (Unit → Rat) := ⟨[⟨0,fun _ => 0⟩]⟩
  let clip ← walk.prepare 4
  let markers ← (clip.markers [⟨3,"dust"⟩,⟨2,"step"⟩]).toOption
  let layer : Layer Unit := { clip, slot := ⟨0,4,by decide⟩, mode := .override }
  return rate.events (layer.events markers) 2 3

#guard cues == some [⟨2,"step"⟩,⟨2,"dust"⟩]
```

Pass `rate.sourceAt t` to `Playback.poseAt` and keep slots, cuts and fades in source ticks. Use absolute playback ticks from zero so fractional progress carries across updates. For runtime input, `PlaybackRate.ofTicks?` rejects a zero numerator or denominator. Pause by holding the playback clock still.

`rate.events` takes a half-open playback interval and queries only the corresponding source interval. It also accepts `MarkerTrack.events tracks`. A marker fires on the first tick that reaches or passes it, even if the pose has already left the slot. Holding a pose for several ticks never repeats its markers. `due_le_iff` proves the timing rule. `events_append` and `events_ordered` preserve the source reader’s guarantees about splitting updates and event order.

### Switch speeds during playback

Start at half speed. At playback tick 1 the clip has advanced half a source tick. Switching to 1.5× carries that half tick forward, so the next update reaches source tick 2 and delivers both markers.

```lean
import Gamelib.Time.PlaybackRate
open Gamelib

def slow : PlaybackRate := .mk 1 2
def clock := slow.clock.change 1 (.mk 3 2)
def cues (a b : Nat) : Timeline Nat String :=
  let xs : Timeline Nat String := [⟨0,"start"⟩,⟨1,"step"⟩,⟨2,"dust"⟩]
  xs.filter fun e => a ≤ e.atTime && e.atTime < b

#guard clock.position 1 == 1/2
#guard clock.sourceAt 2 == 2
#guard clock.events cues 0 2 == [⟨0,"start"⟩]
#guard clock.events cues 2 3 == [⟨2,"step"⟩,⟨2,"dust"⟩]
```

`clock.change b rate` keeps the old schedule through tick `b` and replaces all later speed changes. Apply changes in time order to keep each segment. A second change at the same tick replaces the first. The clock stores the exact rational position at each switch. Looking up earlier ticks can traverse later changes, without scanning the intervening ticks.

Use `clock.events (layer.events markers)` or `clock.events (MarkerTrack.events tracks)` with the same playback windows as before. For a window ending at or before `b + 1`, `PlaybackClock.events_before` proves that the switch leaves the event list unchanged. Supply `Layer.events_inside` or `MarkerTrack.events_inside` to establish that the reader respects its window.

### Pause selected tracks on a shared timeline

Use `PausePlan` to hold a character pose while the music and interface keep running. The two pauses below overlap. Together they stop five steps, from wall tick 1 through the step ending at tick 6.

```lean
import Gamelib.Time.PausePlan
open Gamelib

def pauses := PausePlan.prepare [⟨3,6,by decide⟩,⟨1,4,by decide⟩]
def slow : PlaybackRate := .mk 1 2
def character := pauses.apply (slow.clock.change 2 (.mk 3 2))

#guard (List.range 9).map pauses.elapsed == [0,1,1,1,1,1,1,2,3]
#guard character.position 6 == 1/2
#guard character.due 1 == 7
#guard character.position 8 == 5/2
```

A window `[a,b)` blocks each step from `t` to `t+1` for `a ≤ t < b`. Markers due at `a` still fire. The pose stays fixed through `b`, so the next marker can fire at `b+1` at the earliest. `PausePlan.events_hold` proves that the event window `[a+1,b+1)` is empty whenever the pauses cover every step.

Prepare the windows once in any order. Overlaps and duplicates count once. Apply the plan to each affected clock after scheduling its speed changes in playback ticks. Read poses and events from the resulting clock in wall ticks. In the example the switch at playback tick 2 moves to wall tick 7. Unaffected tracks keep their original clocks.

`elapsed_step` relates the interval calculation to advancing one tick at a time. `due_le_iff` identifies the first wall tick that reaches each playback tick. Both lookups scan windows up to the requested time and skip gaps by arithmetic.

### Reuse a pause schedule across frames

Build one index per plan when many tracks or frames share the same pauses. The index stores one entry per input window. Building it takes a single pass over the prepared plan. Each lookup uses binary search, including when windows overlap or share an endpoint.

```lean
import Gamelib.Time.PausePlan
open Gamelib

def plan := PausePlan.prepare [⟨2,5,by decide⟩,⟨4,7,by decide⟩]
def idx := plan.index
def track := idx.apply (PlaybackRate.mk 1 1).clock

#guard idx.paused 6 && !idx.paused 7
#guard idx.elapsed 7 == 2
#guard idx.nextFree 4 == 7
#guard track.due 2 == 2
#guard track.due 3 == 8
example (c : PlaybackClock) : idx.apply c = plan.apply c := idx.apply_eq c
```

`idx.nextFree t` returns the first unpaused tick at or after `t`. The step from that tick to the next advances playback. Here the pose reaches source tick 2 just as the pause starts. Its marker fires at wall tick 2. The clock holds that pose through wall tick 7 and reaches source tick 3 at wall tick 8. Use `Index.apply_eq` to transfer a proof about the original clock to the indexed one.

### Choose one footstep track during a crossfade

Group the walk and run footsteps so that only the stronger layer supplies them. Keep independent effects such as dust on their own timeline.

```lean
import Gamelib.Presentation.Markers
open Gamelib Gamelib.Animation

def motion : Animation Nat (Unit → Rat) := ⟨[⟨0,fun _ => 0⟩]⟩

def transition : Option (Timeline Nat String × Timeline Nat String) := do
  let c ← motion.prepare 2
  let steps ← (c.markers [⟨0,"step"⟩]).toOption
  let strides ← (c.markers [⟨0,"stride"⟩]).toOption
  let dust ← (c.markers [⟨1,"dust"⟩]).toOption
  let walk : Layer Unit := {
    clip := c, slot := ⟨0,8,by decide⟩, mode := .override, looping := true, fade := ⟨0,4⟩ }
  let run : Layer Unit := {
    clip := c, slot := ⟨4,12,by decide⟩, mode := .override, looping := true, fade := ⟨4,0⟩ }
  let tracks : List (MarkerTrack Unit String) := [⟨walk,steps⟩,⟨run,strides⟩]
  return (MarkerTrack.events tracks 4 10,run.events dust 4 10)

#guard transition == some ([⟨4,"step"⟩,⟨6,"step"⟩,⟨8,"stride"⟩],
                           [⟨5,"dust"⟩,⟨7,"dust"⟩,⟨9,"dust"⟩])
```

At tick 6 both layers have half weight. The walk wins because it appears first. By tick 8 only the run is active. Dust starts at tick 5 even while the walk supplies footsteps.

`MarkerTrack.leader` returns the zero-based index of the first track with the highest positive strength. Strength is the layer weight times its fade gain during playback and zero outside playback. A cut removes the track at the cut tick. Masks and blend modes do not affect selection. If all strengths are zero, the result is `none`.

`MarkerTrack.events` keeps every marker from the leader in declaration order. If the leader has no marker on a tick, the group emits nothing on that tick. Selection happens independently at each tick, so a change of leader can still produce steps on consecutive ticks. Use `leader_spec`, `events_at` and `events_append` to reason about ties, emitted markers and adjacent updates.

For groups with multiple tracks, each query stores one selection per distinct candidate tick and sorts only the events it keeps. The scan stops at the first track with strength one. The cache lasts for one query. Split a long recording into adjacent updates to bound its memory use.

### Rotate across zero or keep full turns

Set `Layer.circular` for each absolute channel that should take the shortest path. A heading in degrees has period 360. A phase measured in turns has period 1. Leave the channel at `none` to preserve the number of turns in the keys.

```lean
import Gamelib.Presentation.Animation
open Gamelib Gamelib.Animation

def degrees : Circular := {period := 360}
def heading : Animation Nat (Unit → Rat) :=
  ⟨[⟨0,fun _ => 350⟩,⟨4,fun _ => 10⟩]⟩

def headings : Option (List Rat) := do
  let clip ← heading.prepare 5
  let layer : Layer Unit := {
    clip, slot := ⟨0,5,by decide⟩, mode := .override
    circular := fun _ => some degrees }
  return (List.range 5).map fun t =>
    degrees.wrap (layer.apply t (fun _ => 350) ())

#guard headings == some [350,355,0,5,10]
#guard degrees.delta 10 350 == -20
#guard degrees.delta 0 180 == -180
```

Linear sampling takes the shortest arc between successive keys. A weighted override also takes the shortest arc from the current pose to the sampled target. At exactly half a turn, `Circular.delta` chooses the negative direction. `Circular.shortest` compares the displacement with every whole-turn shift of the target.

The output stays relative to the base pose, so the last sample in the example is 370 before wrapping. Use `Circular.wrap` for display or equality checks. A zero weight preserves the original value. At full weight, `Layer.circular_override` proves that the wrapped result equals the wrapped target.

Additive layers always interpolate signed offsets directly. For two full spins, use offsets from 0 to 720 degrees. Wrap the result after applying the layers.

### Rotate a model and its attachment points

Sample a quaternion clip once per tick. Apply that rotation to the model axes and to each offset from the pivot. This example turns the forward axis from positive Z to negative Z around positive Y. The roof stays upright.

```lean
import Gamelib.Space.Rotation
import Gamelib.Presentation.Animation
open Gamelib

def forward : Vector3 := ⟨0,0,1⟩
def roof : Vector3 := ⟨0,1,0⟩
def socket := (Vec3.mk 0 2 3).toVector

def axes : Option (List (Vector3 × Vector3 × Vector3)) := do
  let finish ← Rotation3.ofUnit ⟨0,0,-1,0⟩
  let keys : Animation Nat Rotation3 := ⟨[⟨0,Rotation3.identity⟩,⟨4,finish⟩]⟩
  let clip ← keys.prepare 5
  let idx := clip.index
  return (List.finRange idx.duration).map fun t =>
    let r := idx.sample Rotation3.mix t
    (r.rotate forward,r.rotate roof,r.rotate socket)

#guard axes.bind (fun xs => xs[2]?) == some (⟨1,0,0⟩,roof,⟨3,2,0⟩)
#guard axes.bind (fun xs => xs[4]?) == some (⟨0,0,-1⟩,roof,⟨0,2,-3⟩)
```

For single clips, `clip.index` builds the same search structure independently of the interpolation function. Construction takes linear time and space in the key count. Each lookup uses logarithmically many key comparisons. `Clip.index_sample` proves that indexed and sequential sampling agree for any interpolation function and every valid local tick.

Use scalar-first Hamilton components `(w,x,y,z)`. `Rotation3.ofUnit` checks for squared length exactly one. Rounded export values can fail this check. `Rotation3.ofQuaternion` accepts any nonzero quaternion. Rotation divides out its squared length and returns rational coordinates. Structural equality compares stored components, so opposite signs compare unequal even though they rotate vectors identically.

`Rotation3.mix` aligns signs and linearly interpolates the components. With equal-length keys the resulting rotation follows normalized linear interpolation. Unequal lengths give the larger key more influence. Angular speed can vary. At a half turn the first nonzero component of each key is made positive to resolve the tie. Reversing the sign of either key preserves every rotated vector. Use intermediate keys to specify a longer path.

`a.compose b` applies `b` first. `compose_rotate`, `inverse_rotate` and `rotate_norm` prove the order, the inverse operation and preservation of squared length. A rotation acts on offsets about the origin. Use `Rigid3.point` to include translation.

### Place a nested attachment in world space

A rover carries a mast with a lamp at its tip. The lamp model has its origin one unit below its mounting point. The rover faces positive X, so the four-unit offset along local Z moves the lamp along world X.

```lean
import Gamelib.Presentation.Placement
open Gamelib

def parts : Assembly String String Unit :=
  [⟨⟨"rover","",()⟩,[⟨"top","mast"⟩]⟩,
   ⟨⟨"mast","",()⟩,[⟨"tip","lamp"⟩]⟩,
   ⟨⟨"lamp","",()⟩,[]⟩]

def joint : String → String → String → Option Joint3
  | "rover","top","mast" => some {socket := {position := ⟨0,2,0⟩}}
  | "mast","tip","lamp" => some {
      socket := {position := ⟨0,0,4⟩}, pivot := {position := ⟨0,1,0⟩} }
  | _,_,_ => none

def rover : Rigid3 := {position := ⟨10,0,0⟩, rotation := {q := ⟨1,0,1,0⟩}}
def lamp := parts.placeAt joint "rover" rover ["top","tip"]

#guard lamp.toOption.any fun (asset,pose) =>
  asset.id == "lamp" && pose.position == ⟨14,1,0⟩ &&
    pose.point ⟨0,1,0⟩ == ⟨14,2,0⟩

def plan := parts.preparePlacements "rover" [["top"],["top","tip"],["unknown"]]
def positions (world : Rigid3) :=
  (plan.run joint world).map fun r => r.toOption.map (·.2.position)

#guard positions rover == [some ⟨10,2,0⟩,some ⟨14,1,0⟩,none]
#guard positions {} == [some ⟨0,2,0⟩,some ⟨0,1,4⟩,none]
```

A joint specifies a socket in the parent model and a pivot in the child model. Both can have a position and a rotation. The pivot defaults to the child's origin and identity orientation. `Rigid3.attach` aligns the frames by composing the parent pose, the socket and the inverse pivot. `Assembly.placeAt_child` proves that every point expressed in the pivot frame lands at the corresponding socket point.

`Assembly.placeAt` checks the entire assembly for structural issues before walking the requested path. It distinguishes a missing root, a missing slot and a missing joint. Only traversed edges need joint data. Two slots can reference the same asset and give it different world poses. `placeAt_sound` ties the result to `Assembly.resolve`. Use the returned asset ID and pose to continue along a longer path. `placeAt_append` proves this gives the same result as walking from the original root.

For repeated queries, call `preparePlacements` once per assembly, root and list of paths. Slot keys need a `Hashable` instance. The plan checks the structure once and groups paths by shared prefixes. Each call to `plan.run` takes the current joint frames and root pose. In the example both successful queries share the transform for `"top"`. The third result carries a `missingSlot` error, which the example converts to `none` for display.

`preparePlacements_run` proves that the list of results equals individual `placeAt` calls in request order, including duplicates and errors. An empty list of paths yields an empty list of results. To inspect structural errors independently of the requested paths, use `parts.issues`.

Use `world.relativeTo parent` to move an object under a new parent while keeping its world pose. Use `pose.rotation.rotate` for directions and `pose.point` for positions. Rigid transforms preserve distance and exclude scaling. Existing translation-only placements convert with `Attachment3.rigid`.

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

For assets that enter and leave memory, [compare peak and cumulative memory](Transitions.md#memory-over-time) or [price repeated loads](Transitions.md#loading-costs). To schedule preparation around an audio cue, [check both budgets together](Transitions.md#schedule-a-cut-under-audio-and-memory-limits).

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
