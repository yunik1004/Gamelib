import VersoManual
import Gamelib.Core.CheckTable
import Gamelib.Interaction.MountContrast
import Gamelib.Logic.Basic
import Gamelib.Physics.BodyConstraints
import Gamelib.Physics.BodyDynamics
import Gamelib.Physics.RotationSearch
import Gamelib.Physics.TensorDynamics
import Gamelib.Presentation.FluidGrid
import Gamelib.Presentation.FluidVolume
import Gamelib.Presentation.ChainIK
import Gamelib.Presentation.BlendMachine
import Gamelib.Presentation.MotionChain
import Gamelib.Presentation.ParticleInteraction
import Gamelib.Presentation.Skinning
import Gamelib.Presentation.Animation
import Gamelib.Presentation.Assembly
import Gamelib.Presentation.Assembly.Audit
import Gamelib.Presentation.Assembly.Chain
import Gamelib.Presentation.Assembly.Slots
import Gamelib.Presentation.ContentRepair
import Gamelib.Presentation.Hierarchy
import Gamelib.Presentation.Hierarchy.Audit
import Gamelib.Presentation.Hierarchy.Bindings
import Gamelib.Presentation.Hierarchy.Changes
import Gamelib.Presentation.Hierarchy.Diagnosis
import Gamelib.Presentation.Hierarchy.EditCost
import Gamelib.Presentation.Hierarchy.Optimization
import Gamelib.Presentation.Hierarchy.Paths
import Gamelib.Presentation.Hierarchy.Rebuild
import Gamelib.Presentation.Hierarchy.Repair
import Gamelib.Presentation.Markers
import Gamelib.Presentation.Merge
import Gamelib.Presentation.ParticleBudget
import Gamelib.Presentation.ParticleMotion
import Gamelib.Presentation.ParticlePeak
import Gamelib.Presentation.ParticlePlayback
import Gamelib.Presentation.ParticleReport
import Gamelib.Presentation.Particles
import Gamelib.Presentation.Placement
import Gamelib.Presentation.PoseBlend
import Gamelib.Presentation.BendBounds
import Gamelib.Presentation.ContentRepair.Colors
import Gamelib.Presentation.Representation.ColorConflict
import Gamelib.Presentation.Representation.ColorIssues
import Gamelib.Presentation.RGB
import Gamelib.Presentation.Representation.Color
import Gamelib.Presentation.Revision
import Gamelib.Presentation.Selection
import Gamelib.Presentation.Selection.Basic
import Gamelib.Presentation.Selection.Budgets
import Gamelib.Presentation.Selection.Counts
import Gamelib.Presentation.Selection.Preferences
import Gamelib.Presentation.Surface
import Gamelib.Simulation.StateAudit
import Gamelib.Space.Rotation
import Gamelib.Time.CycleIndices
import Gamelib.Time.PausePlan
import Gamelib.Time.PlaybackRate
import Gamelib.Time.WindowPeak
import Gamelib.Space.UnitDirection
import Gamelib.Verification.Assignment.CountAudit
import Gamelib.Verification.Assignment.Shared
import Gamelib.Verification.Inspection.Evidence
import Gamelib.Verification.Inspection.Conflict
import Gamelib.Verification.MountWaivers
import Gamelib.Verification.Mounts.Appearance
import Gamelib.Verification.Mounts.Ledger
import Gamelib.Verification.Mounts.Replay
import Gamelib.Verification.Relocation
import Gamelib.Verification.ReplayAudit.Changes
import Gamelib.Verification.Residency.Memory
import Gamelib.Verification.Save.Checkpoints
import Gamelib.Verification.Save.Restore
import Gamelib.Verification.VariantBudget
import Gamelib.Verification.VariantCost
import Gamelib.Verification.VariantStrategy

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Character assets and assembly" =>
%%%
tag := "assets"
%%%

# Inventory rules and mounts
%%%
tag := "assets-inventory-rules-and-mounts"
%%%

## Require exactly one matching accessory
%%%
tag := "assets-require-exactly-one-matching-accessory"
%%%

Import `Gamelib.Logic.Basic`.

```lean
namespace AssetsExamples.RequireExactlyOneMatchingAccessory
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

def needsBlue : Rule Tag Unit := .whenTrue (.has .avatar) (.needs () (.has .blue))
#guard violations (scene [0]) needsBlue == [0]
#guard violations (scene [0,1,2]) needsBlue == []

#guard (scene [0,1]).accepts look
#guard !(scene [0,1,2]).accepts look
#guard (scene [0,1,2]).wrongCounts look == [0]
#guard (scene [0,1,2]).wrongTargets look 0 == [2]
end AssetsExamples.RequireExactlyOneMatchingAccessory
```

Node 0 needs a blue accessory. With only node 0, {name Gamelib.violations}`violations` reports the avatar. Adding nodes 1 and 2 satisfies {name Gamelib.Rule.needs}`Rule.needs` because node 1 is blue. The stricter rule rejects the extra accessory. `Graph.accepts` also rejects duplicate node IDs, checks both inclusive count ranges and tests every target. Both operations inspect only registered nodes. Set the minimum source count to one when a missing source must fail.

Use `Assembly.mount` when the relation has a specific slot path. Unlike the first-match lookup in `resolve`, it rejects any assembly issue, including an unrelated cycle. A successful `Mounted` value carries evidence of the path, structural validity and the payload check.

## Check a character and its mounted assets
%%%
tag := "assets-check-a-character-and-its-mounted-assets"
%%%

The courier carries a brass lantern in the right hand. Its glass must use one of two blue shades. Only the right hand may have an attachment on the courier, and nothing may attach to the glass.

Import `Gamelib.Presentation.Assembly.Audit`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.CheckACharacterAndItsMountedAssets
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
end AssetsExamples.CheckACharacterAndItsMountedAssets
```

Each `MountSpec` requires the full path to exist even when the rule list is empty. Use `[]` for the root path. The optional slot list restricts immediate children. Use `none` to allow any children and `some []` to require a leaf. Listing a slot permits it. Add a path through that slot to require it.

`Assembly.audit` checks the assembly structure once. If it finds structural errors, it returns those errors and skips path checks. Otherwise it reports the first missing step on each unresolved path, every failed rule and each unexpected child. Shared assets retain the path of each failed request.

`audit_iff` characterizes an empty report. By `audit_resolves`, all rules for a path hold on the same asset. Supply a custom rule type and a function from a rule and an asset to `Bool` for other payloads. These checks cover declared asset data. They do not inspect rendered pixels or infer properties from the intent string.

## Check the equipped sword and its HUD icon against measured revisions
%%%
tag := "assets-inspect-mounted-loadout"
%%%

The hero carries revision 7 of the sword. The HUD uses revision 3 of its icon.
An image report for revision 2 cannot certify the current icon, even if every pixel check passes.
Store the revision in each asset's content and keep mesh and image measurements in separate lists.

Import `Gamelib.Verification.Inspection.Evidence`.

```lean
namespace AssetsExamples.InspectLoadout
open Gamelib

inductive Id where
  | hero | sword | hud | icon
  deriving DecidableEq, Hashable

def loadout : Assembly Id String Nat :=
  [⟨⟨.hero,"",1⟩,[⟨"hand",.sword⟩]⟩, ⟨⟨.sword,"",7⟩,[]⟩,
   ⟨⟨.hud,"",1⟩,[⟨"weapon",.icon⟩]⟩, ⟨⟨.icon,"",3⟩,[]⟩]
def hand : MountPath Id String := ⟨.hero,["hand"]⟩
def weapon : MountPath Id String := ⟨.hud,["weapon"]⟩
def blue : RGB := ⟨0,100,220⟩

def mesh : MeshFacts :=
  ⟨300,[⟨"blade","steel",some blue,⟨⟨0,0,0⟩,⟨4,90,1⟩⟩,500⟩]⟩
def image : ImageFacts :=
  ⟨32,32,400,380,some ⟨2,2,28,28⟩,some blue,300⟩
def modelChecks : Inspection MeshFacts :=
  [MeshFacts.budget 400 600, MeshFacts.component "blade" "steel",
   MeshFacts.materialColor "steel" blue 0]
def iconChecks : Inspection ImageFacts :=
  [ImageFacts.dimensions 32 32, ImageFacts.transparentMargin 2, ImageFacts.color blue 0 300]

def audit (models : List (AssetEvidence Id Nat MeshFacts))
    (icons : List (AssetEvidence Id Nat ImageFacts)) :=
  [loadout.evidenceIssue? hand Asset.content modelChecks models,
   loadout.evidenceIssue? weapon Asset.content iconChecks icons].filterMap id

def models : List (AssetEvidence Id Nat MeshFacts) := [⟨.sword,7,mesh⟩]
#guard audit models [⟨.icon,2,image⟩] == [.evidence weapon (.stale .icon 3 [2])]
#guard audit models [⟨.icon,2,image⟩,⟨.icon,3,image⟩] == []
#guard audit [⟨.sword,7,{mesh with vertices := 401}⟩] [] ==
  [.evidence hand (.failed .sword 7 [(0,"budget 400 vertices, 600 triangles")]),
   .evidence weapon (.missing .icon 3)]

def measured := AssetEvidence.index models
def mounts := loadout.index
#guard (measured.evidenceIssue? modelChecks .sword 7).isNone
#guard measured.evidenceIssue? modelChecks .sword 8 == some (.stale .sword 8 [7])
#guard (mounts.evidenceIssue? hand Asset.content modelChecks measured).isNone
#guard mounts.evidenceIssue? hand Asset.content [MeshFacts.budget 200 600] measured ==
  some (.evidence hand (.failed .sword 7 [(0,"budget 200 vertices, 600 triangles")]))

def sameColor (m : MeshFacts) (i : ImageFacts) : Bool :=
  match m.select "blade" with
  | [blade] => i.consistent && blade.diffuse.any (fun rgb => i.dominant == some rgb)
  | _ => false

def pairChecks : Inspection (MeshFacts × ImageFacts) :=
  [⟨"Expected matching blade and icon colors", fun pair => sameColor pair.1 pair.2⟩]

def compareReports := loadout.pairEvidenceIssue? hand weapon Asset.content pairChecks
def icons : List (AssetEvidence Id Nat ImageFacts) := [⟨.icon,3,image⟩]
def recolor (color : Option RGB) : MeshFacts :=
  {mesh with parts := mesh.parts.map fun part => {part with diffuse := color}}
def gold : RGB := ⟨240,180,20⟩
def mismatch : PairEvidenceIssue Id String Nat :=
  .failed hand weapon (.sword,7) (.icon,3) [(0,"Expected matching blade and icon colors")]

#guard compareReports [⟨.sword,7,recolor (some gold)⟩]
  [⟨.icon,3,{image with dominant := some gold}⟩] == none
#guard compareReports [⟨.sword,7,recolor (some gold)⟩] icons == some mismatch
#guard compareReports [⟨.sword,7,recolor none⟩]
  [⟨.icon,3,{image with dominant := none, dominantCount := 0, opaqueCount := 0}⟩] == some mismatch
#guard compareReports [] [] == some (.left (.evidence hand (.missing .sword 7)))
#guard compareReports models [] == some (.right (.evidence weapon (.missing .icon 3)))

example : mounts.pairEvidenceIssue? hand weapon Asset.content pairChecks measured
    (AssetEvidence.index icons) = compareReports models icons :=
  loadout.index_pairEvidenceIssue? hand weapon Asset.content pairChecks models icons
end AssetsExamples.InspectLoadout
```

{name Gamelib.Assembly.evidenceIssue?}`Assembly.evidenceIssue?` follows the first matching
link at each step and reads the mounted asset's ID and revision. A broken path gives
`.broken` before any measurement check runs. Check the assembly separately for duplicate
declarations and verify which weapon should occupy the hand.

Each {name Gamelib.AssetEvidence}`AssetEvidence` record describes one ID and revision.
{name Gamelib.Inspection.evidenceIssue?}`Inspection.evidenceIssue?` requires one exact
match even when the inspection has no rules. An absent ID gives `.missing`.
If the ID exists only at other revisions, `.stale` lists those revisions in input order.
Two or more exact matches give `.ambiguous`, even if the measurements agree.
With one match, `.failed` lists every failed rule by zero-based index and message.

The third audit flags both the mesh with 401 vertices and the missing icon report.

Use {name Gamelib.Assembly.pairEvidenceIssue?}`Assembly.pairEvidenceIssue?` when
the icon should follow the equipped blade's color. Here the pair rule requires
exactly one blade, a consistent image report and two measured colors.
It compares the blade's diffuse color with the icon's dominant opaque color.
Two gold measurements pass even though the earlier checks require blue.
Two absent measurements fail.

The pair check resolves the left path and its evidence first, then the right.
If both reports are missing, you see the missing sword report first.
With one matching report per side, the check runs all pair rules.
A `.failed` result lists each failed rule in order and identifies both
assets by mount path, ID and revision.
{name Gamelib.Assembly.pairEvidenceIssue?_eq_none_iff}`Assembly.pairEvidenceIssue?_eq_none_iff`
proves that success requires both paths to resolve, one matching report
per side and every pair rule to pass. An empty rule list still checks both reports.

For repeated checks, build {name Gamelib.AssetEvidence.index}`AssetEvidence.index` once per
measurement list. The same record passes a budget of 400 vertices and fails at 200.
The index stores a count for duplicate records and keeps each ID's revision list in
input order. Repeated stale lookups reuse that list. Printing the full history
still visits every revision.
{name Gamelib.Assembly.index_evidenceIssue?}`Assembly.index_evidenceIssue?` proves that using
both indexes gives the same diagnostic as scanning the lists.
{name Gamelib.Assembly.index_pairEvidenceIssue?}`Assembly.index_pairEvidenceIssue?`
gives the same guarantee for {name Gamelib.Assembly.Index.pairEvidenceIssue?}`Assembly.Index.pairEvidenceIssue?`
with a separate evidence index for each side. Rebuild the evidence index
when the records change. Rebuild the mount index when the loadout changes.

{name Gamelib.Assembly.evidenceIssue?_eq_none_iff}`Assembly.evidenceIssue?_eq_none_iff`
ties a clean result to a resolved path, one matching record and passing checks.
The caller reads the files and assigns revision IDs. These checks cannot verify the
origin of the measurements or recognize a sword from its shape.

## Check a sword strike from material to sparks
%%%
tag := "assets-sword-strike"
%%%

The sword uses a blue steel tint and a normal map stored as data.
At tick 15 the hand reaches halfway between the guard and thrust poses.
Use the grip position to solve the elbow bend. Start a spark two units
beyond the grip along the blade.

Import `Gamelib.Presentation.Surface`, `Gamelib.Presentation.PoseBlend`, `Gamelib.Presentation.ParticleMotion`.

```lean
namespace AssetsExamples.SwordStrike
open Gamelib

def steel : RGB := ⟨90,150,210⟩
def normal : Surface.Texture String := {id := "blade-normal", encoding := .data}
def sword : Visual String (Surface String String String) RGB :=
  ⟨"longsword",⟨"metal",[("normal",normal)],
    [("metallic",.scalar (4/5)),("roughness",.scalar (1/5))]⟩,steel⟩

def style : List (Surface.Rule String String String) :=
  [.shader "metal",.texture "normal" normal,.palette [steel],
   .parameter "metallic" (.scalar (4/5)),.scalar "roughness" ⟨0,1/5,by decide +kernel⟩]

#guard (Surface.issues style sword).isEmpty
#guard Surface.issues style {sword with material.textures := []} == [(1,.texture "normal" [])]

def strike : Animation.BlendTree String Nat :=
  .mix (fun tick bone => if bone == "hand" then (tick : Rat) / 30 else 0)
    (.leaf fun _ bone => if bone == "hand" then {position := ⟨4,0,0⟩} else {})
    (.leaf fun _ _ => {position := ⟨8,0,0⟩})

def grip := strike.sample 15 "hand"
def arm : Animation.TwoBone := ⟨⟨0,0,0⟩,⟨5,0,0⟩,⟨10,0,0⟩⟩
#guard (strike.sample 15 "foot").position == ⟨0,0,0⟩
#guard arm.solve? grip.position ⟨0,1,0⟩ == some ⟨arm.root,⟨3,4,0⟩,⟨6,0,0⟩⟩
#guard (arm.solve? ⟨11,0,0⟩ ⟨0,1,0⟩).isNone

def sparks : Particle.Emitter String :=
  {id := "steel", start := 15, lifetime := 3, burst := 1}
def flight : Particle.Motion :=
  {origin := grip.point ⟨2,0,0⟩, velocity := ⟨1,2,0⟩, acceleration := ⟨0,-1,0⟩}
def glow : Animation.Clip Particle.Appearance :=
  { first := ⟨2,⟨1,1,0⟩,1⟩
    rest := [⟨2,⟨0,⟨1,0,0⟩,0⟩⟩]
    duration := 3
    positive := by decide
    ordered := by simp
    inside := by simp }

def sparkAt := sparks.sample? flight glow.index 15 0
#guard sparkAt 16 == some ⟨⟨9,3/2,0⟩,⟨1,1,0⟩,⟨1,⟨1,1/2,0⟩,1/2⟩⟩
#guard (sparkAt 18).isNone
end AssetsExamples.SwordStrike
```

{name Gamelib.Surface.issues}`Surface.issues` reports the missing normal map at rule
index 1. Duplicate bindings also fail. The check uses the declared inputs and
cannot verify the texture file or the rendered color.

{name Gamelib.Animation.BlendTree.sample}`BlendTree.sample` takes a separate weight
for each bone. Here both poses use the same world frame.
{name Gamelib.Animation.TwoBone.solve?}`TwoBone.solve?` bends the elbow toward
the pole above the shoulder. Both links have length five, so a grip eleven units
away is out of reach. A reachable grip can also give `none` if the bend direction
is ambiguous or the calculation needs an irrational square root. For the latter,
{ref "assets-radical-joint"}[keep the exact bend or request a numeric pose].

{name Gamelib.Particle.Emitter.sample?}`Emitter.sample?` selects birth tick 15 and
ordinal 0. At tick 16 the spark has moved for one tick under constant acceleration.
Size, linear RGB and opacity are halfway between the two keys. At tick 18
the spark has expired.

## Keep an irrational joint position
%%%
tag := "assets-radical-joint"
%%%

Two links of length five reach a point two units from the shoulder. The elbow lies one unit along the target axis and √24 units above it. {name Gamelib.Animation.TwoBone.solveRadical?}`TwoBone.solveRadical?` keeps the center, direction and radicand separately.

Import `Gamelib.Presentation.BendBounds`.

```lean
namespace AssetsExamples.Elbow
open Gamelib

def arm : Animation.TwoBone := ⟨⟨0,0,0⟩,⟨5,0,0⟩,⟨10,0,0⟩⟩
def grip : Vector3 := ⟨2,0,0⟩
def up : Vector3 := ⟨0,1,0⟩

#guard arm.solveRadical? grip up == some ⟨⟨1,0,0⟩,up,24⟩
#guard Radical.sqrtBounds? 24 1000 == some (2449/500,4899/1000)
#guard (arm.solveApprox? grip up 100 (1/200)).isNone
#guard (arm.solveApprox? grip up 1000 (1/200)).map (·.joint) == some ⟨1,9797/2000,0⟩
#guard (arm.solveRadical? ⟨11,0,0⟩ up).isNone

def shoulder : Rigid3 := ⟨⟨10,0,2⟩,{q := ⟨1,0,0,1⟩}⟩
#guard (arm.solveRadical? grip up).any fun bend =>
  ((bend.world shoulder).bounds? 1000).any fun box =>
    box.x.first == 5101/1000 && box.x.last == 2551/500 &&
      box.y.first == 1 && box.y.last == 1 && box.z.first == 2 && box.z.last == 2

end AssetsExamples.Elbow
```

{name Gamelib.Radical.sqrtBounds?}`Radical.sqrtBounds?` encloses the root in an interval at most `1/1000` wide here. {name Gamelib.Animation.TwoBone.solveApprox?}`TwoBone.solveApprox?` uses the midpoint and checks both squared link lengths against 25. The first sample exceeds the allowed error of `1/200` squared units. Increasing the precision gives a pose within that limit.

Rotate the shoulder by a quarter turn and move it to (10, 0, 2).
{name Gamelib.Animation.TwoBone.Bend.world}`Bend.world` keeps the elbow at
(10 − √24, 1, 2) without rounding. The negative direction reverses the
root endpoints when {name Gamelib.Animation.TwoBone.Bend.bounds?}`Bend.bounds?`
computes the x interval. The y and z coordinates stay exact.
{name Gamelib.Animation.TwoBone.Bend.bounds?_width}`Bend.bounds?_width`
bounds each interval width by the absolute direction component divided by the precision.

## Deform a sleeve and check contact during a swing
%%%
tag := "assets-deform-and-collide"
%%%

Three unit links start along the positive x axis. Turn the second joint
by ninety degrees to put the tip at (1, 2, 0). The cuff follows that
joint with three quarters of its weight. The sleeve keeps the rest.

Import `Gamelib.Physics.BodyConstraints`, `Gamelib.Presentation.MotionChain`, `Gamelib.Presentation.ParticleInteraction`, `Gamelib.Presentation.Skinning`.

```lean
namespace AssetsExamples.Sleeve
open Gamelib Gamelib.Animation.MotionChain

def links : List (Link Nat) := (List.range 3).map fun i =>
  {bone := i, offset := ⟨1,0,0⟩, maxSwingSq := 2}
def turn (candidate bone : Nat) : Rotation3 :=
  if bone == candidate then {q := ⟨1,0,0,1⟩} else .identity

#guard solve? links {} ⟨1,2,0⟩ 0 turn [0,1,2] == some 1

def seam : Skinning.Vertex Nat := ⟨⟨2,0,0⟩,[(0,1/4),(1,3/4)]⟩
def bindPose (bone : Nat) : Rigid3 := {position := ⟨bone,0,0⟩}
def raised (bone : Nat) := {bindPose bone with rotation := turn 1 bone}
#guard Skinning.deform? bindPose raised seam == some ⟨5/4,3/4,0⟩

def cloth : Visual String (Surface String Nat String) RGB :=
  ⟨"sleeve",⟨"fabric",[],[("weave",.scalar (1/2))]⟩,⟨40,60,80⟩⟩
#guard (Surface.Relation.parameter "weave").accepts cloth {cloth with geometry := "cuff"}

def swing : Motion.RigidSweep := ⟨{}, {rotation := {q := ⟨0,0,0,1⟩}}⟩
def blade : Motion.Sphere String := {id := "tip", center := ⟨2,0,0⟩, radius := 1/2}
def plate : Motion.Sphere String := {id := "shield", center := ⟨0,3,0⟩, radius := 1/2}
def contacts := Motion.contactsAt swing ⟨{},{}⟩ [blade] [plate]
#guard (contacts 0).isEmpty && (contacts 1).isEmpty
#guard contacts (1/2) == [("tip","shield")]

def spark : Particle.Body String :=
  ⟨"spark",{origin := (swing.atTime (1/2)).point blade.center, velocity := ⟨4,0,0⟩},2⟩
def wall : Box3 := ⟨⟨3,0,0⟩,⟨3,4,0⟩⟩
#guard Particle.Body.step [spark] 0 [(0,wall)]
    (fun _ hit => [⟨"flash",{origin := hit.position},1⟩]) ==
  [⟨"flash",{origin := ⟨3,2,0⟩},1⟩]
end AssetsExamples.Sleeve
```

{name Gamelib.Animation.MotionChain.solve?}`MotionChain.solve?` checks candidates in order.
The unit probe moves a squared distance of two under a quarter turn.
{name Gamelib.Skinning.deform?}`Skinning.deform?` expects world transforms for the
influencing bones. Negative weights or a total other than one reject the vertex.
{name Gamelib.Surface.Relation.accepts}`Surface.Relation.accepts` checks that
the sleeve and cuff each declare one matching weave parameter.

{name Gamelib.Motion.contactsAt}`Motion.contactsAt` checks only the requested
instant. The blade touches the shield halfway through the arc and clears it
at both ends. {name Gamelib.Particle.Body.step}`Particle.Body.step` checks
the entire straight path after updating velocity. The spark reaches the wall
three quarters of the way through the tick. The new flash starts moving next tick.
A positive pull strength attracts live particles toward one another.
A negative strength pushes them apart.

## Solve a reach and blend into it
%%%
tag := "assets-solve-and-blend"
%%%

A three-link arm starts straight. Find a pose with its tip at (1, 1, 1)
and give the arm four ticks to reach it.

Import `Gamelib.Presentation.ChainIK`, `Gamelib.Presentation.BlendMachine`.

```lean
namespace AssetsExamples.SolveAndBlend
open Gamelib Gamelib.Animation Gamelib.Animation.MotionChain

def arm : List (Link Nat) :=
  (List.range 3).map fun i => {bone := i, offset := ⟨1,0,0⟩, maxSwingSq := 2}

def reach := autoSolve? arm {} ⟨1,1,1⟩ 0 1
#guard reach.isSome

def machine : BlendMachine Bool Bool Nat where
  initial := false
  routes raised := if raised then [] else [⟨true,id,0,4⟩]
  pose raised _ bone :=
    {rotation := if raised then (reach.getD fun _ => .identity) bone else .identity}

def fade := machine.trigger machine.start true
def wrist (ticks : Nat) :=
  (tip arm {} fun bone => (machine.sample (fade.advance ticks) bone).rotation).position

#guard wrist 0 == ⟨3,0,0⟩
#guard wrist 4 == ⟨1,1,1⟩
end AssetsExamples.SolveAndBlend
```

{name Gamelib.Animation.MotionChain.autoSolve?}`MotionChain.autoSolve?` tries
quarter turns about the local axes from tip to root. Each new pass halves
the tangent of the half-angle. A successful pose meets every joint limit
and the squared error tolerance. The search can stall at a local minimum.

{name Gamelib.Animation.BlendMachine.trigger}`BlendMachine.trigger` takes the
first eligible transition and ignores triggers during a fade. Both clips
advance while {name Gamelib.Animation.BlendMachine.sample}`BlendMachine.sample`
blends their local poses. Check any intermediate poses that also need
to meet a reach constraint.

## Find contact during a turn and apply a force
%%%
tag := "assets-moving-contact"
%%%

The blade tip turns through half a circle. It passes through a point
that the start, midpoint and end samples all miss.

Import `Gamelib.Physics.RotationSearch`, `Gamelib.Physics.BodyDynamics`.

```lean
namespace AssetsExamples.MovingContact
open Gamelib Gamelib.Motion

def swing : RigidSweep := ⟨{},{rotation := {q := ⟨0,0,0,1⟩}}⟩
def point (x y : Rat) : Sphere Unit := {id := (),center := ⟨x,y,0⟩,radius := 0}
def search (b : Sphere Unit) := RotationSearch.search swing ⟨{},{}⟩ (point 2 0) b

#guard search (point (8/5) (6/5)) 0 == .unresolved 0 1
#guard search (point (8/5) (6/5)) 1 == .hit (1/4)
#guard search (point 0 3) 4 == .clear

def shield : DynamicBody := {}
def moved := shield.advance 1 ⟨0,2,0⟩ ⟨1,0,0⟩
#guard moved.pose.position == ⟨0,2,0⟩
#guard moved.pose.rotation.rotate ⟨1,0,0⟩ == ⟨0,1,0⟩

def strap : Pin Bool := {a := false,b := true,u := ⟨0,0,0⟩,v := ⟨0,0,0⟩}
def bodies (held : Bool) := if held then moved else shield
#guard (Pin.solve? [strap] bodies 0).isNone
#guard (Pin.solve? [strap] bodies 1).isSome
end AssetsExamples.MovingContact
```

{name Gamelib.Motion.RotationSearch.search}`RotationSearch.search` reports
one exact contact time. An earlier contact may exist. A clear result rules
out contact at every rational fraction of the frame. An unresolved result
gives the first interval that the search could not exclude at this depth.

The example chooses the force and its point of application.
{name Gamelib.Motion.DynamicBody.advance}`DynamicBody.advance` uses a
first-order angular step with isotropic inertia.
{name Gamelib.Motion.Pin.solve?}`Pin.solve?` translates the bodies to align
their anchors and preserves velocities. It returns a pose only if every
pin holds after the requested passes.

## Constrain a hinged rotor
%%%
tag := "assets-coupled-hinge"
%%%

Fix the rotor center to its base and allow spin around the z axis. Three rows constrain the center velocity. Two more constrain spin around x and y. The rotor starts with angular momentum on all three axes.

Import `Gamelib.Physics.TensorDynamics`.

```lean
namespace AssetExamples.Rotor
open Gamelib Gamelib.Motion

def tensor : InverseTensor := {xx := 2,yy := 3,zz := 4,xy := 1}
def bodies (base : Bool) : TensorBody :=
  if base then {inverseMass := 0,inertia := none}
  else {inertia := some tensor,velocity := ⟨1,2,3⟩,momentum := ⟨1,2,3⟩}
def x : AxisJoint Bool :=
  {a := false,b := true,u := ⟨0,0,0⟩,v := ⟨0,0,0⟩,axis := ⟨1,0,0⟩}
def y := {x with axis := ⟨0,1,0⟩}
def z := {x with axis := ⟨0,0,1⟩}
def hinge := [x,y,z,{x with angular := true},{y with angular := true}]

#guard (bodies false).spin == ⟨4,7,12⟩
#guard (AxisJoint.solve? hinge bodies).any fun out =>
  (out false).velocity == ⟨0,0,0⟩ && (out false).spin == ⟨0,0,12⟩
#guard (AxisJoint.solve? ({z with angular := true,target := 3} :: hinge) bodies).any
  fun out => (out false).spin == ⟨0,0,3⟩
#guard (AxisJoint.solve? (x :: hinge) bodies).isNone
end AssetExamples.Rotor
```

{name Gamelib.Motion.TensorBody}`TensorBody` stores world angular momentum. The off-diagonal entry in {name Gamelib.Motion.InverseTensor}`InverseTensor` couples x and y. A motor row changes the free spin from 12 to 3. Duplicating a row makes the system singular, so {name Gamelib.Motion.AxisJoint.solve?}`AxisJoint.solve?` fails. {name Gamelib.Motion.AxisJoint.solve?_spec}`AxisJoint.solve?_spec` guarantees each requested velocity on success. The solver leaves positions unchanged.

## Advect dye through a periodic grid
%%%
tag := "assets-advect-dye"
%%%

Give one face of a two-cell grid a speed of one cell per second. Equalizing the flow leaves both faces at half that speed. One second of flow moves half the dye into the neighboring cell.

Import `Gamelib.Presentation.FluidGrid`.

```lean
namespace AssetExamples.Dye
open Gamelib.FluidGrid

def cells : Array Cell := #[{u := 1,dye := 1},{}]
#guard project? 2 1 cells == some #[{u := 1/2,dye := 1},{u := 1/2}]
#guard step? 2 1 1 cells == some #[{u := 1/2,dye := 1/2},{u := 1/2,dye := 1/2}]
#guard (step? 2 1 2 cells).any fun out => total out == 1 && out[1]!.dye == 1
#guard (step? 2 1 3 cells).isNone
end AssetExamples.Dye
```

{name Gamelib.FluidGrid.project?}`FluidGrid.project?` solves for pressure on a small periodic grid. {name Gamelib.FluidGrid.step?}`FluidGrid.step?` transports velocity and dye. A three-second step would carry dye across more than one cell, so the step fails. {name Gamelib.FluidGrid.step?_spec}`FluidGrid.step?_spec` guarantees zero net flow in each cell, nonnegative dye and preservation of {name Gamelib.FluidGrid.total}`FluidGrid.total` on success.

## Move dye through a sealed volume
%%%
tag := "assets-voxel-flow"
%%%

A loop in the x-z plane carries dye from the first voxel into the second. Each voxel stores the speeds across its positive x, y and z faces. One cell per tick equals 65,536 speed units. The loop starts at one quarter of that speed. Viscosity reduces the first transfer from 14,336 dye quanta to 12,544.

Import `Gamelib.Presentation.FluidVolume`.

```lean
namespace AssetExamples.VoxelFlow
open Gamelib.FluidVolume

def room : Settings := {width := 2,height := 1,depth := 2}
def loop : Array Voxel :=
  #[{u := 16384,w := -16384,dye := scale},{w := 16384},{u := -16384},{}]
#guard project? room loop == some loop
#guard (step? room loop).any fun a => a[1]!.dye == 14336 && total a == scale
#guard (step? {room with viscosity := 1024} loop).any fun a =>
  a[1]!.dye == 12544 && closed room a
#guard (step? room #[{solid := true,dye := 1},{},{},{}]).isNone
end AssetExamples.VoxelFlow
```

{name Gamelib.FluidVolume.project?}`FluidVolume.project?` seals the outer walls and solid voxels. Each pressure sweep visits every voxel. A final pass routes residual flow along a tree in each connected region. Pressure is approximate. Increase the sweep count if the final correction exceeds the configured limit.

{name Gamelib.FluidVolume.step?}`FluidVolume.step?` rejects unstable transport and dye inside solids. {name Gamelib.FluidVolume.step?_spec}`FluidVolume.step?_spec` guarantees unchanged walls, zero discrete divergence and preservation of {name Gamelib.FluidVolume.total}`FluidVolume.total` on success. A transfer smaller than one dye quantum stays in its source voxel.

## Check impact timing across animation, sound and visual effects
%%%
tag := "assets-check-impact-timing"
%%%

The blade makes contact on frame 15 at 60 frames per second. Allow the
impact sound to start up to 10 milliseconds early or late. Require the
first spark to appear at contact or within one frame of the 24 fps
effect. All three clips start at the same time.

Import `Gamelib.Verification.Inspection.Conflict`, `Gamelib.Verification.Inspection.Evidence`.

```lean
namespace AssetsExamples.CheckImpactTiming
open Gamelib

def attack : Assembly String String Nat :=
  [⟨⟨"slash","",1⟩,[⟨"motion","swing"⟩,⟨"sound","clang"⟩,⟨"effect","sparks"⟩]⟩,
   ⟨⟨"swing","",4⟩,[]⟩, ⟨⟨"clang","",2⟩,[]⟩, ⟨⟨"sparks","",5⟩,[]⟩]

def motion : MountPath String String := ⟨"slash",["motion"]⟩
def sound : MountPath String String := ⟨"slash",["sound"]⟩
def effect : MountPath String String := ⟨"slash",["effect"]⟩

def swing : MarkerFacts String := ⟨TickGrid.ofNat 0 60,60,[⟨15,"contact"⟩]⟩
def clang (sample : Nat) : MarkerFacts String :=
  ⟨TickGrid.ofNat 0 48000,48000,[⟨sample,"onset"⟩]⟩
def sparks (frame : Nat) : MarkerFacts String :=
  ⟨TickGrid.ofNat 0 24,24,[⟨frame,"flash"⟩]⟩

#guard (swing.time "contact").toOption == some (1/4)
#guard (MarkerFacts.lag "contact" "onset" swing (clang 12480)).toOption == some (1/100)
#guard (MarkerFacts.lag "contact" "flash" swing (sparks 7)).toOption == some (1/24)

def sourceRows : List (AssetEvidence String Nat (MarkerFacts String)) := [⟨"swing",4,swing⟩]

def soundWindow : Interval Rat := ⟨-1/100,1/100,by decide +kernel⟩

def checkSound (sample : Nat) :=
  attack.pairEvidenceIssue? motion sound Asset.content
    [MarkerFacts.lagWithin "sound outside 10 ms" "contact" "onset" soundWindow]
    sourceRows [⟨"clang",2,clang sample⟩]

def checkEffect (frame : Nat) :=
  attack.pairEvidenceIssue? motion effect Asset.content
    [MarkerFacts.lagWithin "flash outside impact window" "contact" "flash"
      ⟨0,1/24,by decide +kernel⟩]
    sourceRows [⟨"sparks",5,sparks frame⟩]

#guard (checkSound 11520).isNone && (checkSound 12480).isNone
#guard checkSound 12481 == some (.failed motion sound ("swing",4) ("clang",2)
  [(0,"sound outside 10 ms")])
#guard (checkEffect 6).isNone && (checkEffect 7).isNone
#guard (checkEffect 5).isSome && (checkEffect 8).isSome

def invalidFrame : Bool :=
  match MarkerFacts.lag "contact" "flash" swing (sparks 24) with
  | .error (.target (.outside 24 24)) => true
  | _ => false

#guard invalidFrame
#guard (checkEffect 24).isSome

def audioGrid : MarkerFacts String := {clang 12481 with markers := []}

def soundRange : Bool :=
  match MarkerFacts.targetTicks "contact" soundWindow swing audioGrid with
  | .ok (some ticks) => ticks.first == 11520 && ticks.last == 12480
  | _ => false

def corrected : Bool :=
  match MarkerFacts.closestTick "contact" soundWindow swing audioGrid 12481 with
  | .ok (some sample) => sample == 12480 && (checkSound sample).isNone
  | _ => false

#guard soundRange
#guard corrected

def halfFrame (event : String) :=
  MarkerFacts.targetTicks event ⟨1/48,1/48,by decide +kernel⟩ swing (sparks 6)

def noPlacement : Bool :=
  match halfFrame "contact", halfFrame "unknown" with
  | .ok none, .error .missing => true
  | _, _ => false

#guard noPlacement

def contactRule := MarkerFacts.constraintFor "contact" soundWindow swing
def flashRule (frame : Nat) :=
  MarkerFacts.constraintFor "flash" ⟨0,1/200,by decide +kernel⟩ (sparks frame)

def alignSound : Bool :=
  let both := [contactRule,flashRule 6]
  match MarkerFacts.commonTicks both audioGrid,
        MarkerFacts.closestCommonTick both audioGrid 12481,
        MarkerFacts.placementConflict both audioGrid with
  | .ok (some ticks), .ok (some sample), .ok none =>
    ticks.first == 12000 && ticks.last == 12240 && sample == 12240
  | _, _, _ => false

def conflictingWindows : Bool :=
  let apart := [contactRule,flashRule 7]
  let missing := MarkerFacts.constraintFor "unknown" soundWindow swing
  match MarkerFacts.commonTicks apart audioGrid,
        MarkerFacts.placementConflict apart audioGrid,
        MarkerFacts.placementConflict (apart ++ [missing]) audioGrid,
        MarkerFacts.commonTicks [] audioGrid with
  | .ok none, .ok (some (.pair 1 0)), .error (2,.missing), .ok (some ticks) =>
    ticks.first == 0 && ticks.last == 47999
  | _, _, _, _ => false

def shortClip : Bool :=
  let both := [contactRule,flashRule 6]
  match MarkerFacts.placementConflict both {audioGrid with duration := 12000},
        MarkerFacts.placementConflict both {audioGrid with duration := 0} with
  | .ok (some (.single 1)), .ok (some .emptyClip) => true
  | _, _ => false

#guard alignSound
#guard conflictingWindows
#guard shortClip
end AssetsExamples.CheckImpactTiming
```

Give each {name Gamelib.MarkerFacts}`MarkerFacts` report a time grid, a duration
in ticks and a list of markers. Here the grid rates count frames or samples
per second. {name Gamelib.MarkerFacts.time}`MarkerFacts.time` adds the grid
origin to the marker tick divided by the rate. The contact time is exactly
one quarter of a second, or sample 12,000. Both endpoints of
{name Gamelib.MarkerFacts.lagWithin}`MarkerFacts.lagWithin` count, so sample
12,480 passes and the next sample fails.

{name Gamelib.Assembly.pairEvidenceIssue?}`Assembly.pairEvidenceIssue?` checks
the mounted revisions before comparing their markers. A failed timing rule
can mean a bad marker or a delay outside the allowed interval. To distinguish
them, call {name Gamelib.MarkerFacts.lag}`MarkerFacts.lag` on the reports.
It checks the source first, then the target, and subtracts source time from
target time. Each selected event must occur exactly once at a tick below
its clip's duration. The effect has frames 0 through 23, so frame 24 gives
a target error. Markers for other events do not affect this check.
{name Gamelib.MarkerFacts.lagWithin_iff}`MarkerFacts.lagWithin_iff` gives the
exact conditions for a passing pair, including both local tick bounds.

To move a late sound, use {name Gamelib.MarkerFacts.targetTicks}`MarkerFacts.targetTicks`
to find the inclusive range of valid samples. The search needs the source
marker and only the target grid and duration. You can plan the sound before
you have an onset marker. {name Gamelib.MarkerFacts.closestTick}`MarkerFacts.closestTick`
moves the request from sample 12,481 to 12,480. The example puts the onset
there and checks the mounted pair again.

A spark exactly 1/48 second after contact would fall halfway between
frames 6 and 7. The source marker exists, but no frame fits, so the result
is `.ok none`. An unknown source marker gives `.error .missing`.
{name Gamelib.MarkerFacts.targetTicks_spec}`targetTicks_spec` characterizes
the valid target ticks. {name Gamelib.MarkerFacts.closestTick_spec}`closestTick_spec`
guarantees the unique nearest valid tick when one exists.
{name Gamelib.MarkerFacts.lagWithin_iff_feasible}`lagWithin_iff_feasible`
proves that the timing rule passes exactly when the selected target marker
occurs once at a valid tick.

Now require the sound to start at the first spark or up to 5 milliseconds
later. Use {name Gamelib.MarkerFacts.constraintFor}`MarkerFacts.constraintFor`
for each source. With the spark on frame 6, the contact and spark windows
overlap from sample 12,000 through 12,240.
{name Gamelib.MarkerFacts.commonTicks}`MarkerFacts.commonTicks` returns that
range. {name Gamelib.MarkerFacts.closestCommonTick}`MarkerFacts.closestCommonTick`
moves the late onset to 12,240.

Frame 7 still passes the visual check, but its window starts at sample
14,000. No sample satisfies both rules. With no constraints, every sample
in the clip qualifies.
{name Gamelib.MarkerFacts.commonTicks_spec}`commonTicks_spec` characterizes
the shared range and {name Gamelib.MarkerFacts.closestCommonTick_spec}`closestCommonTick_spec`
gives the nearest sample when one exists.

Use {name Gamelib.MarkerFacts.placementConflict}`MarkerFacts.placementConflict`
to find out why placement failed. For frame 7, `.pair 1 0` identifies the
spark window first because it starts latest. The contact window ends
before it starts. Adding a missing source marker as the third constraint
gives an error at index 2 even though the first two windows never overlap.

With the spark back on frame 6, trim the clip to 12,000 samples. Its last
sample is 11,999. The spark requires sample 12,000 or later, so that
constraint fails on its own (`.single 1`). A zero-length clip gives `.emptyClip`.
{name Gamelib.MarkerFacts.placementConflict_spec}`placementConflict_spec`
proves that the reported constraints prevent placement.

## Show which color channels to change
%%%
tag := "assets-color-issues"
%%%

The lantern lens has blue set to 218. The team palette allows 220 or 240. The night scene requires 240. Check the channel edits for each failed rule before choosing a color for both.

Import `Gamelib.Presentation.Representation.ColorIssues`.

```lean
namespace AssetsExamples.ColorIssues
open Gamelib

def lens : Asset String (Visual String String RGB) :=
  ⟨"lens","",⟨"pane","glass",⟨0,100,218⟩⟩⟩
def day : RGB := ⟨0,100,220⟩
def night : RGB := ⟨0,100,240⟩
def rules : List (VisualRule String String String RGB) :=
  [.material "glass",.palette [day,night],.color night]

def report := VisualRule.issues rules lens
#guard report == [(1,.palette ⟨0,100,218⟩ [day,night]),(2,.color ⟨0,100,218⟩ night)]
#guard report.map (·.2.channelEdits?) ==
  [some [⟨.blue,218,220⟩],some [⟨.blue,218,240⟩]]
#guard VisualRule.repairColor? rules lens == some night
#guard VisualRule.issues rules (lens.recolor night) == []
end AssetsExamples.ColorIssues
```

{name Gamelib.VisualRule.issues}`VisualRule.issues` keeps the original zero-based rule indices. Rule 0 passes. For rule 1, {name Gamelib.VisualRule.Issue.channelEdits?}`channelEdits?` suggests 220 because it minimizes squared RGB distance within the palette. If two swatches tie, the first in the palette wins. Changing the blue byte to 220 would still fail rule 2. Use {name Gamelib.VisualRule.repairColor?}`repairColor?` to satisfy both.

An empty palette or a failed ID, geometry or material check gives `none` for the channel edits. No recoloring can fix that rule. These checks use declared RGB bytes. They do not sample the rendered lens.

## Repair a guard's sword color
%%%
tag := "assets-sword-color"
%%%

The guard must hold a steel sword in the right hand. A red crystal gem belongs in the sword's socket. The team palette allows blue or ice. The weapon palette allows blue or red. Only blue satisfies both.

Check the IDs along the path before trusting the gem. An axe with the same gem fails at depth one. Use the mount audit to check the shape, material and colors and to reject structural errors anywhere in the assembly.

Import `Gamelib.Core.CheckTable`, `Gamelib.Presentation.Assembly.Audit`, `Gamelib.Presentation.Assembly.Chain`, `Gamelib.Presentation.Representation.Color`.

```lean
namespace AssetsExamples.GuardSword
open Gamelib

inductive Id where | guard | sword | axe | gem deriving DecidableEq
inductive Slot where | rightHand | socket deriving DecidableEq
inductive Shape where | body | blade | head | stone deriving DecidableEq
inductive Surface where | cloth | steel | crystal deriving DecidableEq
abbrev Look := Visual Shape Surface RGB
abbrev Rig := Assembly Id Slot Look
abbrev Rule := VisualRule Id Shape Surface RGB

def blue : RGB := ⟨20,60,180⟩
def ice : RGB := ⟨160,200,240⟩
def faded : RGB := ⟨21,62,180⟩
def red : RGB := ⟨190,20,30⟩

def equip (weapon : Id) (tint : RGB) : Rig :=
  [⟨⟨.guard,"",⟨.body,.cloth,blue⟩⟩,[⟨.rightHand,weapon⟩]⟩,
   ⟨⟨weapon,"",⟨if weapon == .sword then .blade else .head,.steel,tint⟩⟩,[⟨.socket,.gem⟩]⟩,
   ⟨⟨.gem,"",⟨.stone,.crystal,red⟩⟩,[]⟩]

def chain (rig : Rig) :=
  rig.firstChainIssue? Asset.id .guard .guard [(.rightHand,.sword),(.socket,.gem)]

def blade : List Rule :=
  [.id .sword,.geometry .blade,.material .steel,.palette [blue,ice],.palette [blue,red]]
def spec : List (MountSpec Id Slot Rule) :=
  [⟨.guard,[.rightHand],blade,none⟩,
   ⟨.guard,[.rightHand,.socket],[.id .gem,.geometry .stone,.material .crystal,.color red],some []⟩]

def checks : List (Check Rig) :=
  [⟨"weapon",fun r => (chain r).isNone⟩,
   ⟨"mount rules",fun r => (r.audit VisualRule.accepts spec).isEmpty⟩]

#guard chain (equip .axe blue) == some (.mismatch 1 .sword .axe)
#guard Check.tableFailures checks [equip .sword blue,equip .sword faded,equip .axe blue] ==
  [⟨1,1,"mount rules"⟩,⟨2,0,"weapon"⟩,⟨2,1,"mount rules"⟩]

def fix (rig : Rig) : Option Rig := do
  let item ← rig.resolve .guard [.rightHand]
  let color ← VisualRule.repairColor? blade item
  let result := rig.editContent item.id fun look => { look with color }
  guard (Check.passes checks result)
  return result

#guard (fix (equip .sword faded)).map (·.resolve .guard [.rightHand]) ==
  some (some ⟨.sword,"",⟨.blade,.steel,blue⟩⟩)
#guard (fix (equip .axe blue)).isNone

def fakeGem := (equip .sword blue).editContent .gem fun look => { look with material := .cloth }
#guard chain fakeGem == none
#guard (fix fakeGem).isNone
end AssetsExamples.GuardSword
```

The table uses zero-based row and rule positions. Row 1 has the right sword in the wrong color. Row 2 fails both checks. Use {ref "verification-check-table"}[table diagnostics] to locate individual failures. The chain check uses the first matching part and slot at each depth. It accepts the fake gem because the ID matches. The mount audit rejects its cloth material. Only the audit checks the whole assembly.

`VisualRule.repairColor?` keeps a valid color. Otherwise it minimizes squared RGB distance among colors that satisfy every rule. Ties follow the first color constraint's order. See {ref "modeling-swatch-budget"}[swatch distance] for the units. A wrong ID, shape or material cannot be fixed by recoloring. The theorem `repairColor?_eq_none_iff` covers every RGB value.

The example edits the asset by ID and checks the resulting assembly again. All mounts that share that ID see the same edit. Include their requirements in the audit if they must also pass.

The following proof covers every starting RGB value for these two loadouts. Blue is feasible for the sword. Any other result would have to equal both ice and red. The axe fails the ID check for every color.

Continue in the same file.

```lean
namespace AssetsExamples.GuardSword
open Gamelib

theorem fix_sword (tint : RGB) : fix (equip .sword tint) = some (equip .sword blue) := by
  let item : Asset Id Look := ⟨.sword,"",⟨.blade,.steel,tint⟩⟩
  have lookup : (equip .sword tint).resolve .guard [.rightHand] = some item := rfl
  have repair : VisualRule.repairColor? blade item = some blue := by
    have h := VisualRule.repairColor?_spec blade item
    cases hit : VisualRule.repairColor? blade item with
    | none =>
      rw [hit] at h
      have impossible : true = false := h blue
      contradiction
    | some c =>
      rw [hit] at h
      have ok := h.1
      simp [blade,VisualRule.accepts,Asset.recolor,item] at ok
      have distinct : ice ≠ red := by decide
      grind
  simp only [fix,lookup,Option.bind_eq_bind,Option.bind_some,repair]
  rfl

theorem fix_axe (tint : RGB) : fix (equip .axe tint) = none := by
  let item : Asset Id Look := ⟨.axe,"",⟨.head,.steel,tint⟩⟩
  have lookup : (equip .axe tint).resolve .guard [.rightHand] = some item := rfl
  have repair : VisualRule.repairColor? blade item = none :=
    (VisualRule.repairColor?_eq_none_iff blade item).mpr fun _ => rfl
  simp only [fix,lookup,Option.bind_eq_bind,Option.bind_some,repair]
  rfl

end AssetsExamples.GuardSword
```

## Recolor a sword shared by two characters
%%%
tag := "assets-shared-sword"
%%%

The guard holds a sword that the scout wears on a belt. Both paths refer to the same asset ID. The guard can keep the original ice tint, but the scout allows only red or blue. To meet both requirements, change the sword to blue.

Import `Gamelib.Presentation.ContentRepair.Colors`, `Gamelib.Presentation.Representation.ColorConflict`.

```lean
namespace AssetsExamples.SharedSword
open Gamelib

abbrev Look := Visual String String RGB
abbrev Rule := VisualRule String String String RGB

def blue : RGB := ⟨20,60,180⟩
def ice : RGB := ⟨160,200,240⟩
def red : RGB := ⟨190,20,30⟩

def sword : Asset String Look := ⟨"sword","",⟨"blade","steel",ice⟩⟩
def rig : Assembly String String Look :=
  [⟨⟨"guard","",⟨"body","cloth",blue⟩⟩,[⟨"hand","sword"⟩]⟩,
   ⟨⟨"scout","",⟨"body","cloth",red⟩⟩,[⟨"belt","sword"⟩]⟩,
   ⟨sword,[]⟩]

def specs : List (MountSpec String String Rule) :=
  [⟨"guard",["hand"],[.palette [ice,blue]],none⟩,
   ⟨"scout",["belt"],[.palette [red,blue]],none⟩]

#guard rig.contentRules specs "sword" ==
  [(⟨"guard",["hand"]⟩,.palette [ice,blue]),
   (⟨"scout",["belt"]⟩,.palette [red,blue])]
#guard VisualRule.repairColor? (rig.sharedRules (specs.take 1) "sword") sword == some ice
#guard VisualRule.repairColor? (rig.sharedRules specs "sword") sword == some blue

def repaired := (rig.repairColors specs).toOption

#guard repaired.bind (·.resolve "guard" ["hand"]) == some (sword.recolor blue)
#guard repaired.bind (·.resolve "scout" ["belt"]) == some (sword.recolor blue)

def exclusive : List (MountSpec String String Rule) :=
  [⟨"guard",["hand"],[.material "steel",.color ice],none⟩,
   ⟨"scout",["belt"],[.color red],none⟩]

def conflictingPaths := do
  let rows := rig.contentRules exclusive "sword"
  let ids ← VisualRule.colorConflict? (rows.map Prod.snd) sword
  return ids.filterMap fun i => rows[i]?.map Prod.fst

#guard (rig.repairColors exclusive).toOption.isNone
#guard conflictingPaths == some [⟨"guard",["hand"]⟩,⟨"scout",["belt"]⟩]
end AssetsExamples.SharedSword
```

Use `contentRules` to keep each rule paired with its path. Use `sharedRules` for the same rules without paths. Both lists preserve specification order and repeated rules. They skip unresolved paths. The final audit in `repairColors` rejects missing paths, forbidden children and structural errors.

In the second request, the guard requires ice and the scout requires red. The conflict indices select the two color rules and omit the steel requirement. See {ref "modeling-color-conflict"}[incompatible palettes] to test whether dropping one rule fixes the whole list.

On success, `repairColors_resolve` proves that each path still leads to the same asset with a color no farther from its original RGB value than in any other passing recoloring. By `repairColors_unchanged`, an assembly that passes already stays intact. The result covers the supplied specifications. It does not compare colors across different asset IDs.

On failure, the error list describes the remaining violations after other assets have received their proposed colors. No edited assembly accompanies the error. By `repairColors_iff`, no RGB-only edit can pass the entire audit.

## Check an equipped hat on the model and HUD
%%%
tag := "assets-check-equipped-model-and-icon"
%%%

The courier swaps a blue cap for an amber hood, then removes the hood.
Require a mesh on the model and a sprite on the HUD. Both must match the equipped style and color after each input.
When the player removes the hat, require both slots to be empty.

Import `Gamelib.Presentation.Assembly.Slots`, `Gamelib.Simulation.StateAudit`, `Gamelib.Verification.Save.Restore`, `Gamelib.Verification.Save.Checkpoints`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.EquippedHat
open Gamelib

abbrev Look := String × RGB
def cap : Look := ("cap",⟨0,100,220⟩)
def hood : Look := ("hood",⟨230,160,50⟩)

inductive Role where
  | mesh | sprite
  deriving DecidableEq

structure Outfit where
  equipped : Option Look
  model : Option String
  icon : Option String
  deriving DecidableEq

def parts (s : Outfit) : Assembly String String (Visual String Role RGB) :=
  [⟨⟨"courier","",⟨"body",.mesh,cap.2⟩⟩, (s.model.map (Mount.mk "head")).toList⟩,
   ⟨⟨"hud","",⟨"panel",.sprite,cap.2⟩⟩, (s.icon.map (Mount.mk "hat")).toList⟩,
   ⟨⟨"cap-model","",⟨"cap",.mesh,cap.2⟩⟩,[]⟩,
   ⟨⟨"cap-icon","",⟨"cap",.sprite,cap.2⟩⟩,[]⟩,
   ⟨⟨"blue-hood","",⟨"hood",.mesh,cap.2⟩⟩,[]⟩,
   ⟨⟨"hood-model","",⟨"hood",.mesh,hood.2⟩⟩,[]⟩,
   ⟨⟨"hood-icon","",⟨"hood",.sprite,hood.2⟩⟩,[]⟩]

def check (s : Outfit) :=
  (parts s).firstSlotIssue? (fun a => ((a.content.geometry,a.content.color),a.content.material))
    [⟨⟨"courier",[]⟩,"head",s.equipped.map (·,.mesh)⟩,
     ⟨⟨"hud",[]⟩,"hat",s.equipped.map (·,.sprite)⟩]

def bare : Outfit := ⟨none,none,none⟩
#guard (check bare).isNone
#guard check {bare with icon := some "hood-icon"} ==
  some (.mismatch 1 none (some (hood,.sprite)))
#guard check {bare with model := some "missing"} == some (.broken 0 (.missingPart "missing"))
#guard check ⟨some hood,some "blue-hood",some "hood-icon"⟩ ==
  some (.mismatch 0 (some (hood,.mesh)) (some (("hood",cap.2),.mesh)))
#guard check ⟨some hood,some "hood-icon",some "hood-model"⟩ ==
  some (.mismatch 0 (some (hood,.mesh)) (some (hood,.sprite)))
#guard check ⟨some cap,some "cap-model",some "cap-model"⟩ ==
  some (.mismatch 1 (some (cap,.sprite)) (some (cap,.mesh)))

inductive Action where
  | wearCap | wearHood | remove
  deriving DecidableEq

def game (refreshIcon : Bool) : Gamelib.System Outfit Action Unit :=
  ⟨bare,fun s action =>
    let next : Outfit := match action with
      | .wearCap => ⟨some cap,some "cap-model",some "cap-icon"⟩
      | .wearHood => ⟨some hood,some "hood-model",if refreshIcon then some "hood-icon" else s.icon⟩
      | .remove => bare
    some ⟨next,[]⟩⟩

def inputs : List Action := [.wearCap,.wearHood,.remove]
def audit (refreshIcon : Bool) := (game refreshIcon).firstStateIssue? check inputs

#guard (audit true).isNone
#guard audit false ==
  some (.after 1 .wearHood ⟨some hood,some "hood-model",some "cap-icon"⟩
    (.mismatch 1 (some (hood,.sprite)) (some (cap,.sprite))))

#guard (game false).endpoint bare inputs == some bare

theorem freshIcon (actions : List Action) :
    (game true).firstStateIssue? check actions = none := by
  rw [System.firstStateIssue?_eq_none]
  intro pre hpre
  clear hpre
  suffices ∀ s, check s = none →
      ∃ t, (game true).endpoint s pre = some t ∧ check t = none from
    this bare rfl
  induction pre with
  | nil => exact fun s ok => ⟨s,rfl,ok⟩
  | cons a rest ih =>
    intro s _
    cases a
    · exact ih ⟨some cap,some "cap-model",some "cap-icon"⟩ rfl
    · exact ih ⟨some hood,some "hood-model",some "hood-icon"⟩ rfl
    · exact ih bare rfl

end AssetsExamples.EquippedHat
```

{name Gamelib.Assembly.firstSlotIssue?}`firstSlotIssue?` distinguishes a missing asset record from an empty slot.
In this example the author records the mesh or sprite role in `Visual.material`. Swapping the mesh and sprite or using the mesh in both slots fails even when style and color match.
The first index in the replay failure identifies the second input, `.wearHood`. The second index identifies the HUD requirement.
Checking only the final outfit would miss the stale cap icon because `.remove` clears both slots.
{name Gamelib.System.firstStateIssue?}`firstStateIssue?` checks the initial state and every step of this input sequence.

`freshIcon` proves that the model and HUD agree with the equipment state after every prefix of any finite input sequence in `game true`. It checks the declared geometry, color and role for all three actions. It does not inspect mesh or sprite files.

## Restore the equipped hat and its icon
%%%
tag := "assets-restore-equipped-icon"
%%%

Save the equipped style and color. On load, rebuild the mesh and icon references from that pair.
Check the equipped item first. A decoder that drops the hood and clears both slots would pass the slot checks alone.

Continue in the same file.

```lean
namespace AssetsExamples.EquippedHat
open Gamelib

inductive LoadIssue where
  | changedItem
  | slot (issue : SlotIssue String String (Look × Role))
  deriving DecidableEq

def validate (before restored : Outfit) : Option LoadIssue :=
  if before.equipped != restored.equipped then some .changedItem
  else (check restored).map .slot

abbrev Save := SaveCodec Outfit (Option Look)
def rebuild : Save where
  encode := Outfit.equipped
  decode
    | none => some bare
    | some item =>
      if item == cap then some ⟨some cap,some "cap-model",some "cap-icon"⟩
      else if item == hood then some ⟨some hood,some "hood-model",some "hood-icon"⟩
      else none

def wearingHood : Outfit := ⟨some hood,some "hood-model",some "hood-icon"⟩
def stale := { wearingHood with icon := some "cap-icon" }
def copied := { wearingHood with icon := some "hood-model" }
#guard validate wearingHood copied ==
  some (.slot (.mismatch 1 (some (hood,.sprite)) (some (hood,.mesh))))
#guard rebuild.decode (rebuild.encode stale) == some wearingHood
#guard (rebuild.checkRestore validate stale).isNone

def wrongIcon : Save :=
  { rebuild with
    decode := fun data => if data == some hood then some stale else rebuild.decode data }
def lostItem : Save := { rebuild with decode := fun _ => some bare }

def checkpoints (codec : Save) :=
  codec.firstRestoreIssue? (game true) (fun _ => true) validate inputs

#guard (checkpoints rebuild).isNone
#guard checkpoints wrongIcon ==
  some (.after 1 .wearHood wearingHood
    (.rejected (some hood) stale (.slot (.mismatch 1 (some (hood,.sprite)) (some (cap,.sprite))))))
#guard checkpoints lostItem ==
  some (.after 0 .wearCap ⟨some cap,some "cap-model",some "cap-icon"⟩
    (.rejected (some cap) bare .changedItem))

theorem repairAcrossReplays (refresh : Bool) :
    rebuild.Restores (game refresh) (fun _ => true) validate := by
  intro s reach _
  cases reach with
  | start => rfl
  | @next s a c _ step =>
    cases a <;> simp [game] at step <;> subst c <;> rfl

theorem repairAtEachCheckpoint (refresh : Bool) (path : List Action)
    (out : Change Outfit Unit) (run : (game refresh).replay path = some out) :
    rebuild.firstRestoreIssue? (game refresh) (fun _ => true) validate path = none :=
  (rebuild.restores_iff_firstRestoreIssue ..).mp (repairAcrossReplays refresh) path out run

end AssetsExamples.EquippedHat
```

Here the player can save at the start and after every input.
{name Gamelib.SaveCodec.firstRestoreIssue?}`firstRestoreIssue?` finds the stale icon after the swap and the lost item after the first input.
{name Gamelib.SaveCodec.checkRestore}`checkRestore` accepts a repaired icon because the equipped item survives and the restored mesh and sprite match it.

The successful run covers four checkpoints in this recording. After each check, gameplay continues from the original state. The decoded copy never replaces it.
`repairAcrossReplays` proves that `rebuild` preserves the item and restores matching slots in every reachable state, even when gameplay left the old icon on screen. The proof checks the initial state and each possible last action. `repairAtEachCheckpoint` uses {name Gamelib.SaveCodec.restores_iff_firstRestoreIssue}`restores_iff_firstRestoreIssue` to apply that result to every successful recording.

## Add delays along a mount path
%%%
tag := "assets-add-delays-along-a-mount-path"
%%%

A light cue passes from a character rig through a lamp to its lens. Each part adds a delay in ticks. The lens starts after 10 ticks through the lamp and after 5 through the badge.

Import `Gamelib.Presentation.Assembly.Audit`.

```lean
namespace AssetsExamples.AddDelaysAlongAMountPath
open Gamelib

def rig : Assembly String String Nat :=
  [⟨⟨"rig","",2⟩,[⟨"hand","lamp"⟩,⟨"badge","lens"⟩]⟩,
   ⟨⟨"lamp","",5⟩,[⟨"window","lens"⟩]⟩,
   ⟨⟨"lens","",3⟩,[]⟩]

def delay := rig.foldPath (fun ticks part => ticks + part.content) 0 "rig"
private def checkResult1 : Bool :=
  (delay ["hand","window"]).toOption.map (fun (t,p) => (t,p.asset.id)) ==
    some (10,"lens")
#guard checkResult1
#guard (delay ["badge"]).toOption.map Prod.fst == some 5
#guard (delay []).toOption.map Prod.fst == some 2
private def checkResult2 : Bool :=
  delay ["hand","badge"] matches .error (.missingSlot "lamp" "badge")
#guard checkResult2

#guard rig.issuesIndexed.isEmpty
def broken : Assembly String String Nat :=
  [⟨⟨"rig","",2⟩,[⟨"badge","lens"⟩,⟨"badge","rig"⟩]⟩]
#guard broken.issuesIndexed ==
  [.occupied "rig" "badge",.missing "rig" "badge" "lens",.cycle ["rig","rig"]]

def catalog := rig.index
#guard (rig.inspectChain "rig" ["hand","window"]).toOption.map (·.map Asset.id) ==
  some ["rig","lamp","lens"]
private def missingBadge : Bool :=
  catalog.inspectChain "rig" ["hand","badge"] matches .error (.missingSlot "lamp" "badge")
#guard missingBadge
#guard (catalog.resolve "rig" ["badge"]).map Asset.id == some "lens"
#guard catalog.child "rig" "hand" == some "lamp"
#guard (catalog.foldPath (fun t p => t + p.content) 0 "rig" ["hand","window"]).toOption.map
  Prod.fst == some 10

def plan := rig.prepareAudit
def faster := plan.mapContent fun key ticks => if key == "lens" then 1 else ticks
def limits : List (MountSpec String String Nat) :=
  [⟨"rig",["badge"],[1],none⟩, ⟨"rig",["hand","window"],[1],none⟩]
def withinLimit (ticks : Nat) (a : Asset String Nat) := decide (a.content ≤ ticks)
#guard (plan.audit withinLimit limits).length == 2
#guard (faster.audit withinLimit limits).isEmpty
end AssetsExamples.AddDelaysAlongAMountPath
```

`foldPath` applies the supplied function to the root and each subsequent placement in order. It returns the accumulated value and the terminal part, including its child slots. It stops at the first missing part or slot. Use `issues` to check the entire assembly for duplicates, missing links and cycles.

`foldPath_value` proves agreement with a left fold over `lineage`. `foldPath_resolve` proves the terminal asset matches `resolve`. By `foldPath_error_iff`, changing the accumulator or update function preserves the path error.

For a large catalog, `issuesIndexed` uses hash tables to count IDs and slots, resolve children and track visited parts. It reports duplicate IDs first. For each part in source order it lists occupied slots before missing children. It then reports the first cycle found in traversal order. `issuesIndexed_eq` proves that this list matches `issues` exactly.

A shared child can occur on several branches. The traversal remembers completed parts across branches and removes each part from the active path on return. Only a link back to an active ancestor closes a cycle. For a path `[0,1,2,3,2]`, the diagnostic contains `[2,3,2]`. The indexed traversal stores pending visits and returns in a list. It processes each child before its next sibling without adding a call frame for each level. The list still needs memory for pending work.

If you also need path checks, use `prepareAudit` once and read `plan.errors`. The structural check shares its index with the plan.

Use `inspectChain` to see the assets along a path and identify its first missing part or slot. The lamp has no badge slot, so the error names the lamp and the requested slot. An empty path still checks the root. `inspectChain_toOption` proves that discarding the error gives the same result as `lineage`. Import `Gamelib.Presentation.Assembly.Index` for these operations alone.

For repeated queries, build `rig.index` once and reuse it across roots and paths. On the first occurrence of each part ID, the index stores the part and builds its slot table. It skips slot construction for later copies. Both ID and slot types need `Hashable` instances. Rebuild the index when parts, IDs, order or links change. For payload edits, use `catalog.mapContent` to keep both tables. A direct lookup avoids building tables for a single short path.

`index_foldPath` and `index_resolve` prove agreement with direct lookup, including failures. The first part with a given ID supplies all its slots. A later duplicate cannot add a slot. Within the chosen part, the first matching slot wins. Indexing leaves structural validation to `issues` and `audit`.

Both the badge and the lamp window use the same lens. Reducing its delay from three ticks to one clears both failures. `prepareAudit` saves the structural diagnostics and index. Start each independent preview from the original plan. Each lookup applies the edit again, so chaining previews also chains their edits.

`prepareAudit_mapContent` and `prepareAudit_audit` prove that a preview reports the same issues in the same order as a fresh audit. If the assembly has structural errors, both audits return those errors before checking any paths.

## Check inherited opacity along a mount path
%%%
tag := "assets-check-inherited-opacity-along-a-mount-path"
%%%

Two placements share the same blue lens. One sits behind a dimmed lantern. The other sits directly on the courier. The courier fades to half opacity and the lantern transmits one third. Only the first lens falls below the required quarter opacity.

Import `Gamelib.Interaction.MountContrast`, `Gamelib.Presentation.Assembly.Paths`, `Gamelib.Presentation.Assembly.Validation`.

```lean
namespace AssetsExamples.CheckInheritedOpacityAlongAMountPath
open Gamelib

def parts : Assembly String String RGB :=
  [⟨⟨"courier","",⟨0,0,0⟩⟩,[⟨"hand","lamp"⟩,⟨"badge","lens"⟩]⟩,
   ⟨⟨"lamp","",⟨230,160,50⟩⟩,[⟨"window","lens"⟩]⟩,
   ⟨⟨"lens","",⟨0,100,220⟩⟩,[]⟩]

def level (lamp : Rat) (part : Asset String RGB) : Rat :=
  match part.id with
  | "courier" => 1/2
  | "lamp" => lamp
  | _ => 1

def glass := ["hand","window"]
def brightEnough (path : List String) :=
  (parts.opacityAt (level (1/3)) "courier" path).any (· ≥ 1/4)

#guard parts.issues.isEmpty
#guard (parts.lineage "courier" glass).map (·.map Asset.id) ==
  some ["courier","lamp","lens"]
#guard parts.needs "courier" glass (· == ⟨0,100,220⟩)
#guard parts.opacityAt (level (1/3)) "courier" glass == some (1/6)
#guard !brightEnough glass && brightEnough ["badge"]
#guard parts.opacityAt (level 0) "courier" glass == some 0
#guard parts.opacityAt (level (4/3)) "courier" glass == none

private def checkResult1 : Bool :=
  match parts.checkOpacity (level (1/3)) "courier" glass (1/4) with
    | .error (.below 1 "lamp" prior after) => prior == 1/2 && after == 1/6
    | _ => false
#guard checkResult1
#guard (parts.checkOpacity (level (1/3)) "courier" glass (1/6)).toOption == some (1/6)
private def checkResult2 : Bool :=
  parts.checkOpacity (level 0) "courier" ["hand","lid"] (1/4) matches
    .error (.missingSlot "lamp" "lid")
#guard checkResult2

def black : RGB := ⟨0,0,0⟩
def lensContrast (path : List String) :=
  parts.contrastAt Asset.content (level (1/3)) "courier" path black 2

#guard lensContrast glass == some .fail
#guard lensContrast ["badge"] == some .pass
#guard lensContrast ["hand","lid"] == none
#guard parts.index.contrastAt Asset.content (level (1/3)) "courier" glass black 2 ==
  lensContrast glass
end AssetsExamples.CheckInheritedOpacityAlongAMountPath
```

`lineage` follows one slot path. Entry zero is the root. By `lineage_spec`, entry i matches `resolve` on the first i slots. Both functions use the first matching ID and slot. Check `issues` or `audit` separately to reject malformed assemblies.

`opacityAt` models multiplicative inheritance. It returns `none` for an unresolved path or a factor outside the closed interval from 0 to 1, even if an earlier factor was zero. `opacityAt_spec` proves that a successful result stays in that interval and equals zero exactly when some part on the path has zero opacity. Camera framing and occlusion require separate checks.

`checkOpacity` reports where the cumulative opacity first falls below the minimum. Here the lamp at depth 1 reduces the value from `1/2` to `1/6`. The lens inherits the deficit. The root has depth 0. Use `path.take depth` to locate the reported part.

The same index supports `lineage`, `opacityAt` and `checkOpacity`. The check rejects an out-of-range minimum first, then a missing part or slot, then the first invalid local factor in root-to-leaf order. Even a fully transparent parent cannot hide malformed data. A valid minimum is inclusive. `checkOpacity_ok` relates success to `opacityAt`. `checkOpacity_below` proves the reported change and that all earlier steps met the minimum.

Both placements use the same blue lens against black. At half opacity the badge meets the minimum contrast ratio of 2. Behind the lantern the lens has only 1/6 opacity and fails. Use {name Gamelib.Assembly.contrastAt}`Assembly.contrastAt` to check the final asset color with the opacity of every part on its path. The check assumes a solid background and linear-light compositing. Ancestors contribute opacity only. It does not sample pixels, lighting or occlusion.

A missing path or invalid opacity gives `none`. Use `checkOpacity` with a minimum of zero to locate that error. On a valid path a ratio below one gives `some .invalid`. Increasing precision preserves a missing result or a definite verdict by {name Gamelib.Assembly.contrastAt_stable}`Assembly.contrastAt_stable`. For `some .uncertain`, see {ref "systems-translucent-srgb"}[translucent color precision].

## Repair a payload shared by several paths
%%%
tag := "assets-repair-a-payload-shared-by-several-paths"
%%%

Two slots show the same light. The first permits blue or ice. The second permits green or ice. Trying blue at the first slot would leave the second one wrong. The only color that works for both is ice.

Import `Gamelib.Presentation.ContentRepair`, `Gamelib.Presentation.Revision`.

```lean
namespace AssetsExamples.RepairAPayloadSharedBySeveralPaths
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

def alternatives := before.contentAlternatives VisualRule.accepts recolor incompatible 1
#guard alternatives.toOption ==
  some [⟨⟨(),(),.amber⟩,[(⟨0,[2]⟩,.color .green)]⟩,
        ⟨⟨(),(),.green⟩,[(⟨0,[1]⟩,.color .amber)]⟩]

def exceptions : List (MountWaiver Nat Nat Requirement) :=
  [⟨1,⟨0,[1]⟩,.color .amber⟩]

#guard (alternatives.toOption.map fun rows => rows.map (·.coveredBy 1 exceptions)) ==
  some [false,true]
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
end AssetsExamples.RepairAPayloadSharedBySeveralPaths
```

`repairContent` checks the current payload first. When it fails, the function tries the candidates for that ID in order. It selects the first one that passes every rule on every path to the ID. The panel stays amber, and `contentDiff` reports one edit for the shared light.

The function runs a final audit and returns either the complete assembly or a list of mount issues. If no candidate fits an ID, the audit reports failures against its original payload. A report can therefore omit rules that the original passes but a candidate would fail. Missing mounts and unexpected children require structural edits.

`repairContent_sound` proves the result passes the audit and uses only the original or listed payloads. `repairContent_complete` proves the search preserves any asset that another permitted repair could leave unchanged. By `repairContent_iff`, failure rules out every combination of the supplied choices. These guarantees cover independent payload rules in `MountSpec`. For constraints between different assets, use {ref "assets-select-compatible-assets-from-a-catalog"}[catalog selection].

## Explain conflicting rules on a shared asset
%%%
tag := "assets-explain-conflicting-rules-on-a-shared-asset"
%%%

In the previous example, the amber light passes the first slot’s color rule. The ordinary audit flags only the second slot. Changing the light to green would break the first rule. `contentConflicts` identifies both paths and drops the unrelated geometry check.

The result is an `Except`. Structural errors, unresolved paths and unexpected children produce `.error` with the corresponding audit issues. Otherwise `.ok` lists one conflict per unrepairable asset in first reference order. Each entry includes the original asset and a list of path and rule pairs. Use `contentRules` to see the full set for an ID.

`contentConflicts_minimal` proves that none of the original or listed payloads can satisfy the reported rules together. Removing any one rule from that group makes the rest of the group satisfiable. Other conflicts can remain in the full specification, and a smaller conflicting group may exist. `contentConflicts_iff` proves that `.ok []` means exactly that `repairContent` succeeds.

See the example in {ref "assets-repair-a-payload-shared-by-several-paths"}[Repair a payload shared by several paths].

## Compare exceptions for one asset
%%%
tag := "assets-compare-exceptions-for-one-asset"
%%%

Use `contentAlternatives test options specs id` to compare the original payload and its replacements against every rule for that ID. In the light example, keeping amber requires an exception at slot 2. Switching to green requires one at slot 1. Blue and ice would violate both rules, so neither appears.

Each row contains a proposed `value` and its `rejected` path and rule pairs. The list keeps a candidate when no other choice violates a strict subset of those pairs. Two choices can both matter even when one violates more rules. Equal sets keep the original first, then the earliest replacement. Repeated rules remain visible in the report and count as a single exception at the same path. Rules must support `DecidableEq`.

`contentAlternatives_spec` proves that each row reports its exact failures and every omitted choice has a representative with the same or fewer failures by inclusion. By `contentAlternatives_waive`, a proposed set of exceptions suffices for this ID exactly when it covers every rejection in at least one row. These reports leave the assembly and the requirements unchanged. Invalid structure, unresolved paths, unexpected children and unknown IDs produce errors.

See the example in {ref "assets-repair-a-payload-shared-by-several-paths"}[Repair a payload shared by several paths].

## Apply an exception at one path
%%%
tag := "assets-apply-an-exception-at-one-path"
%%%

In the example above, `exceptions` permits asset 1 at slot 1 of root 0 to skip the amber requirement. Slot 2 still requires green. `auditWithWaivers` reports that violation, and `repairWithWaivers` finds a green replacement. Passing the original specifications to `audit` still checks both colors.

`row.coveredBy id exceptions` checks the exceptions you already have. The example returns `[false,true]` because only the green alternative passes with the exception at slot 1. `contentAlternatives_withWaivers` proves that at least one row passes exactly when the original payload or a listed replacement satisfies every remaining rule for that ID. Other assets can still fail their checks.

Use `row.proposedWaivers id` with the ID passed to `contentAlternatives` to turn a row’s rejections into proposed exceptions. Each `MountWaiver` matches an asset ID, a root and slot path, and a rule. It covers repeated occurrences of that rule at that path. Changing the payload can move the exception between active and satisfied. Replacing the mounted ID or removing the rule makes it stale. Restoring the original ID and rule puts the exception back in scope.

`staleWaivers` lists exceptions whose target or rule no longer matches. It does not check the assembly structure. `mem_auditWithWaivers` proves that only matching rule rejections disappear. Structural issues, missing paths and unexpected children remain visible. `repairWithWaivers_iff` proves the search succeeds exactly when some permitted combination passes that audit.

For a custom selection policy, `filterRules` retains rules by root, path, resolved ID and rule. Recompute its output whenever links change. `filterRules_mapContent` proves that edits limited to payloads preserve the selection.

See the example in {ref "assets-repair-a-payload-shared-by-several-paths"}[Repair a payload shared by several paths].

## Review exceptions after an edit
%%%
tag := "assets-review-exceptions-after-an-edit"
%%%

Run `reviewWaivers` on the assembly you intend to ship. It returns three lists in first occurrence order, with duplicate exceptions removed.

:::table +header
*
  * Field
  * Meaning
*
  * `active`
  * The rule fails at the specified path and ID. The exception suppresses a rejection.
*
  * `satisfied`
  * The rule still applies and the asset passes it without the exception.
*
  * `stale`
  * The path, ID or rule no longer matches the declaration.
:::

The amber exception in the example starts in `satisfied`. Recoloring the light green moves it to `active`. Replacing the exact color rule with a palette moves it to `stale`. If the assembly has structural errors, missing paths or unexpected children, the review returns those issues instead of classifying exceptions.

`reviewWaivers_minimum` proves that keeping only `active` preserves the full ordered audit report. Every list producing the same report must include those exceptions. This applies to the current assembly and specifications. Removing a satisfied exception before a repair can change which replacement the search selects. The review itself makes no edits.

See the example in {ref "assets-repair-a-payload-shared-by-several-paths"}[Repair a payload shared by several paths].

## Review exceptions across game states
%%%
tag := "assets-review-exceptions-across-game-states"
%%%

A signal starts at level zero. One input raises it to level one. The opening rule requires zero in both states. An exception looks unnecessary at the opening but suppresses a rejection after the input.

Import `Gamelib.Verification.MountWaivers`, `Gamelib.Verification.Mounts.Replay`.

```lean
namespace AssetsExamples.ReviewExceptionsAcrossGameStates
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
end AssetsExamples.ReviewExceptionsAcrossGameStates
```

`MountPlan.reviewWaivers` takes an explicit state list. A successful `.reviewed rows active` contains a review for each state in input order. The shared list keeps each exception needed anywhere in those states once, in exception declaration order. A structural or path error returns `.blocked state issues` at the first affected state. `reviewWaivers_order` proves this ordering, including repeated states.

The survey removes duplicate exceptions once before checking the states. It keeps a review for every listed state, so memory still grows with the number of rows. For a custom traversal, `Assembly.reviewDistinctWaivers` accepts a precomputed list and a proof that it has no duplicates.

Use `activeWaivers` or `activeReachable` when you only need the shared list. Both discard each state’s audit after checking it. They keep checking for structural errors even after every exception has matched. `activeWaivers_eq` and `activeReachable_eq` prove that the exception order and first failure agree with the full survey. Reachability still stores the checked states.

`reviewReachable` uses `System.checkedStates`. An `.exact` result covers every state reachable with the listed actions. A `.throughLimit` result covers only paths up to the given input count. The order of those states is unspecified. An `.invalidCertificate` result gives no recommendation. In the example, the empty list at depth zero misses the exception needed at depth one.

`withWaivers` applies exceptions to each state's own rules. The transition still fails because the comparison requires the signal level to stay constant. `reviewReachable_spec` proves the shared list is the least set preserving all state audits in scope. `SurveySpec.auditStep_eq` extends that guarantee to the full transition report when both endpoints are in scope.

## Replay the first use of an exception
%%%
tag := "assets-replay-the-first-use-of-an-exception"
%%%

In the signal example, `findWaiverUse` returns the shortest input sequence ending in a state where the original audit rejects the specified rule at that path and asset ID. The query works before the exception has been granted. It searches for an actual rejection. If a structural issue prevents the rule check, use `reviewReachable` to investigate the blocked review.

Use `findWaiverChange old game new actions limit` to compare two exception lists. It detects differences anywhere in the state report, even if both versions fail on the same first rule. Replay a returned path and pass its final state to `waiverChanges old new state` to list the exceptions responsible. Reordering or repeating entries alone cannot change the report.

A result of `.found []` points to the opening state. A `.cutoff` rules out differences through the inclusive limit. An `.unreachable` result rules them out at every depth for the listed actions. With coverage of every enabled action, `findWaiverChange_unreachable` extends this guarantee to all reachable state and transition reports. An `.invalidCertificate` result gives no guarantee.

See the example in {ref "assets-review-exceptions-across-game-states"}[Review exceptions across game states].

## Keep mounted assets in one theme
%%%
tag := "assets-keep-mounted-assets-in-one-theme"
%%%

A courier has two outfits. The river outfit pairs a blue scarf with a silver clasp. The autumn outfit pairs an amber scarf with a brass clasp. Checking each part against its own list of allowed values would also admit a blue scarf with a brass clasp.

Import `Gamelib.Presentation.Assembly.Variants`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.KeepMountedAssetsInOneTheme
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

private def checkResult1 : Bool :=
  checkOutfit blue "silver" == .matches [.river]
#guard checkResult1
private def checkResult2 : Bool :=
  checkOutfit amber "brass" == .matches [.autumn]
#guard checkResult2
#guard checkOutfit blue "brass" == .conflict [.scarf,.clasp]

def price (_ : Theme) : Detail → Nat
  | .coat => 0
  | .scarf => 5
  | .clasp => 2

def rankOutfits := (outfit blue "brass").preferVariants VisualRule.accepts
  [.river,.autumn] spec

private def checkResult3 : Bool :=
  rankOutfits [.coat] [.scarf,.clasp] price ==
    .matches [⟨.river,[(.clasp,[.atPath "body" ["neck","pin"]
      (.rejected "clasp" (.material "silver"))])],2⟩]
#guard checkResult3
private def checkResult4 : Bool :=
  rankOutfits [.coat,.clasp] [.scarf] price ==
    .matches [⟨.autumn,[(.scarf,[.atPath "body" ["neck"]
      (.rejected "scarf" (.color amber))])],5⟩]
#guard checkResult4
end AssetsExamples.KeepMountedAssetsInOneTheme
```

`Assembly.matchVariants` checks the assembly structure first. An invalid assembly returns `.invalid` even when the variant list is empty. With a valid assembly, an empty list of variants returns `.noVariants`. An empty list of requirements admits every supplied variant. Matches retain input order and duplicates.

`matchVariants_spec` proves that every returned variant satisfies all requirements and every qualifying variant appears. When no variant works, the conflict contains only requirements that are necessary for that particular conflict. Every proper sublist admits a variant. Another conflict may involve fewer requirements. In the example the coat drops out because both themes accept it.

Use `preferVariants` to separate required details from preferences. With only the coat required, the river outfit wins because replacing the clasp costs two points and recoloring the scarf costs five. Requiring the existing brass clasp leaves only autumn. The report names the missing amber color and the path to the scarf. It scores the existing assembly and leaves all assets unchanged.

`preferVariants_spec` proves that the result includes every eligible variant tied for the lowest cost, in input order. If required details conflict, the report isolates those details before scoring preferences. A zero price permits a mismatch and keeps it in the report. Put a detail in the required list to forbid a mismatch.

Each preference entry incurs its price once if any of its checks fail. Repeating the entry repeats the charge. `variantReport_cost` proves this accounting rule and `variantReport_issues` shows that the reported failures agree with a full audit of the preferred details.

## Keep a theme consistent across a replay
%%%
tag := "assets-keep-a-theme-consistent-across-a-replay"
%%%

A courier carries a lantern. Its glass changes color as scenes advance. Each theme allows two colors. Blue and amber share the coast theme, and amber and green share the forest theme. No single theme covers all three scenes. Only a wardrobe change permits switching themes.

Import `Gamelib.Presentation.Assembly.Variants`, `Gamelib.Verification.VariantCost`.

```lean
namespace AssetsExamples.KeepAThemeConsistentAcrossAReplay
open Gamelib

inductive Tint where
  | blue | amber | green
  deriving DecidableEq, Hashable
inductive Theme where
  | coast | forest | lake
  deriving DecidableEq, Hashable

abbrev Look := Visual String String Tint
abbrev Rule := VisualRule String String String Tint

def outfit (t : Tint) : Assembly String String Look :=
  [⟨⟨"courier","",⟨"body","cloth",.blue⟩⟩,[⟨"hand","lamp"⟩]⟩,
   ⟨⟨"lamp","",⟨"lantern","glass",t⟩⟩,[]⟩]

def colors : Theme → List Tint
  | .coast => [.blue,.amber]
  | .forest => [.amber,.green]
  | .lake => [.green,.blue]

def spec (theme : Theme) (_ : Unit) : MountSpec String String Rule :=
  ⟨"courier",["hand"],[.geometry "lantern",.palette (colors theme)],some []⟩

def next : Tint → Tint
  | .blue => .amber
  | .amber => .green
  | .green => .blue

def game : System Tint Bool Unit := ⟨.blue,fun t _ => some ⟨next t,[]⟩⟩

def plan : VariantPlan Tint Bool Unit Theme where
  available t := (outfit t).viableVariants VisualRule.accepts [.coast,.forest,.lake] spec [()]
  allows _ wardrobe _ before after := wardrobe || before == after

#guard plan.survivors game [false] == some [.coast]
#guard plan.survivors game [false,false] == some []
#guard plan.survivors game [false,true] == some [.forest,.lake]
#guard plan.findConflict game [false,true] 2 == .found [false,false]

def prices : VariantPlan.Pricing Tint Bool Unit Theme where
  visit t theme := if t == .blue && theme == .coast then 2 else 0
  change _ _ _ u v := if u == v then 0 else 3
  finish theme := theme == .forest

#guard (plan.minimize game prices [true,false]).map (fun r => (r.values,r.cost)) ==
  some ([.lake,.forest,.forest],3)
#guard plan.minimize game prices [false,true] == some ⟨.coast,[.coast,.forest],5⟩
#guard plan.minimize game prices [false,false] == none
end AssetsExamples.KeepAThemeConsistentAcrossAReplay
```

`Assembly.viableVariants` checks the assembly once and keeps matching themes in catalog order. Invalid assemblies yield no candidates. Use `matchVariants` for a structural diagnosis. The checks read declared asset properties.

`VariantPlan.survivors` returns `none` for a rejected recording. For a playable recording, `survivors_spec` proves that each returned variant ends at least one allowed sequence and that every possible ending appears. Once the list becomes empty, later changes cannot repair the earlier conflict.

`findConflict_sound` guarantees a shortest conflicting replay among the supplied actions when the result is `.found`. A cutoff excludes conflicts through the depth limit. An unreachable result covers all depths for those actions. An invalid certificate gives no guarantee. The search tracks both the game state and its surviving list. With a fixed catalog of distinct variants, one game state can have up to one search entry per subset.

## Choose the cheapest theme sequence
%%%
tag := "assets-choose-the-cheapest-theme-sequence"
%%%

In the {ref "assets-keep-a-theme-consistent-across-a-replay"}[courier example], the last scene requires forest. A wardrobe change on the first step lets the courier start with lake and pay only the change cost of three. Delaying the change forces the courier to wear coast in the blue scene, adding two.

Use `VariantPlan.minimize` for a known recording. `Pricing.visit` charges every state, including the initial state and repeated visits. `Pricing.change` charges every transition and can inspect the action and emitted events. `Pricing.finish` restricts the last variant. By default both charges are zero and every ending is allowed.

The search works backward, keeping one cheapest continuation per variant at each step. Catalog order breaks ties. `Selection.values` includes the initial variant. `minimize_spec` proves the returned choices satisfy the rules and have minimum total cost. `minimize_isSome` connects success to the possible endings. If the result is `none`, check `survivors` to distinguish rejected input, incompatible transitions and an excluded ending.

## Choose a theme before the next player input
%%%
tag := "assets-choose-a-theme-before-the-next-player-input"
%%%

A player can enter a snowfield or a forest. Each destination requires a matching cloak. If the cloak cannot change after the player chooses a route, every recorded route has a solution but no opening cloak works for both routes.

Import `Gamelib.Verification.VariantStrategy`.

```lean
namespace AssetsExamples.ChooseAThemeBeforeTheNextPlayerInput
open Gamelib

inductive Route where
  | snow | forest
  deriving DecidableEq, Hashable

def routes := [Route.snow,.forest]
def game : System (Option Route) Route Unit :=
  ⟨none,fun s a => if s.isSome then none else some ⟨some a,[]⟩⟩

def locked : VariantPlan (Option Route) Route Unit Route where
  available
    | none => routes
    | some route => [route]
  allows _ _ _ u v := u == v

#guard locked.findConflict game routes 2 == .unreachable
#guard locked.strategy game routes routes 1 == .impossible

-- Only the forest cloak can switch to the other appearance.
def reversible : VariantPlan (Option Route) Route Unit Route :=
  { locked with allows := fun _ _ _ u v => u == v || u == .forest }

def showCloaks (path : List Route) :=
  match reversible.strategy game routes routes 1 with
  | .ready safe => reversible.display game routes routes safe path
  | _ => none

#guard showCloaks [] == some [.forest]
#guard showCloaks [.snow] == some [.forest,.snow]
#guard showCloaks [.forest] == some [.forest,.forest]
end AssetsExamples.ChooseAThemeBeforeTheNextPlayerInput
```

Pass the player actions, the variant catalog and the exploration depth to `strategy`. The depth counts game actions after the opening choice. A ready table covers every playable sequence of the supplied actions, including longer paths than the exploration depth. An impossible result rules out a strategy using that catalog. A cutoff leaves the question open.

Reuse the same ready table for every input. `display_spec` verifies each choice against the state and transition rules. `display_prefix` proves that extending a recording keeps the earlier choices. To update one step at a time, use `(plan.online game actions catalog).reply` with the table. Start with state `none` and input `none`, then pass the returned state and `some action` for each move. See {ref "controls-choose-controls-during-live-play"}[live controls] for the underlying search.

## Budget for every player branch
%%%
tag := "assets-budget-for-every-player-branch"
%%%

The player chooses a snowfield or a forest after the opening scene. Starting with the matching cloak costs nothing. Changing to the snow cloak costs two, while changing to the forest cloak costs seven. Each known route admits a free choice. To cover both routes with one opening choice, start with the forest cloak and reserve two.

Import `Gamelib.Verification.VariantBudget`.

```lean
namespace AssetsExamples.BudgetForEveryPlayerBranch
open Gamelib

inductive Route where
  | snow | forest
  deriving DecidableEq, Hashable

def routes := [Route.snow,.forest]
def game : System (Option Route) Route Unit :=
  ⟨none,fun s a => if s.isSome then none else some ⟨some a,[]⟩⟩

def plan : VariantPlan (Option Route) Route Unit Route where
  available
    | none => routes
    | some route => [route]
  allows _ _ _ _ _ := true

def fees : VariantPlan.Pricing (Option Route) Route Unit Route where
  change _ _ _ u v := if u == v then 0 else if v == .snow then 2 else 7

#guard routes.all fun a => (plan.minimize game fees [a]).map (·.cost) == some 0
#guard plan.budgetStrategy game routes routes fees 1 1 == .impossible
def strategy := plan.budgetStrategy game routes routes fees 2 1
def showRoute (path : List Route) :=
  match strategy with
  | .ready safe => plan.budgetDisplay game routes routes fees 2 safe path
  | _ => none

#guard showRoute [] == some ⟨.forest,[],0⟩
#guard showRoute [.snow] == some ⟨.forest,[.snow],2⟩
#guard showRoute [.forest] == some ⟨.forest,[.forest],0⟩
end AssetsExamples.BudgetForEveryPlayerBranch
```

The last two arguments to `budgetStrategy` are the total budget and the exploration depth. A ready table covers all playable continuations within the supplied actions. A cutoff means the search needs more information. An impossible result rules out any such table for that budget. `affordable_mono` proves that a feasible budget stays feasible when increased.

The opening visit and every later visit count toward the total. A transition also incurs its change cost. The budget cannot disable player actions. A forced loop that charges on every visit eventually exhausts any finite budget. The search tracks the remaining balance, so a large budget can increase the number of states.

`Pricing.finish` applies when no listed action is playable. Stopping a recording midway leaves this check pending. `budgetDisplay_spec` proves that a ready table returns an allowed sequence with its exact accumulated cost within budget. The first safe reply in catalog order may cost more than the cheapest choice for a known route.

## Find the minimum live budget
%%%
tag := "assets-find-the-minimum-live-budget"
%%%

A player can keep entering rooms. Renting a costume costs one per entry. Buying it costs five at the start. The opening choice is permanent. A short search can verify that buying works before it can rule out renting at every lower budget.

Import `Gamelib.Verification.VariantBudget`.

```lean
namespace AssetsExamples.FindTheMinimumLiveBudget
open Gamelib

def rooms : System Bool Unit Unit := ⟨false,fun _ _ => some ⟨true,[]⟩⟩
def options := [false,true]
def styles : VariantPlan Bool Unit Unit Bool :=
  ⟨fun _ => options,fun _ _ _ before after => before == after⟩
def fees : VariantPlan.Pricing Bool Unit Unit Bool where
  visit entered buy :=
    if buy then (if entered then 0 else 5) else (if entered then 1 else 0)

def quote := styles.minimumBudget rooms [()] options fees
private def checkResult1 : Bool :=
  quote 1 10 matches .unresolved 2 (some (5,_))
#guard checkResult1
#guard quote 1 4 == .unresolved 2 none
#guard quote 4 4 == .overCap
private def checkResult2 : Bool :=
  quote 4 10 matches .minimum 5 _
#guard checkResult2
end AssetsExamples.FindTheMinimumLiveBudget
```

The last two arguments are exploration depth and inclusive budget cap. `minimumBudget_spec` gives these guarantees.

- `.minimum n table` returns a strategy at the least feasible budget. Every larger budget is feasible.
- `.overCap` rules out every budget through the cap.
- `.unresolved lower upper` rules out every budget below `lower`. The search at `lower` reached its depth limit. If `upper` contains an amount and a table, pass both to `budgetDisplay` for a verified strategy. Otherwise the cap itself was inconclusive.

The search uses binary probes. It checks the lower boundary first, then looks for a ready table if the boundary was inconclusive. The bounds need not be tight. They remain valid even if the search reaches its depth limit at scattered budgets.

## Revise a shared asset and check every required path
%%%
tag := "assets-revise-a-shared-asset-and-check-every-required-path"
%%%

Both sleeves use the same cuff asset. Recoloring the left cuff also changes the right cuff. The first edit fails because the right sleeve still requires blue. The second succeeds because both sleeves allow amber.

Import `Gamelib.Presentation.Revision`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.ReviseASharedAssetAndCheckEveryRequiredPath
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

private def checkResult1 : Bool :=
  match recolor blue with
    | .error errors => errors == [.atPath "coat" ["right"] (.rejected "cuff" (.color blue))]
    | _ => false
#guard checkResult1
private def checkResult2 : Bool :=
  match recolor amber with
    | .ok updated =>
      updated.resolve "coat" ["right"] == some ⟨"cuff","trim",⟨"band","silk",amber⟩⟩
    | _ => false
#guard checkResult2
#guard jacket.needs "coat" ["left"] (fun look => look.color == blue)

-- Give only the left sleeve of the new coat an amber cuff.
def asymmetric : List (MountSpec String String Detail) :=
  [⟨"sample",["left"],[.color amber,.material "silk"],none⟩,
   ⟨"sample",["right"],[.color blue],none⟩]

private def checkResult3 : Bool :=
  match jacket.forkAt VisualRule.accepts "coat" "sample" [("left","gold-cuff")]
      (fun look => {look with color := amber}) asymmetric with
    | .ok out =>
      out.resolve "sample" ["left"] == some ⟨"gold-cuff","trim",⟨"band","silk",amber⟩⟩ &&
      out.resolve "sample" ["right"] == jacket.resolve "coat" ["right"] &&
      out.resolve "coat" ["left"] == jacket.resolve "coat" ["left"]
    | .error _ => false
#guard checkResult3

def edits (right : RGB) : List (ContentEdit String String Look) :=
  [⟨⟨"coat",[]⟩,⟨"jacket","linen",blue⟩⟩,
   ⟨⟨"coat",["left"]⟩,⟨"band","silk",amber⟩⟩,
   ⟨⟨"coat",["right"]⟩,⟨"band","silk",right⟩⟩]

def required : List (MountSpec String String Detail) :=
  [⟨"coat",[],[.material "linen"],none⟩,⟨"coat",["right"],[.color amber],none⟩]

def fitting := jacket.prepareAudit
private def checkResult4 : Bool :=
  match fitting.reviseMany VisualRule.accepts (edits blue) required with
    | .error e => e == .conflict "cuff" ⟨"coat",["left"]⟩ ⟨"coat",["right"]⟩
    | _ => false
#guard checkResult4
def accepted := fitting.reviseMany VisualRule.accepts (edits amber) required
private def checkResult5 : Bool :=
  match accepted with
    | .ok preview =>
      (preview.index.resolve "coat" ["left"]).map (fun a => a.content.color) == some amber
    | _ => false
#guard checkResult5

def result := accepted.map Assembly.AuditPlan.materialize
private def checkResult6 : Bool :=
  match result with
    | .ok updated => updated.needs "coat" [] (fun look => look.material == "linen") &&
        updated.needs "coat" ["left"] (fun look => look.color == amber)
    | _ => false
#guard checkResult6

def original : List (MountSpec String String Detail) :=
  [⟨"coat",[],[.material "cloth"],none⟩,⟨"coat",["right"],[.color blue],none⟩]

private def checkResult7 : Bool :=
  match fitting.forkAt VisualRule.accepts "coat" "sample" [("left","gold-cuff")]
      (fun look => {look with color := amber}) asymmetric with
    | .error _ => false
    | .ok sample =>
      let undo := fitting.ids.map PartEdit.keep
      (sample.previewPatch VisualRule.accepts undo original).toOption.any
        (fun restored => restored.materialize == jacket)
#guard checkResult7

private def checkResult8 : Bool :=
  match accepted with
    | .ok preview =>
      let undo := preview.contentDiff fitting
      undo == [⟨⟨"coat",[]⟩,⟨"jacket","cloth",blue⟩⟩,⟨⟨"cuff",[]⟩,⟨"band","silk",blue⟩⟩] &&
        (preview.reviseMany VisualRule.accepts undo original).toOption.any
          (fun restored => restored.materialize == jacket)
    | _ => false
#guard checkResult8
end AssetsExamples.ReviseASharedAssetAndCheckEveryRequiredPath
```

`reviseAt` returns a new Lean assembly. It leaves the original assembly and external files unchanged. Pass every mount requirement that must hold after the edit. A missing target fails even with an empty requirement list. Structural errors take precedence over missing paths and rule failures. `reviseAt_iff` states the exact conditions for success.

Use `forkAt` when only one placement should change. The example keeps the original coat and appends a second coat with an amber left cuff. The right sleeve still points to the original blue cuff. Each route pair supplies a slot and a fresh child ID. For a nested path, supply one pair per step. An empty route copies and edits only the root.

The operation checks the source first, then follows the route and audits the combined catalog. Missing slots identify the original parent. Reused IDs fail the final audit. `forkAt_sound` proves that the new endpoint has the edited content and original intent. `forkAt_preserves` proves that every previously resolved path still returns the same asset. `forkAt_ids` gives the exact output order. The original parts come first, followed by the new root and one copy per route step.

`forkAt_shared` covers every query from the new root whose path is not a prefix of the selected route. This includes paths that turn away at a sibling slot and paths that continue below the edited part. They return the same asset as the original root, or the same missing result. A later edit by shared ID can still affect both coats. Ancestors on the route have fresh IDs because their links point to the new copies.

For deep paths, `fitting.forkAt` looks up each step in the source index. It builds a new plan for the combined catalog after the entire route resolves. `prepareAudit_forkAt` proves agreement with the direct operation, including failures.

To discard the sample immediately, keep the original IDs in order. `AuditPlan.forkAt_undo` proves that the resulting plan equals the original when it passes the restoration checks. This operation reads the current parts. If you later change a shared cuff, keeping its ID retains that change. Restore the saved plan to recover its earlier value.

For coordinated changes, `reviseMany` resolves all targets on the original assembly and checks the final combination. Each `ContentEdit` supplies a complete replacement payload. Both sleeve paths must specify the same value for the shared cuff. The example changes the jacket material and cuff color together.

To try several batches against one outfit, call `jacket.prepareAudit` once. Each `fitting.reviseMany` call reuses the part and slot tables and indexes the first edit for each asset ID. A successful preview is another audit plan. Use it for cumulative edits, or start from `fitting` for an independent variant. `prepareAudit_reviseMany` proves that a successful preview equals the plan prepared from the directly edited assembly.

Use `preview.materialize` to obtain the full assembly in its original order, including parts outside the checked paths. It applies the accumulated edits in one pass over the list. Bind the result once if you need it again. Materialization runs no checks, so a plan created with `mapContent` can still contain errors. `materialize_reviseMany` proves that mapping this operation over a batch result gives exactly the assembly or error returned by `jacket.reviseMany`.

An invalid structure takes priority. Next, the first unresolved path or conflicting replacement in input order stops the batch. A conflict identifies the asset ID, the first path and the path that disagrees. If the final audit fails, `.rejected` carries the mount errors. No error returns a partial assembly. `reviseMany_sound` proves all requested replacements and supplied requirements hold on success. `reviseMany_shared` covers other paths to the same ID.

`reviseMany_iff` characterizes success. The original assembly must be valid, each target must resolve, all edits to the same ID must agree and the final assembly must satisfy the supplied requirements. `Assembly.Applies` specifies the replacement for each ID and keeps untouched content unchanged.

`reviseMany_congr` proves that reordering or repeating edits and requirements preserves the successful result. On failure, the first diagnostic can change with the order. `reviseMany_idempotent` proves that applying the same successful batch to its output returns that output again. This holds for complete replacements. A function passed to `reviseAt` can change the result each time it runs.

Use `before.contentDiff after` to replay the changes and `after.contentDiff before` to undo them. The two sleeve edits share one cuff ID, so restoring the jacket takes only two replacements. Each replacement uses the asset ID as the root and an empty path. Check the restored version against its original requirements.

When both versions are audit plans, `preview.contentDiff fitting` uses their existing indexes. It visits IDs in the order stored by the source plan, without building either part list. `AuditPlan.reviseMany_undo` proves that undo returns the original plan when it passes the restoration checks.

For two large assembly lists, `before.contentDiffIndexed after` builds a hash table per list. Only IDs need a `Hashable` instance. Both indexed comparisons preserve the exact output of `Assembly.contentDiff`, even for malformed input. A repeated source ID can emit the same edit twice because each lookup uses the first matching part. Check `issues` before relying on unique IDs.

For a successful `reviseMany` batch, `reviseMany_replay` proves that replay produces the exact edited assembly. `reviseMany_undo` proves that undo restores the original assembly when it passes the supplied restoration checks. Between arbitrary assemblies, `contentDiff` compares only payloads for shared IDs. It ignores added or removed parts, intent, links and ordering. An empty difference alone cannot establish assembly equality.

Use `editContent` when you already know the ID, or `mapContent` to change several assets by ID in one pass. These operations skip validation. An unknown ID has no effect. `resolve_editContent` proves that all paths to the edited ID see the new content and other paths keep their previous results. `issues_mapContent` proves that content changes preserve structural diagnostics.

## Replace parts and rewire mounts
%%%
tag := "assets-replace-parts-and-rewire-mounts"
%%%

The courier keeps the same coat and badge, replaces a pouch with a lamp and moves the badge to a new slot. The new assembly lists the badge first.

Import `Gamelib.Presentation.Revision.Patch`.

```lean
namespace AssetsExamples.ReplacePartsAndRewireMounts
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

def source := before.prepareAudit
def patch := source.index.partDiff after
#guard patch == before.partDiff after
#guard patch == [.keep "badge",.relink "coat" mounts,.put (gear "lamp" [])]
#guard Assembly.payloadCount patch == 1
#guard (source.applyPatch hasId patch checks).toOption == some after
def originalChecks : List (MountSpec String String String) :=
  [⟨"coat",["belt"],["pouch"],none⟩,⟨"coat",["chest"],["badge"],none⟩]

private def checkResult1 : Bool :=
  match source.previewPatch hasId patch checks with
    | .error _ => false
    | .ok next =>
      let undo := next.index.partDiff before
      next.index.child "coat" "belt" == some "lamp" &&
        (next.previewPatch hasId undo originalChecks).toOption.any
          (fun restored => restored.materialize == before)
#guard checkResult1

def changedBadge : Assembly String String Unit :=
  [gear "coat" [],⟨⟨"badge","updated",()⟩,[]⟩]
def current := changedBadge.prepareAudit
#guard current.index.patchConflicts source.index patch == [.keep "badge"]
private def checkResult2 : Bool :=
  match current.applyPatchFrom hasId source.index patch checks with
    | .error (.stale [.keep "badge"]) => true
    | _ => false
#guard checkResult2

def detached : Assembly String String Unit := [gear "badge" [],gear "coat" []]
#guard (detached.prepareAudit.previewPatchFrom hasId source.index patch checks).toOption.any
  (fun next => next.materialize == after)
end AssetsExamples.ReplacePartsAndRewireMounts
```

Each entry produces one part in output order. `.keep` copies the source part by ID. `.relink` retains its asset and replaces the entire list of child links. `.put` supplies a complete part for a new ID or a changed asset, including a change of intent. Omitting the pouch removes it. An empty patch requests an empty assembly.

Use `applyPatch` on the original assembly. If the assembly has changed, pass the original as the base to `applyPatchFrom`. It reports all stale entries in patch order before running the usual checks. The changed badge conflicts because `.keep` reads the whole part. Detaching the badge succeeds because `.relink` replaces the coat’s links. The patch discards omitted parts, including any new parts added since the base.

For repeated layout changes, keep the original index for `Index.partDiff` and the current plan for `AuditPlan.applyPatchFrom`. The original index records what each patch entry used to read. The current plan supplies the parts to copy. Both `applyPatch` and `applyPatchFrom` return an assembly on success.

Use `previewPatch` or `previewPatchFrom` to keep editing the result. Each builds a fresh index for the changed links and IDs, audits it and returns the checked plan. In the example, the new belt slot resolves to the lamp. To restore the pouch and move the badge back, generate the reverse patch from the new index and check it against `originalChecks`. `AuditPlan.previewPatch_undo` proves that this restores the original plan when the original assembly passes those checks.

`index_partDiff`, `index_patchConflicts`, `prepareAudit_applyPatch` and `prepareAudit_applyPatchFrom` prove equality with the direct operations, including entry order and error details.

If the patch succeeded on the base, `applyPatchFrom_exact` proves that every successful replay produces exactly the same assembly. Replay wraps ordinary patch errors in `.failed`, including an invalid current assembly or a missing reference. The final audit checks duplicate IDs, occupied slots, missing children, cycles and every supplied mount requirement. Pass the original requirements when applying the reverse patch if restoration must meet them.

`applyPatch_partDiff` proves exact reconstruction when the source is valid and the target passes its audit. `partDiff_minimal` proves that no successful patch producing that target uses fewer `.put` entries. This counts complete parts, regardless of their byte sizes.

## Merge independent assembly changes
%%%
tag := "assets-merge-independent-assembly-changes"
%%%

Two designers start with the same courier. One dyes the coat blue and adds a belt pouch. The other attaches a badge at the collar. Pass the shared starting point first so the merge can tell an unchanged value from a replacement.

Import `Gamelib.Presentation.Merge`.

```lean
namespace AssetsExamples.MergeIndependentAssemblyChanges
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
private def checkResult1 : Bool :=
  match base.mergeChanges left [coat "red" []] colorIs checks with
    | .error (.conflicts [.content "coat"]) => true
    | _ => false
#guard checkResult1
end AssetsExamples.MergeIndependentAssemblyChanges
```

Use `mergeChanges` to preserve edits from both sides. Use {ref "assets-replace-parts-and-rewire-mounts"}[patch replay] to reproduce a specific target.

The merge checks the base, left and right assemblies for structural errors in that order. It compares intent, content and each slot independently on existing parts. Content counts as one value even when it contains several fields. Equal edits agree. Different edits to the same value conflict. Deleting an edited part or adding different parts under the same ID produces a `.part` conflict. The result lists all conflicts together.

For both part IDs and slots, the merge follows the right order if the left key list is unchanged. Otherwise it keeps the left order and appends right-only keys in right order. Deleted keys disappear. If one entire assembly is unchanged or both edits agree, `mergeChanges_agree` proves exact list equality for a valid base and an edited assembly that passes the audit.

Even independent edits can form a cycle or leave a link to a deleted part. The final audit returns `.rejected` for these errors or failed mount requirements. `mergeChanges_sound` proves that every successful result has valid links and meets all supplied requirements.

## Merge fields inside an asset
%%%
tag := "assets-merge-fields-inside-an-asset"
%%%

One artist changes the coat material while another changes its color. Pass `Visual.mergeFields?` to `mergeChangesWith` to keep both changes. The mount requirements check the combined appearance.

Import `Gamelib.Presentation.Merge`.

```lean
namespace AssetsExamples.MergeFieldsInsideAnAsset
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
private def checkResult1 : Bool :=
  match base.mergeChangesWith right (outfit "wool" "red")
      (fun _ => Visual.mergeFields?) VisualRule.accepts [] with
    | .error (.conflicts [.content "coat"]) => true
    | _ => false
#guard checkResult1
end AssetsExamples.MergeFieldsInsideAnAsset
```

The resolver receives the part ID followed by the base, left and right content. It runs only when both sides changed the content of an existing part differently. Return `some value` to use that value or `none` to report a content conflict. A resolver cannot override a slot conflict or skip the final audit. Choose requirements that capture any restrictions on the combined fields.

For a project record, use `Assembly.mergeField` once per independent value. Group fields that must change together. Here the atlas and frame index form one value because indices depend on the atlas.

Import `Gamelib.Presentation.Merge`.

```lean
namespace AssetsExamples.MergeFieldsInsideAnAsset2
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
end AssetsExamples.MergeFieldsInsideAnAsset2
```

`Visual.mergeFields?` compares geometry, material and color. {ref "audio-merge-clip-and-mix-edits"}[Audio.mergeFields?] compares clip, bus and gain. Each type’s `mergeFields_iff` theorem characterizes success by the three field results.

## Find the first input sequence that leaves a sword the wrong color
%%%
tag := "assets-find-appearance-issue"
%%%

A guard draws a steel sword and then charges it. Drawing moves the sword from the belt to the right hand. Charging should turn the blade blue. In this version the scene keeps the original gray blade.

Import `Gamelib.Verification.Mounts.Appearance`.

```lean
namespace AssetsExamples.MountAppearance
open Gamelib

def gray : RGB := ⟨150,150,150⟩
def blue : RGB := ⟨0,100,220⟩
def game : System Nat String Unit where
  initial := 0
  step phase input := match phase,input with
    | 0,"draw" => some ⟨1,[]⟩
    | 1,"charge" => some ⟨2,[]⟩
    | _,_ => none

def slot (phase : Nat) := if phase == 0 then "belt" else "right"
def sword (phase : Nat) : MountPath String String := ⟨"guard",[slot phase]⟩
def scene (phase : Nat) : Assembly String String (Visual String String RGB) :=
  [⟨⟨"guard","",⟨"body","cloth",gray⟩⟩,[⟨slot phase,"sword"⟩]⟩,
   ⟨⟨"sword","",⟨"blade","steel",gray⟩⟩,[]⟩]
def rules (phase : Nat) : List (VisualRule String String String RGB) :=
  [.id "sword",.material "steel",.color (if phase == 2 then blue else gray)]

def search := Assembly.findAppearanceIssue scene sword rules game ["draw","charge"]
#guard search 1 == .cutoff
#guard search 2 == .found ["draw","charge"] 2 (.rejected (sword 2) "sword" 2 (.color gray blue))
#guard (scene 0).firstAppearanceIssue? (sword 1) (rules 1) ==
  some (.broken (sword 1) (.missingSlot "guard" "right"))
end AssetsExamples.MountAppearance
```

{name Gamelib.Assembly.findAppearanceIssue}`Assembly.findAppearanceIssue` checks the opening state and searches through the inclusive input limit. At depth one, the search leaves the charge untested. At depth two, it returns a shortest failing sequence, the phase and the first failed rule. Rule 2 counts from zero. The {ref "assets-color-issues"}[channel edits] for that rule describe the change from gray to blue.

For a single state, use {name Gamelib.Assembly.firstAppearanceIssue?}`firstAppearanceIssue?`. Asking for the right hand before drawing gives a missing slot. The check follows the first matching path and stops at the first failure. Run {ref "assets-check-a-character-and-its-mounted-assets"}[the assembly audit] to catch duplicate slots and unrelated broken links.

## Check a carried item across game states
%%%
tag := "assets-check-a-carried-item-across-game-states"
%%%

The courier moves a lantern from one hand to the other. Either blue tint is valid in each pose. During a handoff, the lantern must keep its ID and color.

Import `Gamelib.Verification.Mounts.Replay`, `Gamelib.Verification.ReplayAudit.Changes`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.CheckACarriedItemAcrossGameStates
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

-- The destination pose uses the wrong geometry and a tint outside the palette.
def faulty : Plan := {carry blue with
  rules := fun right =>
    if right then [⟨"body",["right"],[.geometry "beacon",.palette [ice]],some []⟩]
    else (carry blue).rules false}

def palette : MountChangeIssue String String Rule VisualRelation → Option String
  | .after (.atPath _ _ (.rejected id (.palette _))) => some id
  | _ => none

#guard (faulty.replayAudit.filterMap palette).diagnose game [()] == none
def tints := faulty.fullAudit.filterEach palette
#guard tints.findIssue game [()] 1 == .found [()]
#guard tints.inspect game [()] == .failed 0 false () true [] ["lamp"]

-- Start in the faulty pose. The fault disappears and then returns.
def startRight := {game with initial := true}
#guard (ReplayAudit.regressions faulty.audit).findIssue startRight [()] 2 == .found [(),()]
#guard (ReplayAudit.regressions (carry ice).audit).findIssue game [()] 2 == .unreachable

abbrev Fault := MountIssue String String Rule

def identityOf : Fault → (String × Rule) ⊕ Fault
  | .atPath _ _ (.rejected id rule) => .inl (id,rule)
  | other => .inr other

def bothHands : Plan := {carry blue with
  rules := fun right => [⟨"body",[hand right],[.palette [ice]],none⟩]}

#guard (ReplayAudit.changes bothHands.audit).findIssue game [()] 1 == .found [()]
#guard (ReplayAudit.changesBy identityOf bothHands.audit).timeline game [(),()] == []
end AssetsExamples.CheckACarriedItemAcrossGameStates
```

`MountPlan.changes` receives the prior state, action and full result. For example, require a different color when the action emits a dye event. Each pair resolves its left path before the action and its right path after it. Both paths must exist even when the comparison list is empty.

Use `auditStep` for all issues on a supplied transition. It calls `Assembly.auditChange` to check both snapshots first. Issues carry `.before` or `.after` tags. When both snapshots pass, `.comparison` identifies the two paths and the failed relation. A supplied transition need not be playable.

`findIssue` checks the opening state at depth zero and searches accepted transitions in input order. `diagnose` returns the first issue on a path. Rejected inputs end the branch. A cutoff excludes issues through the limit. An invalid certificate gives no guarantee.

`findIssue_spec` and `findIssue_last` prove that a shortest failing path either starts with an invalid assembly or ends on the reported transition. If the action list covers every enabled input, `findIssue_unreachable` proves all reachable snapshots and transitions satisfy their rules. It uses `System.findInputIssue_unreachable` to cover accepted transitions. The checks use declared asset data.

In the faulty pose, the geometry error comes first. Filtering `replayAudit` sees only that error. {name Gamelib.MountPlan.fullAudit}`MountPlan.fullAudit` keeps the complete list at each observation, so the palette search finds the second error on the same handoff. {name Gamelib.MountPlan.fullAudit_head}`MountPlan.fullAudit_head` proves that taking the first error in each list recovers `replayAudit`.

The opening list uses `.before`. Each accepted step checks both poses again, so a persistent fault can appear in consecutive reports. Filtering snapshot errors cannot enable comparisons that `auditStep` skipped. Use {ref "verification-report-failures-after-the-first-error"}[a timeline] to inspect all matching observations.

Pass `faulty.audit` to {ref "verification-snapshot-regressions"}[a regression check] to find the return of a snapshot error. The full error includes the mount path. In `bothHands` the lantern violates the same palette rule in either hand. {name Gamelib.ReplayAudit.changesBy}`ReplayAudit.changesBy` uses `identityOf` to compare rejected assets by ID and rule. Other failures keep their full identity. A new occurrence still carries its original mount path. The ice tint passes both snapshots but violates a handoff rule. Use `fullAudit` for such comparisons.

## Detect duplicated or lost attachments
%%%
tag := "assets-detect-duplicated-or-lost-attachments"
%%%

A transfer can leave the same lantern in both hands. Comparing the old left hand with the new right hand alone would miss the duplicate. Use `attachmentLedger` to scan the entire outfit after each input. Use `ledger` to restrict the check to specific slots.

Import `Gamelib.Verification.Mounts.Ledger`.

```lean
namespace AssetsExamples.DetectDuplicatedOrLostAttachments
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

example : ((outfit.parts true).attachmentPaths "body").Nodup :=
  (outfit.parts true).attachmentPaths_nodup "body"

#guard (outfit.parts true).mountedItems
  [⟨"body",["left"]⟩,⟨"body",["left"]⟩,⟨"body",["right"]⟩] Asset.id == ["lamp","lamp"]
#guard lamps.items false == ["lamp"]
#guard lamps.items true == ["lamp","lamp"]
def checks := outfit.replayAudit.combine (lamps.audit ["lamp"])
#guard checks.findIssue game [()] 1 == .found [()]
#guard checks.diagnose game [()] == some (.inr (.count "lamp" 1 2))
#guard checks.findIssue {game with initial := true} [] 0 == .found []
end AssetsExamples.DetectDuplicatedOrLostAttachments
```

The left and right slots both hold a lamp. Listing the left slot twice still gives two lamps because `Assembly.mountedItems` counts each distinct path once. `Assembly.slots_nodup` proves that slot names are unique within each part of a valid assembly. `Assembly.attachmentPaths_nodup` proves that the walk never repeats a path, even when several slots share a child. Choose `Asset.id` to track IDs or a key such as `fun a => (a.id,a.content.color)` to track tinted variants. Supply {ref "economy-reconcile-item-counts-with-events"}[exchanges for events] that grant or remove items.

`Assembly.attachmentPaths` walks occupied slots in depth-first declaration order and excludes the root. If a bag contains another lamp, the check counts it even when the design never names the pocket. Returning `none` for the bag skips its own count and still visits its contents. Shared subtrees contribute once per placement, so a small catalog can produce many paths.

The walk stops at the number of parts, which bounds the depth of an acyclic assembly. A missing root or any structural issue yields an empty list. Require the root with a mount rule at `[]` if its absence should fail the check. For a fixed list of paths, use `outfit.ledger (fun _ => hands) Asset.id (fun _ => [])` and include optional slots even when empty.

The {ref "verification-search-several-checks-in-one-pass"}[combined audit] checks the mount plan first, then compares counts with the declared starting list and the event history. A broken link or missing required item gives `.inl`. A count mismatch or unpaid cost gives `.inr`. If both fail at the same step, the mount error takes priority.

After an exhaustive check with complete input coverage, apply `ReplayAudit.combine_valid` to separate the results. `MountPlan.replayAudit_valid` covers each reachable assembly and transition. `Ledger.balance_of_valid` relates the declared opening inventory to the final counts of every successful replay.

## Check inventory across several characters
%%%
tag := "assets-check-inventory-across-several-characters"
%%%

A courier hands a lamp to a guide. The handoff changes the holder and preserves the party total. The design requires both characters to remain present, even when neither holds a lamp.

Import `Gamelib.Verification.Mounts.Ledger`.

```lean
namespace AssetsExamples.CheckInventoryAcrossSeveralCharacters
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

#guard (team.parts false).attachmentPathsFor ["guide","courier","guide"] ==
  [("guide",[]), ("courier",[⟨"courier",["hand"]⟩]), ("guide",[])]
#guard (checkTeam team).findIssue handoff [()] 2 == .unreachable

def missing : MountPlan Bool Unit Unit String String Unit Unit Unit :=
  {team with parts := fun s => if s then (team.parts s).drop 1 else team.parts s}

#guard (checkTeam missing).diagnose handoff [()] ==
  some (.inl (.after (.atPath "courier" [] (.missingPart "courier"))))
end AssetsExamples.CheckInventoryAcrossSeveralCharacters
```

Use `attachmentAudit` to require each listed root, check the original mount rules and reconcile the pooled inventory. The missing courier has empty hands, so the inventory alone would still balance. For one required owner, pass `fun _ => ["courier"]`.

Use `Assembly.attachmentPathsFor` to inspect several owners together. It checks the assembly once for a nonempty list and preserves the order and repetitions of the supplied IDs. An invalid assembly gives every owner an empty path list. A missing owner also has no paths, so use the audit to check presence.

Choose the owner list from the design for each state. Deriving it from the parts you inspect can hide a missing character. An empty list requires no owners. The three inventory audits count repeated IDs once. Distinct roots count as separate instances, so listing both a character and their backpack counts the backpack contents twice. Use path rules to require a particular holder.

`MountPlan.attachmentAudit_valid`, `MountPlan.ownerAudit_valid` and `MountPlan.placementAudit_valid` separate the mount rules, owner presence and inventory checks. Each takes the plan, owner list function, game, item selector, exchange function and opening stock in that order.

Use `MountPlan.attachment_balance_of_valid` when you have a proof that the pooled audit holds. For every successful replay, each required owner remains present at the end and the final counts match the opening stock adjusted by events. Use `MountPlan.attachment_balance` for the same guarantee after an exhaustive search covering all enabled inputs.

For many item kinds, `attachmentAuditIndexed` requires `Hashable` on the item key. For many owner and item pairs, `ownerAuditIndexed` also requires `Hashable` on owner IDs. Use `MountPlan.attachmentAuditIndexed_eq` or `MountPlan.ownerAuditIndexed_eq` to apply the corresponding balance theorem.

Use `team.ownerAudit owners select entries opening` when the event stream specifies who should receive each item. Supply owner and item pairs in `opening` and record each handoff with {ref "economy-verify-the-sender-and-recipient"}[`Exchange.transfer`]. A silent handoff then fails even if the party total stays constant. `MountPlan.owner_balance` relates the ordered events to each owner's final holdings for every successful replay of a valid audit. Moving an item between slots on the same character leaves their count unchanged. Use a {ref "assets-check-the-destination-slot-of-a-move"}[placement audit] to verify the recorded slot.

## Check the destination slot of a move
%%%
tag := "assets-check-the-destination-slot-of-a-move"
%%%

A courier puts a lamp in a bag. The event names the front pocket. The courier still owns the lamp if it lands in the back pocket, so check the full path.

Import `Gamelib.Verification.Mounts.Ledger`.

```lean
namespace AssetsExamples.CheckTheDestinationSlotOfAMove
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

def owners (_ : Bool) := ["courier"]
def lamps (a : Asset String Unit) := if a.id == "lamp" then some a.id else none
def moves (_ : Unit) : List (Exchange (Place × String)) :=
  [.transfer hand (pocket "front") "lamp" 1]

def checkMove (destination : String) :=
  (outfit destination).placementAuditIndexed owners lamps moves [(hand,"lamp")]

example (destination : String) :
    checkMove destination =
      (outfit destination).placementAudit owners lamps moves [(hand,"lamp")] := by
  rw [checkMove, MountPlan.placementAuditIndexed_eq]

#guard (checkMove "front").findIssue stow [()] 2 == .unreachable
#guard (checkMove "back").findIssue stow [()] 1 == .found [()]
#guard (checkMove "back").diagnose stow [()] ==
  some (.inr (.count (pocket "back","lamp") 0 1))
end AssetsExamples.CheckTheDestinationSlotOfAMove
```

`placementLedger` tracks each selected item by root and slot sequence. `placementAudit` also checks required owners and mount rules. For exchanges that include grants or costs, record the changed path of each selected item. For pure moves, {ref "assets-move-a-container-with-its-contents"}[move the whole container]. The ledger checks the final positions after each accepted input. It checks affordability at each exchange within the input. Use separate inputs if intermediate placements must satisfy mount rules.

For many distinct placements, `placementAuditIndexed` uses hash maps to reconcile counts. It hashes the owner, every slot in the path and the item. It still walks the assembly and checks mount rules first. The example rewrites the indexed audit to use the same proofs as `placementAudit`.

`MountPlan.placement_stock` gives the exact count at a path. A listed owner's nonempty path contributes one when it resolves to the selected item in a valid assembly, within the assembly depth bound. Other paths contribute zero. For a valid audit, `MountPlan.placement_balance` proves that the opening placements and ordered exchanges reproduce the final counts on every successful replay.

## Move a container with its contents
%%%
tag := "assets-move-a-container-with-its-contents"
%%%

Ada hands Bo a pack containing a lamp. Record one move for the pack. The lamp must arrive in the same pocket, even when both characters still have the expected number of bags.

Import `Gamelib.Verification.Relocation.Audit`.

```lean
namespace AssetsExamples.MoveAContainerWithItsContents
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
end AssetsExamples.MoveAContainerWithItsContents
```

`relocationAudit` checks the listed roots and mount rules first. It reads the starting placements from the model. Use opening mount rules to require specific contents. Choose `Asset.id` to detect substitutions or include appearance properties in the key to check those too. The check covers all attachments under a fixed set of owners.

Each move replaces the source path prefix and preserves the remaining slots. The next move sees the updated paths. Moving to the same slot requires an existing source. Moving a root, moving into a descendant, using a missing parent or filling an occupied slot fails at the zero-based move index within the input. Inventory errors compare the predicted placements with the observed ones after the input. Mount rules apply at input boundaries.

Use `Relocation.check` directly on complete placement lists with one entry per occupied path. `Relocation.check_iff` proves that success requires the same placements and multiplicities in any order. `MountPlan.relocation_preserves_items` proves that a valid audit preserves the initial item counts in every reachable state. Use {ref "assets-mix-moves-with-grants-and-consumption"}[ordered edits] to add grants or consumption to a container move.

## Mix moves with grants and consumption
%%%
tag := "assets-mix-moves-with-grants-and-consumption"
%%%

Ada gives Bo a pack. Bo uses the lamp inside and receives a map in the same pocket. The game records three edits in order. The pack move carries the lamp to Bo's pocket.

Import `Gamelib.Verification.Relocation.Placement`.

```lean
namespace AssetsExamples.MixMovesWithGrantsAndConsumption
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
def blocked := PlacementEdit.check ["ada","bo"] before after [give,.grant pocket "map"]
def mismatch := PlacementEdit.check ["ada","bo"] before [] edits

#guard blocked.map (·.index?) == some (some 1)
#guard mismatch.map (·.index?) == some none
end AssetsExamples.MixMovesWithGrantsAndConsumption
```

The grant fails at index 1 because the lamp still occupies the pocket. In `mismatch` all three edits succeed, but the empty snapshot omits the pack and map. Mapping `index?` over the result preserves the difference between success (`none`), a failed edit (`some (some i)`) and a final snapshot mismatch (`some none`).

Import `Gamelib.Verification.Relocation.Diagnostics` for `PlacementEdit.check_index_iff` and `PlacementEdit.run_error`. For a run starting at index `base`, a failure at offset `n` carries index `base + n`. Every prefix of length at most `n` succeeds and the prefix of length `n + 1` reproduces the error. The same results hold for `Relocation` and `RosterEdit`.

Import `Gamelib.Verification.Relocation.Audit` and use `plan.editAudit roots Asset.id editsForSignal` to check all accepted inputs. Return an ordered list of edits for each signal. The audit reads the initial placements from the model and checks mount rules at input boundaries. It requires a fixed roster and includes every attachment under each listed root. For direct calls to `PlacementEdit.check`, supply complete snapshots with one item per occupied path.

Grant a container before granting its contents. Move or consume its children before consuming the container. A consumption must name the current item at the specified path. The first invalid edit reports its zero-based index within the input. After all edits, the check compares predicted and observed paths and item keys in any order.

`PlacementEdit.run_moves` proves that a sequence of moves behaves like `Relocation.run`. For every successful replay under a valid audit, `MountPlan.edit_balance` proves that each item's final count plus consumption equals its starting count plus grants.

## Check joins and departures during a handoff
%%%
tag := "assets-check-joins-and-departures-during-a-handoff"
%%%

Bo joins before Ada hands over a pack. Ada can leave once the transfer succeeds. Both the pack and its contents must appear under Bo's hand.

Import `Gamelib.Verification.Relocation.Audit`.

```lean
namespace AssetsExamples.CheckJoinsAndDeparturesDuringAHandoff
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
end AssetsExamples.CheckJoinsAndDeparturesDuringAHandoff
```

`rosterAudit` reads the initial roster and placements from the model. Supply the active owner IDs for each state. Order and duplicate IDs in this list do not affect membership. Each listed owner must exist in the assembly. Parts outside the roster can remain in the catalog.

The individual `.join` and `.leave` edits require empty hands. Use a {ref "assets-bring-equipment-into-and-out-of-the-party"}[loadout] to record an equipped arrival or departure in one event. Before departure, transfer or consume all attachments. Repeated joins and departures of absent owners fail at the offending edit. The index starts at zero for each input and includes equipment edits. The final roster must agree with the recorded changes even if nobody carries anything.

`RosterEdit.check_iff` characterizes agreement of both the roster and the complete placement list. For each successful replay under a valid audit, `MountPlan.roster_members` accounts for joins and departures per owner. `MountPlan.roster_balance` accounts for grants and consumption per item across changes of ownership.

## Bring equipment into and out of the party
%%%
tag := "assets-bring-equipment-into-and-out-of-the-party"
%%%

A recruit arrives with a pack and a lamp. List the lamp first if that matches the design sheet. Both paths are relative to the recruit.

Import `Gamelib.Verification.Relocation.Loadout`.

```lean
namespace AssetsExamples.BringEquipmentIntoAndOutOfTheParty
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
end AssetsExamples.BringEquipmentIntoAndOutOfTheParty
```

Import `Gamelib.Verification.Relocation.Audit` to pass `edits` to `plan.rosterAudit owners Asset.id edits`. Use the expected equipment for each event. If a recruit gives away the lamp before leaving, remove it from the departure list.

`joinWith` joins the owner and grants items in increasing path depth. `leaveWith` consumes items in reverse order and then removes the owner. Both keep duplicate entries so the check can report a repeated path. An empty list describes an unequipped owner. An empty path names the owner and fails as an item location. Diagnostic indices count the expanded edits from zero.

The item balance counts arriving equipment as grants and departing equipment as consumption. `RosterEdit.run_joinWith` and `RosterEdit.run_leaveWith` account for the exact changes to the placement list. `RosterEdit.leaveWith_exact` proves that a successful departure lists every item the owner carried at departure, including repeated item keys at distinct paths.

## Require a matching asset in either hand
%%%
tag := "assets-require-a-matching-asset-in-either-hand"
%%%

Exactly one hand must hold a blue brass lantern. A blue bag in one hand and an amber lantern in the other fail the rule.

Import `Gamelib.Presentation.Assembly.Quotas`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.RequireAMatchingAssetInEitherHand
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
private def checkResult1 : Bool :=
  match (courier "bag" "warm").explainQuota VisualRule.accepts oneLamp with
    | .ok report =>
      report.shortage == 1 && report.misses == [
        .atPath "body" ["left"] (.rejected "bag" (.geometry "lantern")),
        .atPath "body" ["left"] (.rejected "bag" (.material "brass")),
        .atPath "body" ["right"] (.rejected "warm" (.color blue))]
    | .error _ => false
#guard checkResult1
#guard (courier "cool" "cool").mountCount VisualRule.accepts oneLamp == 2
#guard (courier "cool" "cool").mountCount VisualRule.accepts {oneLamp with unit := .asset} == 1

def family (id : String) := if id == "warm" || id == "cool" then "lantern" else id
def oneFamily : MountQuota String String RuleForPart :=
  {oneLamp with unit := MountUnit.asset, rules := [.geometry "lantern"]}
def loadout := courier "warm" "cool"
#guard loadout.mountCount VisualRule.accepts oneFamily == 2
#guard loadout.auditQuotasBy VisualRule.accepts family [oneFamily] == []
#guard (loadout.explainQuotaBy VisualRule.accepts family oneFamily).toOption.any fun report =>
  report.actual == 1 && report.hits.length == 2
end AssetsExamples.RequireAMatchingAssetInEitherHand
```

`MountQuota` counts distinct candidate paths by default. Set `unit := .asset` to count distinct asset IDs across those paths. Repeating a path never increases the count. Both bounds are inclusive. An empty rule list counts every resolved candidate. A missing path contributes zero. Use `Assembly.audit` as well when a particular path must exist.

`auditQuotas` reports structural errors first and skips counting on invalid assemblies. Each failed quota reports its zero-based index, actual count and all matching path and ID pairs. Several paths can identify the same asset even when it counts once. `matchingMounts` and `mountCount` skip structural validation.

The warm and cool lanterns have different IDs but belong to one family. Pass the same key function after the rule predicate in `mountCountBy`, `auditQuotasBy` and `explainQuotaBy`. The key changes only the distinct asset count. Both paths and their original IDs remain in the report.

Use `explainQuota` to inspect a single quota. The left hand holds a bag with the wrong shape and material. The right hand holds a lantern with the wrong color. Recoloring that lantern would meet the quota.

The report gives the actual count, shortage below the minimum, excess above the maximum and matching paths with asset IDs. Its `misses` list shows the first missing part or slot on each unresolved path and every failed rule on resolved paths. A passing quota can still have misses. Structural errors return `.error` with the assembly issues.

`explainQuota_spec` proves that the hits and count agree with the quota checks and that the misses agree with auditing every distinct candidate individually. `explainQuota_ok_iff` proves that the quota passes exactly when shortage and excess are both zero.

`auditQuotas_iff` characterizes an empty report. `mem_matchingMounts` and `mountCount_pos` prove that each match resolves to one asset that meets every rule.

## Check details under every matching mount
%%%
tag := "assets-check-details-under-every-matching-mount"
%%%

The courier can carry a lantern in either hand. Require exactly one lantern, a brass frame and a blue glass pane. The bag in the other hand needs no pane.

Import `Gamelib.Presentation.Assembly.Quotas`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.CheckDetailsUnderEveryMatchingMount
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
end AssetsExamples.CheckDetailsUnderEveryMatchingMount
```

Use `quota.rules` to select the parts to count. Put properties that every selected part must have in `each`. This separation lets a lantern with the wrong frame count as a lantern and produce a material error. A detail with path `[]` checks the selected part itself. Longer paths start there. To make lanterns optional, set the minimum count to zero.

`auditGroups` checks the assembly structure first. On a valid assembly, each group reports its count failure, if any, followed by all detail failures. The report keeps the zero-based group index, original path, selected ID and relative path. Repeated paths count once. With `unit := .asset`, a shared lantern counts once but each distinct hand still receives its own detail checks.

`auditGroups_iff` characterizes an empty report. `auditGroups_resolves` proves that every required detail resolves under the selected asset and satisfies all its rules.

## Compare mounted assets
%%%
tag := "assets-compare-mounted-assets"
%%%

Three costume badges must use distinct asset IDs and the same enamel color. The designer can change the color without editing the rule. A shared asset fails the ID check even when the slots differ.

Import `Gamelib.Presentation.Assembly.Pairs`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.CompareMountedAssets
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
end AssetsExamples.CompareMountedAssets
```

Use one `MountPair` to compare two paths, even across different roots in the same assembly. Both paths must resolve. Each failed comparison includes both paths, both resolved IDs and the rule. Structural errors take precedence. Use `VisualRelation.same` or `VisualRelation.different` with `.id`, `.geometry`, `.material` or `.color`. For other relations, supply a function that takes a rule and two assets in left-to-right order.

`auditPairs_iff` proves that an empty report requires a valid structure and all comparisons to hold. `MountPair.allPairs` compares each earlier position with each later one, including repeated paths. The theorem `auditPairs_allPairs_iff` connects this check to Lean's `List.Pairwise`. An empty or singleton list generates no pairs. Use `Assembly.audit` to require individual paths regardless of group size.

# Layer a landing over a walk cycle
%%%
tag := "assets-layer-a-landing-over-a-walk-cycle"
%%%

Keep the walk cycle running while a landing lowers the hips. A jump at tick 3 cancels the landing. The arm continues to follow the walk throughout.

Import `Gamelib.Presentation.Animation`.

```lean
namespace AssetsExamples.LayerALandingOverAWalkCycle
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
end AssetsExamples.LayerALandingOverAWalkCycle
```

At tick 2 the walk sets the hips to 12 and the arm to 20. The landing adds −3 to the hips. The mask excludes its arm offset of 5. At tick 3 the cut removes the landing immediately. The walk reaches its last key and wraps at tick 4.

`Animation.prepare` accepts exactly the clips that pass `Animation.fits` for their actual frame count. Use strictly increasing local key times starting at zero and ending before the duration. Preparation returns `none` for malformed clips. `Clip.sample` accepts a local tick within the clip. It preserves every key and holds the final pose until the end. Choose `.linear` for scalar interpolation or `.hold` for stepped changes. A loop jumps back to the first key without interpolating across the seam.

`poseAt` applies layers in list order. An override moves the current value toward the key value. An additive layer adds an offset. Both scale the change by the layer weight times its scheduled fade gain. Each mask selects channels independently. Choose a consistent unit per channel.

For repeated playback, call `prepareLayers` once and reuse `playback.poseAt` with the current base pose and global tick. Each layer stores an array of keys. Binary search locates its active segment even when ticks arrive out of order. The playback evaluates the segment and fade once per active layer for each pose. Bind the returned `Pose` before reading several channels. Call it as a function or pass `p.read` where a channel function is required. `prepareLayers_poseAt` proves equality with `poseAt` for every channel. Rebuild the playback when the layer list or its settings change.

The slot and optional cut use global ticks with exclusive ends. A one-shot also ends when the clip runs out. A loop repeats inside its slot. The fade spans the scheduled slot and keeps its timing when a cut interrupts playback. `Layer.before_cut` proves that setting a future cut preserves earlier poses. `poseAt_masked` proves that a stack leaves any channel excluded by every mask unchanged.

## Emit footsteps across playback updates
%%%
tag := "assets-emit-footsteps-across-playback-updates"
%%%

Use local markers for sounds or effects tied to a clip. The walk below repeats every four ticks starting at global tick 10. An update from tick 11 to tick 17 crosses a loop boundary. A cut at tick 16 cancels the second right step.

Import `Gamelib.Presentation.Markers.Layer`.

```lean
namespace AssetsExamples.EmitFootstepsAcrossPlaybackUpdates
open Gamelib Gamelib.Animation

def walk : Animation Nat (Unit → Rat) := ⟨[⟨0,fun _ => 0⟩,⟨2,fun _ => 1⟩]⟩

def steps : Option (Timeline Nat String) := do
  let clip ← walk.prepare 4
  let markers ← (clip.markers [⟨2,"right"⟩,⟨0,"left"⟩,⟨2,"dust"⟩]).toOption
  let layer : Layer Unit := {
    clip, slot := ⟨10,30,by decide⟩, looping := true, mode := .override, cut := some 16 }
  guard (layer.eventCount markers 10 17 == 4)
  return layer.events markers 10 11 ++ layer.events markers 11 17

#guard steps == some [⟨10,"left"⟩,⟨12,"right"⟩,⟨12,"dust"⟩,⟨14,"left"⟩]
end AssetsExamples.EmitFootstepsAcrossPlaybackUpdates
```

`Clip.markers` accepts local ticks from zero up to the exclusive clip duration. Markers can fall between pose keys. On failure the error contains every invalid entry in input order. Prepare the markers once and reuse them with the layer. The example converts the error to `none` for brevity.

`Layer.events markers start stop` includes the start tick and excludes the stop tick. Equal or reversed endpoints yield an empty list. Pass the same endpoint twice while paused. To resume, use the previous stop as the next start. `events_append` proves that adjacent updates give the same list as a single update. The function calculates the first relevant repetition by division and sorts emitted events by global tick. Ties preserve declaration order, including duplicates.

`Layer.markerCount` counts visits to one local tick. `Layer.eventCount` sums those counts over the marker list without building a timeline. The two entries at tick 2 each contribute one event. `Layer.events_length` proves that the total equals the length of the emitted list. `Layer.eventCount_add` lets you split the count at any tick in the interval, including either endpoint.

The slot, loop setting, clip duration and cut determine which ticks play. `events_at` relates every returned tick to `localTick`. Masks, fades and zero pose weight leave markers active.

## Seek an event or read a slice of a looping clip
%%%
tag := "assets-seek-emission"
%%%

Each four-tick cycle emits a step and a puff of dust at the same tick. Use `eventAt?` to jump to one event or `eventSlice` to read several without building the preceding timeline.

Import `Gamelib.Presentation.Markers.Seek`.

```lean
namespace AssetsExamples.Emission
open Gamelib Gamelib.Animation

def cycles : Nat := 10^12

def checkSlice : Bool := Id.run do
  let walk : Animation Nat (Unit → Rat) := ⟨[⟨0,fun _ => 0⟩]⟩
  let some clip := walk.prepare 4 | return false
  let .ok cues := clip.markers [⟨2,"step"⟩,⟨2,"dust"⟩] | return false
  let layer : Layer Unit := {
    clip, slot := ⟨0,4*cycles,by decide⟩, looping := true, mode := .override }
  let seek := layer.eventAt? cues 0 (4*cycles)
  let slice := layer.eventSlice cues 0 (4*cycles)
  return seek (2*cycles-1) == some ⟨4*cycles-2,"dust"⟩ &&
    seek (2*cycles) == none &&
    slice 1 2 == [⟨2,"dust"⟩,⟨6,"step"⟩] &&
    slice (2*cycles-1) 3 == [⟨4*cycles-2,"dust"⟩]

#guard checkSlice
end AssetsExamples.Emission
```

Count events from zero within the window, including the start tick and excluding the stop tick. With `slice 1 2`, skip the first step and read its dust cue followed by the next cycle’s step. Ask for three events from the final dust cue and you get just that cue.

`Layer.eventAt?_eq` proves that seeking agrees with indexing `Layer.events`. By `Layer.eventSlice_eq`, a slice gives the same result as applying `drop offset` and then `take limit` to that list. Both operations preserve declaration order at a shared tick.

## Repeat markers after an intro
%%%
tag := "assets-repeat-markers-after-an-intro"
%%%

The opening cue plays once. The rhythm repeats ticks 2 through 4, so the two markers at tick 2 return together at ticks 5 and 8. A marker at the exclusive stop never plays.

Import `Gamelib.Presentation.Markers.Loop`.

```lean
namespace AssetsExamples.RepeatMarkersAfterAnIntro
open Gamelib

def rhythm : Window := ⟨2,5,by decide⟩
def cues : Timeline Nat String :=
  [⟨4,"clap"⟩,⟨2,"beat"⟩,⟨0,"opening"⟩,⟨5,"outro"⟩,⟨2,"flash"⟩]

#guard rhythm.loopEvents cues 0 5 ==
  [⟨0,"opening"⟩,⟨2,"beat"⟩,⟨2,"flash"⟩,⟨4,"clap"⟩]
#guard rhythm.loopEvents cues 5 9 ==
  [⟨5,"beat"⟩,⟨5,"flash"⟩,⟨7,"clap"⟩,⟨8,"beat"⟩,⟨8,"flash"⟩]

#guard rhythm.loopCount 2 5 9 == 2
#guard rhythm.loopEventCount cues 5 9 == 5
#guard rhythm.loopCount 0 0 9 == 1
#guard rhythm.loopCount 5 0 9 == 0
end AssetsExamples.RepeatMarkersAfterAnIntro
```

Pass elapsed local ticks to `Window.loopEvents`. Wrapping the query endpoints with `loopTick` would discard the number of repeats. The query includes its start and excludes its stop. Empty and reversed ranges return no events. The reader skips earlier repetitions by division and keeps declaration order for ties, including duplicates.

Use `rhythm.loopCount k a b` to count visits to local tick `k` in `[a,b)` without building a timeline. The clip visits tick 2 twice in `[5,9)`. Both the beat and flash fire on each visit. The clap fires once, so `rhythm.loopEventCount cues 5 9` gives five events. `loopEventCount_eq` proves that this count equals the event list length. `loopEventCount_add` proves that counts add across adjacent updates, even across the end of the intro.

`loopEvents_at` proves that the events at each elapsed tick match the markers at its {ref "audio-play-an-intro-once"}[clip position]. `loopEvents_append` proves that splitting a query preserves the complete event list. Pass `rhythm.loopEvents cues` to `PlaybackRate.events` or `PlaybackClock.events` to account for speed changes and pauses.

## Change playback speed
%%%
tag := "assets-change-playback-speed"
%%%

At 1.5× speed, playback tick 2 reaches source tick 3. The pose skips tick 2, but the step at tick 2 still plays before the dust effect at tick 3.

Import `Gamelib.Presentation.Markers.Layer`, `Gamelib.Time.PlaybackRate`.

```lean
namespace AssetsExamples.ChangePlaybackSpeed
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
end AssetsExamples.ChangePlaybackSpeed
```

Pass `rate.sourceAt t` to `Playback.poseAt` and keep slots, cuts and fades in source ticks. Use absolute playback ticks from zero so fractional progress carries across updates. For runtime input, `PlaybackRate.ofTicks?` rejects a zero numerator or denominator. Pause by holding the playback clock still.

`rate.events` takes a half-open playback interval and queries only the corresponding source interval. It also accepts `MarkerTrack.events tracks`. A marker fires on the first tick that reaches or passes it, even if the pose has already left the slot. Holding a pose for several ticks never repeats its markers. `due_le_iff` proves the timing rule. `events_append` and `events_ordered` preserve the source reader’s guarantees about splitting updates and event order.

## Switch speeds during playback
%%%
tag := "assets-switch-speeds-during-playback"
%%%

Start at half speed. At playback tick 1 the clip has advanced half a source tick. Switching to 1.5× carries that half tick forward, so the next update reaches source tick 2 and delivers both markers.

Import `Gamelib.Time.PlaybackRate`.

```lean
namespace AssetsExamples.SwitchSpeedsDuringPlayback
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
end AssetsExamples.SwitchSpeedsDuringPlayback
```

`clock.change b rate` keeps the old schedule through tick `b` and replaces all later speed changes. Apply changes in time order to keep each segment. A second change at the same tick replaces the first. The clock stores the exact rational position at each switch. Looking up earlier ticks can traverse later changes, without scanning the intervening ticks.

Use `clock.events (layer.events markers)` or `clock.events (MarkerTrack.events tracks)` with the same playback windows as before. For a window ending at or before `b + 1`, `PlaybackClock.events_before` proves that the switch leaves the event list unchanged. Supply `Layer.events_inside` or `MarkerTrack.events_inside` to establish that the reader respects its window.

## Pause selected tracks on a shared timeline
%%%
tag := "assets-pause-selected-tracks-on-a-shared-timeline"
%%%

Use `PausePlan` to hold a character pose while the music and interface keep running. The two pauses below overlap. Together they stop five steps, from wall tick 1 through the step ending at tick 6.

Import `Gamelib.Time.PausePlan`.

```lean
namespace AssetsExamples.PauseSelectedTracksOnASharedTimeline
open Gamelib

def pauses := PausePlan.prepare [⟨3,6,by decide⟩,⟨1,4,by decide⟩]
def slow : PlaybackRate := .mk 1 2
def character := pauses.apply (slow.clock.change 2 (.mk 3 2))

#guard (List.range 9).map pauses.elapsed == [0,1,1,1,1,1,1,2,3]
#guard character.position 6 == 1/2
#guard character.due 1 == 7
#guard character.position 8 == 5/2
end AssetsExamples.PauseSelectedTracksOnASharedTimeline
```

A window `[a,b)` blocks each step from `t` to `t+1` for `a ≤ t < b`. Markers due at `a` still fire. The pose stays fixed through `b`, so the next marker can fire at `b+1` at the earliest. `PausePlan.events_hold` proves that the event window `[a+1,b+1)` is empty whenever the pauses cover every step.

Prepare the windows once in any order. Overlaps and duplicates count once. Apply the plan to each affected clock after scheduling its speed changes in playback ticks. Read poses and events from the resulting clock in wall ticks. In the example the switch at playback tick 2 moves to wall tick 7. Unaffected tracks keep their original clocks.

`elapsed_step` relates the interval calculation to advancing one tick at a time. `due_le_iff` identifies the first wall tick that reaches each playback tick. Both lookups scan windows up to the requested time and skip gaps by arithmetic.

## Find the next marker after a pause
%%%
tag := "assets-find-the-next-marker-after-a-pause"
%%%

A clip has five markers at source ticks 0, 2, 4, 6 and 8. Playback starts at half speed. After two playback ticks it advances four source ticks per step. A pause freezes the step from wall tick 1 and playback resumes at wall tick 6.

Import `Gamelib.Time.CycleIndices`, `Gamelib.Time.PausePlan`.

```lean
namespace AssetsExamples.NextMarker
open Gamelib

def pulse : Cycle := ⟨0,2,by decide⟩
def clock := (PlaybackRate.mk 1 2).clock.change 2 (.mk 4 1)
def pauses := (PausePlan.prepare [⟨1,6,by decide⟩]).index
def markers := pulse.toEventGrid.through (pauses.apply clock).toEventGrid

#guard (List.range 5).map markers.due == [0,8,8,9,9]
#guard markers.nextIndex? 5 6 == some 1
#guard markers.clipIndices 5 8 9 == [1,2]
#guard markers.clipIndices 5 9 10 == [3,4]
#guard markers.nextIndex? 5 10 == none
end AssetsExamples.NextMarker
```

Pass the event count as the first argument to `nextIndex?` and `clipIndices`. At tick 8 two markers fire together. The lookup returns the first pending index, and the buffer includes both in source order. After tick 9 the clip has no remaining markers. The underlying grid continues indefinitely.

`EventGrid.clipIndices_append` proves that splitting a buffer preserves the list of indices. `PausePlan.clipIndices_hold` rules out repeated markers during a pause. For fixed speed without pauses, use `rate.toEventGrid` directly.

## Reuse a pause schedule across frames
%%%
tag := "assets-reuse-a-pause-schedule-across-frames"
%%%

Build one index per plan when many tracks or frames share the same pauses. The index stores one entry per input window. Building it takes a single pass over the prepared plan. Each lookup uses binary search, including when windows overlap or share an endpoint.

Import `Gamelib.Time.PausePlan`.

```lean
namespace AssetsExamples.ReuseAPauseScheduleAcrossFrames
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
end AssetsExamples.ReuseAPauseScheduleAcrossFrames
```

`idx.nextFree t` returns the first unpaused tick at or after `t`. The step from that tick to the next advances playback. Here the pose reaches source tick 2 just as the pause starts. Its marker fires at wall tick 2. The clock holds that pose through wall tick 7 and reaches source tick 3 at wall tick 8. Use `Index.apply_eq` to transfer a proof about the original clock to the indexed one.

## Choose one footstep track during a crossfade
%%%
tag := "assets-choose-one-footstep-track-during-a-crossfade"
%%%

Group the walk and run footsteps so that only the stronger layer supplies them. Keep independent effects such as dust on their own timeline.

Import `Gamelib.Presentation.Markers.Track`.

```lean
namespace AssetsExamples.ChooseOneFootstepTrackDuringACrossfade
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
end AssetsExamples.ChooseOneFootstepTrackDuringACrossfade
```

At tick 6 both layers have half weight. The walk wins because it appears first. By tick 8 only the run is active. Dust starts at tick 5 even while the walk supplies footsteps.

`MarkerTrack.leader` returns the zero-based index of the first track with the highest positive strength. Strength is the layer weight times its fade gain during playback and zero outside playback. A cut removes the track at the cut tick. Masks and blend modes do not affect selection. If all strengths are zero, the result is `none`.

`MarkerTrack.events` keeps every marker from the leader in declaration order. If the leader has no marker on a tick, the group emits nothing on that tick. Selection happens independently at each tick, so a change of leader can still produce steps on consecutive ticks. Use `leader_spec`, `events_at` and `events_append` to reason about ties, emitted markers and adjacent updates.

For groups with multiple tracks, each query stores one selection per distinct candidate tick and sorts only the events it keeps. The scan stops at the first track with strength one. The cache lasts for one query. Split a long recording into adjacent updates to bound its memory use.

## Rotate across zero or keep full turns
%%%
tag := "assets-rotate-across-zero-or-keep-full-turns"
%%%

Set `Layer.circular` for each absolute channel that should take the shortest path. A heading in degrees has period 360. A phase measured in turns has period 1. Leave the channel at `none` to preserve the number of turns in the keys.

Import `Gamelib.Presentation.Animation`.

```lean
namespace AssetsExamples.RotateAcrossZeroOrKeepFullTurns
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
end AssetsExamples.RotateAcrossZeroOrKeepFullTurns
```

Linear sampling takes the shortest arc between successive keys. A weighted override also takes the shortest arc from the current pose to the sampled target. At exactly half a turn, `Circular.delta` chooses the negative direction. `Circular.shortest` compares the displacement with every whole-turn shift of the target.

The output stays relative to the base pose, so the last sample in the example is 370 before wrapping. Use `Circular.wrap` for display or equality checks. A zero weight preserves the original value. At full weight, `Layer.circular_override` proves that the wrapped result equals the wrapped target.

Additive layers ignore `Layer.circular`. With offsets of 0 and 720 degrees, `.linear` gives two full spins. With `.hold`, the offset stays at 0 until the second key. Wrap the result after applying the layers.

## Rotate a model and its attachment points
%%%
tag := "assets-rotate-a-model-and-its-attachment-points"
%%%

Sample a quaternion clip once per tick. Apply that rotation to the model axes and to each offset from the pivot. This example turns the forward axis from positive Z to negative Z around positive Y. The roof stays upright.

Import `Gamelib.Space.Rotation`, `Gamelib.Presentation.Animation`.

```lean
namespace AssetsExamples.RotateAModelAndItsAttachmentPoints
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
end AssetsExamples.RotateAModelAndItsAttachmentPoints
```

For single clips, `clip.index` builds the same search structure independently of the interpolation function. Construction takes linear time and space in the key count. Each lookup uses logarithmically many key comparisons. `Clip.index_sample` proves that indexed and sequential sampling agree for any interpolation function and every valid local tick.

Use scalar-first Hamilton components `(w,x,y,z)`. `Rotation3.ofUnit` checks for squared length exactly one. Rounded export values can fail this check. `Rotation3.ofQuaternion` accepts any nonzero quaternion. Rotation divides out its squared length and returns rational coordinates. Structural equality compares stored components, so opposite signs compare unequal even though they rotate vectors identically.

`Rotation3.mix` aligns signs and linearly interpolates the components. With equal-length keys the resulting rotation follows normalized linear interpolation. Unequal lengths give the larger key more influence. Angular speed can vary. At a half turn the first nonzero component of each key is made positive to resolve the tie. Reversing the sign of either key preserves every rotated vector. Use intermediate keys to specify a longer path.

`a.compose b` applies `b` first. `compose_rotate`, `inverse_rotate` and `rotate_norm` prove the order, the inverse operation and preservation of squared length. A rotation acts on offsets about the origin. Use `Rigid3.point` to include translation.

## Place a nested attachment in world space
%%%
tag := "assets-place-a-nested-attachment-in-world-space"
%%%

A rover carries a mast with a lamp at its tip. The lamp model has its origin one unit below its mounting point. The rover faces positive X, so the four-unit offset along local Z moves the lamp along world X.

Import `Gamelib.Presentation.Placement.Paths`.

```lean
namespace AssetsExamples.PlaceANestedAttachmentInWorldSpace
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

private def checkResult1 : Bool :=
  lamp.toOption.any fun (asset,pose) =>
    asset.id == "lamp" && pose.position == ⟨14,1,0⟩ &&
      pose.point ⟨0,1,0⟩ == ⟨14,2,0⟩
#guard checkResult1

def plan := parts.preparePlacements "rover" [["top"],["top","tip"],["unknown"]]
def positions (world : Rigid3) :=
  (plan.run joint world).map fun r => r.toOption.map (·.2.position)

#guard positions rover == [some ⟨10,2,0⟩,some ⟨14,1,0⟩,none]
#guard positions {} == [some ⟨0,2,0⟩,some ⟨0,1,4⟩,none]
end AssetsExamples.PlaceANestedAttachmentInWorldSpace
```

A joint specifies a socket in the parent model and a pivot in the child model. Both can have a position and a rotation. The pivot defaults to the child's origin and identity orientation. `Rigid3.attach` aligns the frames by composing the parent pose, the socket and the inverse pivot. `Assembly.placeAt_child` proves that every point expressed in the pivot frame lands at the corresponding socket point.

`Assembly.placeAt` checks the entire assembly for structural issues before walking the requested path. It distinguishes a missing root, a missing slot and a missing joint. Only traversed edges need joint data. Two slots can reference the same asset and give it different world poses. `placeAt_sound` ties the result to `Assembly.resolve`. Use the returned asset ID and pose to continue along a longer path. `placeAt_append` proves this gives the same result as walking from the original root.

Changing the root pose moves every resolved point by the same rigid transform (`placeAt_rebase`). If placement fails, `placeAt_error_iff` proves that the new root pose produces the same diagnostic.

For repeated queries, call `preparePlacements` once per assembly, root and list of paths. Slot keys need a `Hashable` instance. The plan checks the structure once and groups paths by shared prefixes. Each call to `plan.run` takes the current joint frames and root pose. In the example both successful queries share the transform for `"top"`. The third result carries a `missingSlot` error, which the example converts to `none` for display.

`preparePlacements_run` proves that the list of results equals individual `placeAt` calls in request order, including duplicates and errors. An empty list of paths yields an empty list of results. To inspect structural errors independently of the requested paths, use `parts.issues`.

Use `world.relativeTo parent` to move an object under a new parent while keeping its world pose. Use `pose.rotation.rotate` for directions and `pose.point` for positions. Rigid transforms preserve distance and exclude scaling. Existing translation-only placements convert with `Attachment3.rigid`.

## Find the first frame where a hand leaves a handle
%%%
tag := "assets-hand-contact"
%%%

A character carries a crate in both hands. The crate follows the left hand. Its other handle sits two units along the crate's local X axis. The right palm may drift up to 1/8 unit from that handle.

Import `Gamelib.Presentation.Placement.Contact`.

```lean
namespace AssetsExamples.CarryCrate
open Gamelib

def parts : Assembly String String Unit :=
  [⟨⟨"body","",()⟩,[⟨"left","hand"⟩,⟨"right","palm"⟩]⟩,
   ⟨⟨"hand","",()⟩,[⟨"grip","crate"⟩]⟩,
   ⟨⟨"crate","",()⟩,[]⟩,⟨⟨"palm","",()⟩,[]⟩]

def frames (tick : Nat) : String → String → String → Option Joint3
  | "body","left","hand" => some {socket := {position := ⟨-1,0,0⟩}}
  | "hand","grip","crate" => some {socket := {}}
  | "body","right","palm" => some {socket := {position := ⟨1,tick/8,0⟩}}
  | _,_,_ => none

def grip : MountContact String :=
  ⟨["left","grip"],⟨2,0,0⟩,["right"],⟨0,0,0⟩,1/8⟩

#guard parts.contactIssue "body" grip (frames 1) == none
#guard parts.firstContactIssue "body" grip frames [0,1,2,3] == some (2,.separated (1/16))
end AssetsExamples.CarryCrate
```

{name Gamelib.MountContact}`MountContact` pairs two slot paths with a point in each model. Supply the maximum gap in length units. {name Gamelib.Assembly.contactIssue}`Assembly.contactIssue` accepts equality. At tick 2 the gap is 1/4 unit, so the reported squared distance is 1/16. A negative limit takes priority over a placement error on the left path, then the right path.

{name Gamelib.Assembly.firstContactIssue}`Assembly.firstContactIssue` prepares both paths once and checks samples in list order. {name Gamelib.Assembly.firstContactIssue_first}`firstContactIssue_first` proves every earlier sample passes for any root pose. This covers the supplied samples only. An empty list returns `none` even if a path is missing.

## Prove contact between keyframes
%%%
tag := "assets-slide-contact"
%%%

A carriage slides across a rail. A marker follows the tip of the carriage along a straight line. Both translations use the same fraction of the segment.

Import `Gamelib.Presentation.Placement.Slide`.

```lean
namespace AssetsExamples.Rail
open Gamelib

def parts : Assembly String String Unit :=
  [⟨⟨"rail","",()⟩,[⟨"slider","carriage"⟩,⟨"guide","marker"⟩]⟩,
   ⟨⟨"carriage","",()⟩,[]⟩,⟨⟨"marker","",()⟩,[]⟩]

def slides : String → String → String → Option JointSlide
  | "rail","slider","carriage" => some {
      start := {socket := {}}, socketEnd := ⟨-2,0,0⟩ }
  | "rail","guide","marker" => some {
      start := {socket := {position := ⟨1,0,0⟩}}, socketEnd := ⟨-1,0,0⟩ }
  | _,_,_ => none

def tip : MountContact String :=
  ⟨["slider"],⟨1,0,0⟩,["guide"],⟨0,0,0⟩,0⟩
def frames := Assembly.slideFrames slides

example (t : Rat) (lo : 0 ≤ t) (hi : t ≤ 1) (world : Rigid3) :
    parts.MeetsContact "rail" tip (frames t) world := by
  apply (parts.slideContact_iff "rail" tip slides).mp _ t lo hi world
  rw [Assembly.firstContactIssue_eq]
  decide +kernel

-- Replace the sliding carriage with a rotating one.
def turn (t : Rat) (parent slot child : String) : Option Joint3 :=
  if slot == "slider" then
    some {socket := {rotation := Rotation3.identity.mix {q := ⟨0,0,0,1⟩} t}}
  else frames t parent slot child

#guard parts.firstContactIssue "rail" tip turn [0,1] == none
#guard parts.contactIssue "rail" tip (turn (1/2)) == some (.separated 1)
end AssetsExamples.Rail
```

{name Gamelib.JointSlide}`JointSlide` keeps each local rotation fixed. Supply an end position for the socket, the pivot or both. Omitted positions stay fixed. {name Gamelib.Assembly.slideFrames}`Assembly.slideFrames` evaluates all joints at the same fraction. Values outside the unit interval extrapolate.

{name Gamelib.Assembly.slideContact_iff}`Assembly.slideContact_iff` proves that passing both endpoint checks covers every rational fraction from zero through one, including nested mounts. The root may move and rotate freely. In the rotating example the tip follows an arc while the marker follows a straight line. Their endpoints coincide, but they are one unit apart halfway through the turn.

## Find the closest approach between keyframes
%%%
tag := "assets-closest-slide"
%%%

A trolley passes a sensor on a rail. The sensor activates when its center is within 1/4 unit of the trolley's center. Both keyframes are out of range. Does the sensor activate during the slide?

Import `Gamelib.Presentation.Placement.Slide`.

```lean
namespace AssetsExamples.Sensor
open Gamelib

def rail : Assembly String String Unit :=
  [⟨⟨"rail","",()⟩,[⟨"track","trolley"⟩,⟨"fixed","sensor"⟩]⟩,
   ⟨⟨"trolley","",()⟩,[]⟩,⟨⟨"sensor","",()⟩,[]⟩]

def motion : String → String → String → Option JointSlide
  | "rail","track","trolley" => some {
      start := {socket := {position := ⟨-1,0,0⟩}}, socketEnd := ⟨2,0,0⟩ }
  | "rail","fixed","sensor" => some {
      start := {socket := {position := ⟨0,1/4,0⟩}} }
  | _,_,_ => none

def sensor : MountContact String :=
  ⟨["track"],⟨0,0,0⟩,["fixed"],⟨0,0,0⟩,1/4⟩
def frames := Assembly.slideFrames motion

#guard (rail.contactIssue "rail" sensor (frames 0)).isSome
#guard (rail.contactIssue "rail" sensor (frames 1)).isSome
#guard (rail.closestSlide "rail" sensor motion).toOption == some ⟨1/3,1/16⟩
#guard rail.contactIssue "rail" sensor (frames (1/3)) == none
end AssetsExamples.Sensor
```

The sensor activates at exactly 1/3 of the slide. {name Gamelib.Assembly.closestSlide}`Assembly.closestSlide` returns the minimizing fraction and the squared distance. Compare the latter with the squared activation radius. The minimizing fraction can differ from the first time the trolley enters a larger radius. Constant relative positions return fraction zero.

{name Gamelib.Assembly.closestSlide_contact_iff}`closestSlide_contact_iff` proves that a nonnegative limit covers the measured minimum exactly when the points come within range at least once. The measurement ignores the limit and reports placement errors separately. The proof uses the {ref "assets-slide-contact"}[same linear motion assumptions] as the check for contact throughout a segment. For spherical bounds, use the sum of the radii as the limit.

## Find the first and last contact ticks
%%%
tag := "assets-contact-ticks"
%%%

A platform moves from X = -1 to X = 2 over twelve ticks. A beacon at the origin lights up when the platform comes within 1/2 unit. Its light turns on at tick 2, stays on through tick 6 and turns off at tick 7.

Import `Gamelib.Presentation.Placement.Ticks`.

```lean
namespace AssetsExamples.Beacon
open Gamelib

def parts : Assembly String String Unit :=
  [⟨⟨"beacon","",()⟩,[⟨"rail","platform"⟩]⟩,⟨⟨"platform","",()⟩,[]⟩]

def motion : String → String → String → Option JointSlide
  | "beacon","rail","platform" => some {
      start := {socket := {position := ⟨-1,0,0⟩}}, socketEnd := ⟨2,0,0⟩ }
  | _,_,_ => none

def light (radius : Rat) : MountContact String :=
  ⟨["rail"],⟨0,0,0⟩,[],⟨0,0,0⟩,radius⟩

def lit (radius : Rat) (ticks : Nat) :=
  parts.slideContactTicks "beacon" (light radius) motion ticks

#guard (lit (1/2) 12).toOption == some (some (2,6))
#guard (lit 0 12).toOption == some (some (4,4))
#guard (lit 0 10).toOption == some none
end AssetsExamples.Beacon
```

{name Gamelib.Assembly.slideContactTicks}`Assembly.slideContactTicks` includes both endpoints and uses two binary searches. A zero-duration slide checks only the starting pose. A negative radius returns an error before either path is resolved. A valid slide with no contact tick returns `.ok none`.

With a zero radius the platform touches the beacon exactly one third of the way through. Over ten ticks that instant falls between samples. Use {ref "assets-closest-slide"}[closest approach] to detect contact between ticks. {name Gamelib.Assembly.slideContactTicks_spec}`slideContactTicks_spec` characterizes the sampled interval for every root pose.

## Trigger an event for contact between ticks
%%%
tag := "assets-swept-contact"
%%%

A cart moves from X = -1 to X = 2 in ten ticks. A gate at the origin triggers as the cart passes. The crossing falls between ticks 3 and 4. Sampling only at tick boundaries misses it.

Import `Gamelib.Presentation.Placement.Ticks`.

```lean
namespace AssetsExamples.Gate
open Gamelib

def track : Assembly String String Unit :=
  [⟨⟨"gate","",()⟩,[⟨"rail","cart"⟩]⟩,⟨⟨"cart","",()⟩,[]⟩]

def slide : String → String → String → Option JointSlide
  | "gate","rail","cart" => some {
      start := {socket := {position := ⟨-1,0,0⟩}}, socketEnd := ⟨2,0,0⟩ }
  | _,_,_ => none

def gate (radius : Rat) : MountContact String :=
  ⟨["rail"],⟨0,0,0⟩,[],⟨0,0,0⟩,radius⟩

#guard (track.slideContactTicks "gate" (gate 0) slide 10).toOption == some none
#guard (track.firstSlideContact "gate" (gate 0) slide 10).toOption == some (some (4,1/3))
#guard (track.firstSlideContact "gate" (gate 0) slide 12).toOption == some (some (4,1/3))
#guard (track.firstSlideContact "gate" (gate (1/2)) slide 10).toOption == some (some (2,1/5))
end AssetsExamples.Gate
```

{name Gamelib.Assembly.firstSlideContact}`Assembly.firstSlideContact` returns the earliest tick by which contact has occurred and a fraction of the full slide when the points were in range. With radius 1/2 the cart enters at 1/6. The returned fraction 1/5 confirms contact at the end of tick 2. Use {ref "assets-contact-ticks"}[sampled contact ticks] to check which tick boundaries were in range.

Initial contact belongs to tick zero. Each later tick excludes its starting boundary and includes its ending boundary. A zero-duration slide checks only the starting pose. {name Gamelib.Assembly.firstSlideContact_boundary}`firstSlideContact_boundary` proves the fraction belongs to the reported tick. {name Gamelib.Assembly.firstSlideContact_spec}`firstSlideContact_spec` rules out earlier contact. The search uses the {ref "assets-slide-contact"}[linear joint model] and reports negative limits before placement errors.

# Budget overlapping particle effects
%%%
tag := "assets-budget-overlapping-particle-effects"
%%%

A landing emits four sparks immediately, plus a stream at `3/2` particles per tick for six ticks. Each spark lasts three ticks. A puff of haze adds three particles at tick 4. Haze costs twice as much per particle as sparks.

Import `Gamelib.Presentation.Particles.Peak`.

```lean
namespace AssetsExamples.BudgetOverlappingParticleEffects
open Gamelib Particle

def sparks : Emitter String where
  id := "sparks"
  start := 2
  burst := 4
  duration := 6
  count := 3
  period := 2
  lifetime := 3

def haze : Emitter String where
  id := "haze"
  start := 4
  burst := 3
  lifetime := 2

def effects := [sparks,haze]
def cost (source : String) := if source == "haze" then 2 else 1

#guard (List.range 11).map sparks.births == [0,0,5,2,1,2,1,2,0,0,0]
#guard sparks.live 9 == 2
#guard peak effects (fun _ => 1) == (4,11)
#guard peak effects cost == (4,14)
#guard firstOverload effects cost 10 == some 4
#guard firstOverload effects cost 14 == none

-- Reduce only the haze burst to fit ten units.
#guard peak [sparks,{haze with burst := 1}] cost == (4,10)
end AssetsExamples.BudgetOverlappingParticleEffects
```

The stream adds `count / period` each tick, starting on the burst tick. Whole particles spawn immediately and the fractional remainder carries forward. Set `phase` to the initial remainder in units of `1 / period`. With `phase := 1` and `period := 2`, the stream starts half a particle ahead. A zero duration still allows the burst.

Particles born at tick `t` occupy slots from `t` through `t + lifetime - 1`. The last sparks spawn at tick 7 and expire at tick 10. Use `Emitter.live` or `Particle.loadAt` to sample a tick directly, including the tail after emission stops. The cost is a fixed integer per live particle supplied by the designer. It estimates demand in the chosen units without measuring rendering time.

`Particle.schedule` groups births by emitter and tick. Repeated IDs share the cost function and contribute separately. To inspect the sources at an overloaded tick, call `Capacity.activeAt () (schedule effects) tick`. To list all overloaded intervals, use {ref "audio-limit-overlapping-sounds-and-effects"}[the capacity checks] with `Particle.budget limit cost`.

`Emitter.bookings_eq` proves that skipping empty spans produces the same batches as a tick scan. A dense stream still needs one booking per emitting tick. `Particle.schedule_load` proves agreement with direct samples at every tick. `peak_spec` gives the earliest maximum, with tick zero for an empty scene. `firstOverload_spec` locates the first strict excess or proves the limit holds throughout.

## Trigger particles from animation markers
%%%
tag := "assets-trigger-particles-from-animation-markers"
%%%

A footstep repeats at ticks 1, 4 and 7. Each puff starts two ticks later. Cancelling at tick 8 removes the pending puff at tick 9. The puff from tick 6 still occupies two slots through tick 9.

Import `Gamelib.Presentation.Markers.Loop`, `Gamelib.Presentation.Particles.Peak`.

```lean
namespace AssetsExamples.TriggerParticlesFromAnimationMarkers
open Gamelib Particle

def strideLoop : Window := ⟨0,3,by decide⟩
def steps : Timeline Nat String := [⟨1,"step"⟩]
def puffs (cue : String) : List (Emitter String) :=
  if cue == "step" then
    [{ id := "dust", start := 2, burst := 2, lifetime := 4 }]
  else []

def pending := trigger puffs (strideLoop.loopEvents steps 0 8)
def dust := Particle.stopAt pending 8

#guard pending.map Emitter.start == [3,6,9]
#guard dust.map Emitter.start == [3,6]
#guard (Particle.stopAt dust 10).map Emitter.start == [3,6]
#guard (Particle.stopAt dust 6).map Emitter.start == [3]
#guard firstOverload dust (fun _ => 1) 3 == some 6
#guard loadAt dust (fun _ => 1) 9 == 2
#guard loadAt dust (fun _ => 1) 10 == 0
end AssetsExamples.TriggerParticlesFromAnimationMarkers
```

Each template's `start` is a delay from the marker. `trigger` preserves marker order and duplicates. When reading markers in chunks, append the resulting lists. `trigger_append` proves that this gives the same effects as reading the combined timeline.

Use `Particle.stopAt` only when emission should end. It drops starts at or after the cut and stops new births from ongoing streams. Existing particles expire normally. `Particle.stopAt_stopAt` proves that the earlier cut wins in either order. `loadAt_stopAt` proves that earlier samples stay unchanged and the load never increases at any tick.

## Sample a late tick in a looping effect
%%%
tag := "assets-sample-a-late-tick-in-a-looping-effect"
%%%

Use `Particle.loopLoadAt` to check a single tick of a {ref "assets-repeat-markers-after-an-intro"}[repeating clip]. Each step below starts a puff two ticks later. At the sampled tick, the previous puff has one tick left. A new puff doubles the load unless emission stops at that tick.

Import `Gamelib.Presentation.ParticlePlayback`.

```lean
namespace AssetsExamples.SampleALateTickInALoopingEffect
open Gamelib Particle

def strideLoop : Window := ⟨0,3,by decide⟩
def steps : Timeline Nat Unit := [⟨1,()⟩]
def puffs (_ : Unit) : List (Emitter String) :=
  [{ id := "dust", start := 2, burst := 2, lifetime := 4 }]

def tick := 3 * 10^50 + 3
#guard loopLoadAt strideLoop steps puffs (fun _ => 1) tick == 4
#guard loopLoadAt strideLoop steps puffs (fun _ => 1) tick (cut := tick) == 2
#guard loopLoadAt strideLoop steps puffs (fun _ => 1) (tick+1) (cut := tick) == 0
end AssetsExamples.SampleALateTickInALoopingEffect
```

The sample and the optional cut use elapsed clip ticks. The sampler counts births through the sample and subtracts births that have expired. It visits each marker and its templates once. Arithmetic costs depend on the size of the numbers and the rate denominator. Neither long lifetimes nor long emission streams require enumerating repeats.

A single burst has no partial repeats, even if particles survive for many loops. Here one particle expires just as a new one arrives.

Import `Gamelib.Presentation.ParticlePlayback`.

```lean
namespace AssetsExamples.SampleALateTickInALoopingEffect2
open Gamelib Particle

def cycle : Window := ⟨0,3,by decide⟩
def loops := 10^50
def trail (_ : Unit) : List (Emitter Nat) :=
  [{ id := 1, start := 0, lifetime := 3*loops, positive := by decide, burst := 1 }]

#guard loopLoadAt cycle [⟨0,()⟩] trail id (3*loops) == loops
#guard loopLoadAt cycle [⟨0,()⟩] trail id (3*loops) (cut := 3*loops) == loops-1
end AssetsExamples.SampleALateTickInALoopingEffect2
```

`Emitter.birthStop` gives an exclusive bound on birth ticks. If all births occur at the start, it returns `start + 1` even for a long stream.

`loopLoadAt_uncut` proves agreement with replay from tick zero. `loopLoadAt_eq` proves agreement with replay followed by `Particle.stopAt` for any cut. For a peak or the first overloaded tick across a finite scene, use {ref "assets-budget-overlapping-particle-effects"}[the schedule checks].

## Count overlapping fractional streams
%%%
tag := "assets-count-overlapping-fractional-streams"
%%%

Use `Emitter.cycleLive` when a fixed cadence triggers an emitter. A new stream starts every tick below. Each stream adds `2/3` of a particle per tick with an initial remainder of `1/3`. At tick 5, the six streams have produced 1, 1, 2, 3, 3 and 4 particles, counting from newest to oldest. Four of the 14 have expired. Cutting at tick 5 also prevents four births.

Import `Gamelib.Presentation.ParticlePlayback`.

```lean
namespace AssetsExamples.CountOverlappingFractionalStreams
open Gamelib Particle

def cadence : Cycle := ⟨0,1,by decide⟩
def spray : Emitter Unit where
  id := ()
  start := 0
  lifetime := 3
  duration := 10^50
  count := 2
  period := 3
  phase := 1

#guard spray.cycleBirthsBefore cadence 6 == 14
#guard spray.cycleLive cadence 5 == 10
#guard spray.cycleLive cadence 5 (cut := 5) == 6
#guard Series.floorSum 6 2 3 3 == 14
end AssetsExamples.CountOverlappingFractionalStreams
```

`cycleBirthsBefore` excludes its endpoint. Each repeat starts with its own phase. The calculation adds `Emitter.total` for completed streams and uses `Series.floorSum n step base denom` for the remaining streams. This function sums `(step*i + base) / denom` for indices 0 through `n-1`, rounding each term down. Its recursion follows the Euclidean algorithm. A zero denominator yields zero under Lean's natural division. Emitters require a positive period.

`Series.floorSum_eq` proves agreement with summing the terms individually. `Emitter.cycleLive_eq` proves that the result matches sampling every triggered emitter with the same cut.

## Find a peak and the first tick over budget
%%%
tag := "assets-window-peak"
%%%

An effect adds one light every three ticks until twelve lights are on. The scene has room for eight. Tick 27 needs the ninth light. The load reaches twelve at tick 36 and stays there.

Import `Gamelib.Time.WindowPeak`.

```lean
namespace AssetsExamples.WindowPeak
open Gamelib

def lights (t : Nat) := min 12 (t / 3)
def cap (_ b : Nat) := lights (b-1)

theorem covers (a b t : Nat) (_ : a ≤ t) (hi : t < b) : lights t ≤ cap a b := by
  unfold cap lights
  omega

def scene : Window := ⟨0,120,by decide⟩
#guard scene.peakBy lights cap covers == (36,12)
#guard scene.firstAbove lights cap covers 8 == some 27
#guard scene.firstAbove lights cap covers 12 == none
end AssetsExamples.WindowPeak
```

Supply a score at each tick and an upper bound for each half-open interval. Here the load never drops, so the final included tick gives a valid bound. For a load that rises and falls, the final tick can miss a spike. Lean checks the bound proof in both calls.

The search skips a range when its bound cannot beat the best score so far. A loose bound can require a full scan. `Window.peakBy_eq` and `Window.firstAbove_eq` prove that changing the bound preserves the result when both bounds cover every interval.

## Size a particle pool for indefinite playback
%%%
tag := "assets-size-a-particle-pool-for-indefinite-playback"
%%%

The loop alone needs four slots. An opening flash costs eight slots and overlaps the first puff at tick 2. A budget of nine fails even though it covers every later repetition.

Import `Gamelib.Presentation.ParticlePeak`.

```lean
namespace AssetsExamples.SizeAParticlePoolForIndefinitePlayback
open Gamelib Particle

def clipLoop : Window := ⟨2,5,by decide⟩
def cues : Timeline Nat String := [⟨1,"flash"⟩,⟨2,"puff"⟩]
def effects (cue : String) : List (Emitter Nat) :=
  if cue == "flash" then [{ id := 2, start := 0, lifetime := 3, burst := 4 }]
  else [{ id := 1, start := 0, lifetime := 4, burst := 2 }]

def demand := loopPeak clipLoop cues effects id
#guard (loopPeak clipLoop [⟨2,"puff"⟩] effects id).2 == 4
#guard demand.2 == 10
#guard loopLoadAt clipLoop cues effects id demand.1 > 9
#guard loopWindowLoad clipLoop cues effects id 5 9 == 6
#guard loopPeakIn clipLoop cues effects id ⟨5,9,by decide⟩ == (5,4)
#guard loopPeakIn clipLoop cues effects id ⟨6,10^50,by decide⟩ == (8,4)

example (budget : Nat) (fits : demand.2 ≤ budget) (t cut : Nat) :
    loopLoadAt clipLoop cues effects id t cut ≤ budget :=
  (loopPeak_cuts_iff clipLoop cues effects id budget).mp fits t cut
end AssetsExamples.SizeAParticlePoolForIndefinitePlayback
```

`loopPeak` returns a tick that attains the highest load and the load at that tick. Earlier ties are possible. `loopPeak_le_iff` covers every tick of uninterrupted playback. `loopPeak_cuts_iff` covers every tick and every shared cutoff, including the tail after cancellation.

Use `loopPeakIn` for the earliest maximum in a half-open window of elapsed ticks. Particles born before the window still count. At tick 5, the puff from tick 2 overlaps the new puff. They cost four slots together. Starting the query at tick 6 moves the first peak to tick 8.

`loopWindowLoad` counts the cost of every particle alive at any point in the window, once per particle. The three puffs touching `[5,9)` cost six slots in total. At most four slots are busy at once. Empty and reversed intervals return zero.

One period later, a repeating emitter contributes the previous load plus any survivors from the first copy. Only a one-time intro effect can lose particles across that step. The all-time search covers tick zero, possible losses from the intro, and one period after the first copies expire. A window query also skips repeated periods once the load has settled.

Both searches split large intervals. They skip an interval when its `loopPeakBound` cannot beat the best sample. The search probes the middle and end of a range before descending, keeping earlier ties eligible. Several sources with peaks at different times can still require a tick-by-tick search.

## Diagnose the first particle overload
%%%
tag := "assets-diagnose-the-first-particle-overload"
%%%

A flash costs four slots. A puff adds two slots at tick 2 and three more at tick 3. The peak costs nine slots, but a budget of five already fails at tick 2. The report lists the two sources active at that first failure.

Import `Gamelib.Presentation.ParticleReport.Overload`.

```lean
namespace AssetsExamples.DiagnoseTheFirstParticleOverload
open Gamelib Particle

def clipLoop : Window := ⟨2,5,by decide⟩
def cues : Timeline Nat String := [⟨1,"flash"⟩,⟨2,"puff"⟩]
def effects (cue : String) : List (Emitter String) :=
  if cue == "flash" then [{ id := "glow", start := 0, lifetime := 3, burst := 2 }]
  else [{ id := "dust", start := 0, lifetime := 4, burst := 2 },
        { id := "dust", start := 1, lifetime := 1, burst := 3 }]
def cost (id : String) := if id == "glow" then 2 else 1

def report := loopOverloadReport clipLoop cues effects cost 5
#guard (loopPeak clipLoop cues effects cost).2 == 9
#guard report.map (fun r => (r.tick,r.load)) == some (2,6)
#guard report.map (fun r => r.contributions.map fun row =>
  (row.marker.event,row.source,row.count,row.load)) ==
  some [("flash","glow",2,4),("puff","dust",2,2)]
#guard firstLoopOverload clipLoop cues effects cost 6 == some 3
#guard firstLoopOverloadIn clipLoop cues effects cost ⟨4,7,by decide⟩ 5 == none
#guard loopOverloadReportUntil clipLoop cues effects cost 2 5 == none

def tailWindow : Window := ⟨4,7,by decide⟩
def tailReport := loopOverloadReportIn clipLoop cues effects cost tailWindow 1 (cut := 3)
#guard tailReport.map (fun r => (r.tick,r.load)) == some (4,2)
#guard (loopContributionsUntil clipLoop cues effects cost 4 3).map (·.source) == ["dust"]
#guard loopOverloadReportIn clipLoop cues effects cost tailWindow 2 (cut := 3) == none
end AssetsExamples.DiagnoseTheFirstParticleOverload
```

`firstLoopOverload` returns the earliest tick strictly above the limit. `firstLoopOverloadIn` restricts the search to a half-open window. Earlier particles still count. The search caps scores at one unit above the limit so all violations tie and the earliest wins.

Use `loopContributions` to inspect any tick. Each row combines all live repeats of one marker and one emitter template. Rows follow declaration order and omit zero costs. The zero-based `markerIndex` and `templateIndex` distinguish duplicate declarations. `loopContributions_source` verifies both lookups. `loopContributions_sum` proves the rows account for the full load.

`loopOverloadReportUntil` stops births at the supplied cut. `loopLoadAt_tail` proves that the load can only stay level or fall after the last allowed birth tick. A missing report therefore covers the entire tail. To request only the failing tick, use `firstLoopOverloadUntil`.

Use `loopOverloadReportIn` to check a half-open observation window. The optional `cut` defaults to the window end. With births disabled from tick 3, two dust particles born at tick 2 remain at tick 4. They exceed a one-slot limit at the first observed tick. A two-slot limit covers the whole window.

For a single sample, import `Gamelib.Presentation.ParticleReport.Contributions`. The last two arguments to `loopContributionsUntil` are the observation tick and the exclusive birth cutoff, in the same order as `loopLoadAt`. The rows retain the original marker and template indices even after emission stops.

## Fit synchronized effects into a particle budget
%%%
tag := "assets-loop-copy-limit"
%%%

A beacon uses eight slots on the first tick of each cycle. Each player adds a three-slot trail on the third tick. Three players fit in a ten-slot pool because the beacon and trails peak at different times. A fourth player would raise the load to twelve at tick 2.

Import `Gamelib.Presentation.ParticleReport.Copies`, `Gamelib.Presentation.ParticleReport.Overload`.

```lean
namespace AssetsExamples.LoopCopyLimit
open Gamelib Particle

def cycle : Window := ⟨0,4,by decide⟩
def cues : Timeline Nat String := [⟨0,"beacon"⟩,⟨2,"trail"⟩]
def effects (cue : String) : List (Emitter String) :=
  [{ id := cue, start := 0, lifetime := 1, burst := 1 }]
def fixed (id : String) := if id == "beacon" then 8 else 0
def player (id : String) := if id == "trail" then 3 else 0

#guard loopCopyLimit cycle cues effects fixed player 10 == .maximum 3
#guard loopCopyLimit cycle cues effects fixed player 7 == .infeasible
#guard loopCopyLimit cycle cues effects fixed (fun _ => 0) 10 == .unlimited
#guard (loopOverloadReport cycle cues effects (copyCost fixed player 4) 10).map
  (fun r => (r.tick,r.load)) == some (2,12)
end AssetsExamples.LoopCopyLimit
```

{name Gamelib.Particle.loopCopyLimit}`Particle.loopCopyLimit` takes two per-particle costs. The fixed cost applies once. Each synchronized copy adds the second cost. A source can contribute to both. Use separate marker times for effects with different phases.

A result of `.maximum 0` means the fixed layer fits alone. With `.infeasible`, even that layer exceeds the budget. An additional layer with zero peak permits unlimited copies if the fixed layer fits.

{name Gamelib.Particle.loopCopyLimit_iff}`Particle.loopCopyLimit_iff` characterizes the safe counts for every tick and every shared emission cutoff. The search divides the budget by one copy's peak to bound the count, then uses binary search on the combined peak. Pass {name Gamelib.Particle.copyCost}`Particle.copyCost` to {ref "assets-diagnose-the-first-particle-overload"}[the overload report] to locate the first failure for a proposed count.

## Budget effects that start independently
%%%
tag := "assets-independent-particle-loops"
%%%

A beacon costs eight slots every four ticks. A trail costs three every five ticks. With a pool of fifteen slots, any two trails fit alongside the beacon. A third trail can push the total to seventeen. The example constructs launch times that produce that overload.

Import `Gamelib.Presentation.ParticleReport.Layers`.

```lean
namespace AssetsExamples.IndependentParticleLoops
open Gamelib Particle

def layer (period : Window) (offset slots : Nat) :=
  loopLayer period [⟨offset,()⟩]
    (fun _ => [{ id := (), start := 0, lifetime := 1, burst := slots }])
    (fun _ => 1)

def beacon := layer ⟨0,4,by decide⟩ 0 8
def trail := layer ⟨0,5,by decide⟩ 2 3
def tick := beacon.alignmentTick trail

#guard beacon.copyLimit trail 15 == .maximum 2
#guard beacon.combined trail (beacon.align tick)
  (List.replicate 3 (trail.align tick)) tick == 17
#guard beacon.combined trail ⟨2,10⟩ [⟨0,2⟩,⟨0,3⟩,⟨4,9⟩] 2 == 11
end AssetsExamples.IndependentParticleLoops
```

Each {name Gamelib.Particle.Launch}`Particle.Launch` gives a global start and an exclusive global emission cutoff. In the last check, the first trail stops before its first birth and the third has yet to start. The second trail contributes three slots alongside the beacon. Particles born before a cutoff can survive it.

{name Gamelib.Particle.LoopLayer.copyLimit_iff}`Particle.LoopLayer.copyLimit_iff` covers every start, cutoff and observation tick. The base launch can move too. {name Gamelib.Particle.LoopLayer.combined_align}`Particle.LoopLayer.combined_align` proves that shifting the starts to align the local peaks attains the bound. If launch order is constrained, the limit remains safe but can exclude feasible counts. For a shared clock and cutoff, use {ref "assets-loop-copy-limit"}[the synchronized calculation].

## Bound particle load during a launch window
%%%
tag := "assets-launch-peak"
%%%

A trail starts at tick 2, 3 or 4. It emits two particles one tick later and eight particles four ticks later. A pool has eleven slots, including three reserved for other effects. Four trails fit during ticks 3 through 5. Extending the check through tick 6 brings the larger burst into view and reduces capacity to one.

Import `Gamelib.Presentation.ParticleReport.Launch`.

```lean
namespace AssetsExamples.LaunchPeak
open Gamelib Particle

def cycle : Window := ⟨0,6,by decide⟩
def cues : Timeline Nat Nat := [⟨1,2⟩,⟨4,8⟩]
def effects (n : Nat) : List (Emitter Unit) :=
  [{ id := (), start := 0, lifetime := 1, burst := n }]
def starts : Window := ⟨2,5,by decide⟩
def peak := launchPeakIn cycle cues effects (fun _ => 1) starts
def capacity := launchCopyLimitIn cycle cues effects (fun _ => 1) starts

#guard peak ⟨3,6,by decide⟩ == ⟨3,⟨2,4⟩,2⟩
#guard peak ⟨5,6,by decide⟩ == ⟨5,⟨4,6⟩,2⟩
#guard peak ⟨3,7,by decide⟩ == ⟨6,⟨2,7⟩,8⟩
#guard capacity ⟨3,6,by decide⟩ 3 11 == .maximum 4
#guard capacity ⟨3,7,by decide⟩ 3 11 == .maximum 1
def risk := firstLaunchOverloadIn cycle cues effects (fun _ => 1) starts ⟨3,7,by decide⟩ 3 11
#guard risk 1 == none
#guard risk 2 == some ⟨6,⟨2,7⟩,19⟩
#guard risk 5 == some ⟨3,⟨2,4⟩,13⟩
end AssetsExamples.LaunchPeak
```

Both windows exclude their stop tick. Use a one-tick observation window to query a single frame. {name Gamelib.Particle.launchPeakIn_spec}`Particle.launchPeakIn_spec` proves that the report gives the earliest peak and the latest start that attains it at that tick. Its emission cutoff falls one tick after the observation.

{name Gamelib.Particle.launchCopyLimitIn_iff}`Particle.launchCopyLimitIn_iff` covers every combination of starts in the specified window and arbitrary emission cutoffs. All copies may start together. The reservation stays constant throughout the observation window. To include later particle lifetimes, extend the observation window.

With five trails, the first excess occurs at tick 3 with thirteen slots in use. Waiting for the largest burst would miss this earlier failure. {name Gamelib.Particle.firstLaunchOverloadIn_spec}`Particle.firstLaunchOverloadIn_spec` proves that every permitted schedule fits before the reported tick. At that tick, repeating the reported launch for every copy attains the largest possible total, including the reservation. If the reservation alone exceeds the budget, the first observation already fails even with zero copies.

## Trace an overload to its particle emitters
%%%
tag := "assets-launch-contributions"
%%%

Two copies of a loop share a pool with three reserved slots. Each copy emits a flash and two identical puffs. The puffs share an ID, so the report uses template indices to distinguish them. At tick 5 the two flashes cost eight slots and the four puffs cost four. The reservation brings the total to fifteen.

Import `Gamelib.Presentation.ParticleReport.Launch`.

```lean
namespace AssetsExamples.LaunchContributions
open Gamelib Particle

def cycle : Window := ⟨0,6,by decide⟩
def cues : Timeline Nat Unit := [⟨0,()⟩]
def puff : Emitter String := { id := "puff", start := 1, lifetime := 3, burst := 1 }
def effects (_ : Unit) : List (Emitter String) :=
  [{ id := "flash", start := 0, lifetime := 2, burst := 1 },puff,puff]
def cost (id : String) := if id == "flash" then 4 else 1

def risk := firstLaunchOverloadIn cycle cues effects cost ⟨4,7,by decide⟩ ⟨4,9,by decide⟩ 3 12 2
def rows (x : Launch) (t : Nat) :=
  (launchContributions cycle cues effects cost x t 2).map fun r =>
    (r.templateIndex,r.source,r.count,r.load)

#guard risk == some ⟨5,⟨4,6⟩,15⟩
#guard risk.map (fun r => rows r.launch r.tick) ==
  some [(0,"flash",2,8),(1,"puff",2,2),(2,"puff",2,2)]
#guard rows ⟨4,6⟩ 6 == [(1,"puff",2,2),(2,"puff",2,2)]
#guard rows ⟨4,6⟩ 8 == []
end AssetsExamples.LaunchContributions
```

Pass the same copy count to both calls. The report describes the schedule that reproduces {ref "assets-launch-peak"}[the first possible excess]. Each row aggregates all live repetitions across those copies. Zero-cost rows drop out. Global time controls the launch and cutoff. The marker time in each row stays local to the loop.

{name Gamelib.Particle.mem_launchContributions}`Particle.mem_launchContributions` relates each positive row to its zero-based marker and template indices. {name Gamelib.Particle.firstLaunchOverloadIn_total}`Particle.firstLaunchOverloadIn_total` proves that the reservation plus the row loads equals the reported total.

## Bound a dense particle stream
%%%
tag := "assets-bound-a-dense-particle-stream"
%%%

A stream adds `2/3` of a particle per tick for 120 ticks. It produces 80 particles in total. Each particle lives for four ticks, so at most three are alive together. A pool of three suffices if the stream repeats every 123 ticks. Starting another stream every tick instead requires 320 slots at full load.

Import `Gamelib.Presentation.ParticlePeak`.

```lean
namespace AssetsExamples.BoundADenseParticleStream
open Gamelib Particle

def stream : Emitter Unit :=
  { id := (), start := 0, lifetime := 4, duration := 120, count := 2, period := 3 }
def clipLoop : Window := ⟨0,123,by decide⟩
def cue : Timeline Nat Unit := [⟨0,()⟩]
def effects (_ : Unit) := [stream]
def cost (_ : Unit) := 1

#guard stream.total == 80
#guard stream.liveBound == 3
#guard stream.cycleLiveBound ⟨0,1,by decide⟩ == 320
#guard stream.cycleLive ⟨0,1,by decide⟩ 122 == 320
#guard loopWindowLoad clipLoop cue effects cost 0 123 == 80
#guard loopPeakBound clipLoop cue effects cost 0 123 == 3
#guard loopPeakIn clipLoop cue effects cost ⟨0,123,by decide⟩ == (4,3)
end AssetsExamples.BoundADenseParticleStream
```

`Emitter.liveBound` accounts for the initial burst and the largest possible fractional carry after the burst expires. `Emitter.cycleLiveBound` uses the smaller of two limits. One counts overlapping copies and multiplies by the bound for a single copy. The other counts how many periods cover a particle lifetime and multiplies by the total births per copy.

`loopPeakBound` limits each source separately. For a repeating source it only needs the final period of the query, since the same phase in a later period contributes at least as much. `loopLoadAt_le_peakBound` and `loopPeakBound_le_window` prove that the result covers every tick and never exceeds `loopWindowLoad`. Use `loopPeakIn` for the exact peak when the bound exceeds the budget.

## Reduce bursts in priority order
%%%
tag := "assets-reduce-bursts-in-priority-order"
%%%

A glow starts at tick 0 and fog starts at tick 2. Both ask for six particles. Each glow particle costs two units and each fog particle costs one. Reserve at least one glow particle and two fog particles.

Import `Gamelib.Presentation.ParticleBudget`.

```lean
namespace AssetsExamples.ReduceBurstsInPriorityOrder
open Gamelib Particle

def glow : Request String where
  effect := { id := "glow", start := 0, lifetime := 4, burst := 6 }
  minimum := 1

def fog : Request String where
  effect := { id := "fog", start := 2, lifetime := 3, burst := 6 }
  minimum := 2

def cost (name : String) := if name == "glow" then 2 else 1

def sizes (requests : List (Request String)) :=
  (fitBursts cost 9 requests).toOption.map (List.map Emitter.burst)

#guard sizes [glow,fog] == some [3,3]
#guard sizes [fog,glow] == some [6,1]
private def checkResult1 : Bool :=
  match fitBursts cost 3 [glow,fog] with
    | .error tick => tick == 2
    | .ok _ => false
#guard checkResult1
end AssetsExamples.ReduceBurstsInPriorityOrder
```

With glow first, the two mandatory fog particles leave seven units for glow. Three glow particles fit, and the remaining unit buys a third fog particle. With fog first, all six fog particles fit alongside the one mandatory glow particle. At a budget of three, the minimums alone need four units at tick 2.

`fitBursts` takes requests in priority order. It reserves every minimum and every continuous stream before assigning extra particles. Set `minimum` equal to the requested burst to protect it in full. The result keeps the input order, emitter IDs, start times, lifetimes and stream settings. It maximizes the burst counts in priority order, so moving an expensive effect earlier can reduce the total particle count.

`fitBursts_spec` proves the result fits at every tick and that no other allowed result has a larger burst at the first position where the counts differ. On failure, the error tick is the first overload of `baseline`. Every allowed result exceeds the budget at that tick.

Each adjustable burst uses `Capacity.peakDuring` over its lifetime. This includes earlier particles still alive at the start and excludes arrivals at the end. The calculation divides the remaining budget by the per-particle cost. Zero-cost bursts keep their full size.

Compiled code indexes the mandatory load once and adds each accepted burst to {ref "audio-compare-extra-reservations-on-one-timeline"}[the load index]. The index covers both the initial bursts and the last particles from continuous emission. The minimum check searches this same index for the first overload before allocating any extra particles.

# Catalog selection
%%%
tag := "assets-catalog-selection"
%%%

## Select compatible assets from a catalog
%%%
tag := "assets-select-compatible-assets-from-a-catalog"
%%%

The costume needs three enamel badges with distinct IDs and a shared color. Two blue badges and one red badge can fill any two slots. A third blue badge makes the full costume possible.

Import `Gamelib.Presentation.Selection.Basic`, `Gamelib.Presentation.Assembly.Pairs`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.SelectCompatibleAssetsFromACatalog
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
private def checkResult1 : Bool :=
  match (plan stock).select slots with
    | .conflict core => core == slots
    | _ => false
#guard checkResult1
#guard (plan stock).viableIds ["left","right"] "left" == some ["wave","star"]
#guard (plan stock).viableIds slots "left" == some []

def available := plan (stock ++ [badge "moon" blue])
private def checkResult2 : Bool :=
  match available.select slots with
    | .selected bs => bs.map (fun b => (b.1,b.2.id)) ==
      [("left","wave"),("right","star"),("center","moon")]
    | _ => false
#guard checkResult2

def costume : Badge := ⟨"costume","",⟨(),"cloth",blue⟩⟩
#guard (available.assemble costume slots).any fun parts =>
  parts.issues.isEmpty &&
  (parts.resolve "costume" ["center"]).any (·.id == "moon") &&
  (parts.auditPairs VisualRelation.accepts
    (MountPair.allPairs [.same .color,.different .id]
      (slots.map fun s => ⟨"costume",[s]⟩))).isEmpty
end AssetsExamples.SelectCompatibleAssetsFromACatalog
```

Supply a rule list for each slot and a relation list for each ordered pair of distinct slots. The search checks both directions. For a one-way requirement, return an empty list in the other direction. Assets can fill multiple slots unless a rule forbids reuse. The same predicates work with `Assembly.audit` and `Assembly.auditPairs` after mounting. Selection alone does not check the mount hierarchy.

Use `assemble` to attach the selected assets directly to a root. The search excludes candidates with the root ID before choosing a combination. If assembly returns `none`, use `(available.forRoot costume).select slots` for the corresponding diagnostic. Duplicate IDs anywhere in the catalog still cause failure.

`assemble_iff` characterizes success by unique IDs, unique slots and a feasible selection with the root reserved. `assemble_valid` proves that the assembly passes structural checks and each requested path resolves to the complete selected asset. `assemble_exact` rules out extra slots, unused assets and duplicate entries. Several slots can share one leaf. The root comes first, followed by the used assets in catalog order.

For nested instances, use {ref "assets-assemble-nested-assets"}[path-based selection]. You can also construct the parts and child lists directly. To prove structural validity with `Assembly.issues_eq_nil_of_rank`, show that IDs and sibling slots are unique, every child exists, and a natural number assigned to each ID strictly decreases along each link. Each rank must be at most the number of parts.

`select` checks for duplicate catalog IDs before duplicate slot names. It then tries eligible assets in catalog order. `select_sound` proves that a successful result fills every requested slot in order. A conflict identifies a failing sublist of slots. Every proper sublist of that conflict admits a selection. Other conflicts may remain elsewhere.

Use `candidates` for local eligibility. `choices` pairs each candidate with its slot. `compatible` checks both directed relations between two bindings. `fits_iff` connects the resulting assignment problem to `AssetPlan.Fits` and `feasible_iff` gives the same equivalence for existence.

Use `canAssign` to test whether the catalog can fill all slots together. It returns false for duplicate catalog IDs, duplicate slots or an unsatisfiable selection. It skips conflict analysis. Use `select` when you need the bindings or a reason for failure.

Use `viableIds` for IDs that occur in at least one complete selection, as proved by `viableIds_iff`. An unknown slot or duplicate identifiers give `none`. A valid slot list with no solution gives `some []`. Each candidate can require a separate search, and the worst case is exponential in the number of slots.

## Check a visual rule across all allowed loadouts
%%%
tag := "assets-audit-loadouts"
%%%

A courier must carry exactly one lantern. The artist wants to know whether every allowed loadout puts a blue lantern in the right hand. The first choice passes. A red lantern still fits the slot, so the audit returns both loadouts.

Import `Gamelib.Presentation.Selection.Counts`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.AuditLoadouts
open Gamelib

abbrev Look := Visual String String RGB
def blue : RGB := ⟨0,100,220⟩
def red : RGB := ⟨190,30,20⟩
def body : Asset String Look := ⟨"courier","",⟨"body","cloth",blue⟩⟩
def gear : AssetPlan String String Look where
  catalog := [⟨"bag","",⟨"bag","cloth",blue⟩⟩,
              ⟨"sky","",⟨"lantern","brass",blue⟩⟩,
              ⟨"ember","",⟨"lantern","brass",red⟩⟩]
  eligible _ _ := true

def oneLamp : Assignment.CountRule (String × Asset String Look) :=
  ⟨fun b => b.2.content.geometry == "lantern",⟨1,1,by decide⟩⟩
def right (parts : Assembly String String Look) := parts.resolve body.id ["right"]
def blueLamp (parts : Assembly String String Look) :=
  (right parts).any fun a => a.content.geometry == "lantern" && a.content.color == blue

def audit (admit : Assembly String String Look → Bool) :=
  gear.auditRule body ["left","right"] [oneLamp] blueLamp admit
private def mixedExample : Bool :=
  match audit (fun _ => true) with
  | .mixed pass fail =>
    (right pass).map Asset.id == some "sky" && (right fail).map Asset.id == some "ember"
  | _ => false
private def skyExample : Bool :=
  audit (fun p => (right p).any (·.id == "sky")) matches .always _
private def bagExample : Bool :=
  audit (fun p => (right p).any (·.id == "bag")) matches .never _
private def isNoneExample : Bool :=
  audit (fun p => (right p).isNone) matches .infeasible
#guard mixedExample && skyExample && bagExample && isNoneExample
end AssetsExamples.AuditLoadouts
```

Keep the rule under test separate from the admission predicate. The latter restricts the question to a subset of loadouts. The audit checks duplicate catalog IDs before duplicate slots, then searches for an admitted assembly and a second one with the opposite verdict. A uniform verdict can require searching every compatible combination.

{name Gamelib.AssetPlan.auditRule_spec}`AssetPlan.auditRule_spec` proves that `.always` and `.never` cover every admitted assembly and include an example. With `.infeasible`, no assembly meets the assumptions. {name Gamelib.AssetPlan.admitted_valid}`AssetPlan.admitted_valid` proves that each witness resolves every requested slot to a catalog entry. This audit covers direct attachments to the supplied root.

## Check a quota against several other quotas
%%%
tag := "assets-count-audit"
%%%

A courier fills three slots with bags, lamps or maps. Exactly one bag and one lamp leave one slot for a map. Neither quota alone guarantees a map. Use {name Gamelib.Assignment.CountRule.auditCounts}`Assignment.CountRule.auditCounts` when the {ref "assets-select-assets-under-a-shared-quota"}[quick count check] leaves the result open.

Import `Gamelib.Verification.Assignment.CountAudit`.

```lean
namespace AssetsExamples.CountAudit
open Gamelib.Assignment

def slots := List.replicate 3 ["bag","lamp","map"]
def quota (item : String) (n : Nat) : CountRule String :=
  ⟨(· == item),⟨n,n,Nat.le_refl n⟩⟩

def bag := quota "bag" 1
def lamp := quota "lamp" 1
def chart := quota "map" 1

#guard !chart.impliedBy slots [bag,lamp]
def both := chart.auditCounts slots [bag,lamp]
#guard both.pass.any fun xs => bag.accepts xs && lamp.accepts xs && chart.accepts xs
#guard both.fail.isNone

def relaxed := chart.auditCounts slots [bag]
#guard relaxed.pass.isSome && relaxed.fail.isSome
#guard relaxed.fail.any fun xs => bag.accepts xs && !chart.accepts xs

def impossible := chart.auditCounts slots [quota "bag" 3,lamp]
#guard impossible.pass.isNone && impossible.fail.isNone
#guard (countProfiles [bag,lamp,chart] slots).length == 10
end AssetsExamples.CountAudit
```

{name Gamelib.Assignment.CountRule.auditCounts_spec}`Assignment.CountRule.auditCounts_spec` proves that each returned selection meets the required counts and has the indicated verdict. An empty field rules out that verdict. Check that `pass` contains a selection before treating an empty `fail` as a playable guarantee.

{name Gamelib.Assignment.countProfiles}`Assignment.countProfiles` keeps one selection per reachable list of counts. {name Gamelib.Assignment.countProfiles_spec}`Assignment.countProfiles_spec` proves coverage and {name Gamelib.Assignment.countProfiles_nodup}`Assignment.countProfiles_nodup` proves uniqueness of the count lists. The example has 27 selections and 10 distinct totals across the three items.

Both `auditCounts` and `auditCompatibleCounts` discard a partial selection if it exceeds a required maximum or needs more matches than there are slots left. The target stays outside this check so the audit can return counterexamples. Use `countProfiles` or `compatibleCountProfiles` to inspect all reachable counts, including those outside the required intervals. The number of distinct totals can grow exponentially with the number of rules. `auditCounts` and `countProfiles` assume independent slots. Use {ref "assets-compatible-count-audit"}[a compatibility check] when items restrict one another.

## Check a quota with incompatible items
%%%
tag := "assets-compatible-count-audit"
%%%

A courier carries a lamp, chooses a map or a bag, and wears a red or blue sash. The lamp rules out the red sash. The bag requires red. Only the map with blue remains, even though the lamp and sash occupy nonadjacent slots.

Import `Gamelib.Verification.Assignment.CountAudit`.

```lean
namespace AssetsExamples.CompatibleCounts
open Gamelib.Assignment

def slots := [["lamp"],["bag","map"],["red","blue"]]
def chart : CountRule String := ⟨(· == "map"),⟨1,1,by decide⟩⟩
def allowed (earlier later : String) :=
  !(earlier == "lamp" && later == "red") &&
  !(earlier == "bag" && later == "blue")

#guard (chart.auditCounts slots []).fail.isSome
def checked := chart.auditCompatibleCounts allowed slots []
#guard checked.pass == some ["lamp","map","blue"]
#guard checked.fail.isNone
#guard compatibleCountProfiles [chart] allowed slots ==
  [([1],["lamp","map","blue"])]
end AssetsExamples.CompatibleCounts
```

{name Gamelib.Assignment.CountRule.auditCompatibleCounts}`Assignment.CountRule.auditCompatibleCounts` checks every pair in row order. For a symmetric exclusion, make the predicate reject both orders. {name Gamelib.Assignment.CountRule.auditCompatibleCounts_spec}`Assignment.CountRule.auditCompatibleCounts_spec` covers all selections that satisfy the pair checks and required counts. As in the {ref "assets-count-audit"}[independent case], two empty fields mean the premises admit no selection.

{name Gamelib.Assignment.compatibleCountProfiles}`Assignment.compatibleCountProfiles` works from the last slot to the first. The sashes contribute the same map count, but they allow different earlier items. The search keeps both until it can tell which one works. It merges partial selections only when their counts and permitted earlier candidates agree.

The search checks each pair of candidate positions from different slots at most once. Repeated values still occupy separate positions. An empty slot rules out all selections before any pair checks. The number of partial selections can still grow exponentially. For a predicate on the full list, use {ref "assets-count-where"}[a final selection check]. For checks on a complete assembly, use {ref "assets-audit-tree-rule"}[a rule audit].

## Audit a quota after checking the full selection
%%%
tag := "assets-count-where"
%%%

A three-slot display must place a lamp in the middle. The artist allows at most one bag. Check whether every display has exactly one lamp. Two displays with the same counts can differ on the middle slot, so a single representative per count could miss a valid arrangement.

Import `Gamelib.Verification.Assignment.CountAudit`.

```lean
namespace AssetsExamples.DisplayOrder
open Gamelib.Assignment

def slots := List.replicate 3 ["bag","lamp","map"]
def oneLamp : CountRule String := ⟨(· == "lamp"),⟨1,1,by decide⟩⟩
def tooManyBags : CountRule String := ⟨(· == "bag"),⟨2,3,by decide⟩⟩
def centerLit (xs : List String) := xs[1]? == some "lamp"
def allowed (_ _ : String) := true

def result := oneLamp.auditCountsWhere allowed slots [] centerLit [tooManyBags]
#guard result.pass == some ["bag","lamp","map"]
#guard result.fail == some ["bag","lamp","lamp"]
#guard solveCountedExcept allowed slots [] [tooManyBags,oneLamp] centerLit ==
  result.fail
end AssetsExamples.DisplayOrder
```

{name Gamelib.Assignment.CountRule.auditCountsWhere}`Assignment.CountRule.auditCountsWhere` checks pairwise compatibility, required counts, optional forbidden counts and a predicate on the complete selection. {name Gamelib.Assignment.CountRule.auditCountsWhere_spec}`Assignment.CountRule.auditCountsWhere_spec` proves that each returned example satisfies those conditions and that an empty field rules out its verdict.

Use {name Gamelib.Assignment.solveCountedExcept}`Assignment.solveCountedExcept` for a single search. Each forbidden interval excludes both endpoints and all counts between them. The solver skips a branch when every completion must hit a forbidden interval. {name Gamelib.Assignment.solveCountedExcept_eq}`Assignment.solveCountedExcept_eq` proves that pruning preserves the first result in row and candidate order. An arbitrary final predicate can still require visiting every compatible selection.

## Select assets under a shared quota
%%%
tag := "assets-select-assets-under-a-shared-quota"
%%%

A courier carries a bag and a blue lantern. Either hand can hold either item. The bag comes first in the catalog, so selecting each hand independently would give the courier two bags.

Import `Gamelib.Presentation.Selection`, `Gamelib.Presentation.Assembly.Quotas`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.SelectAssetsUnderASharedQuota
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

def byId : Assignment.CountRule (String × Asset String Look) :=
  ⟨fun b => b.2.id == "lamp",⟨1,1,by decide⟩⟩

#guard byId.impliedBy (hands.map gear.choices) [oneBlueLamp]
#guard !byId.impliedBy (hands.map gear.choices) []

def oneBag : Assignment.CountRule (String × Asset String Look) :=
  ⟨fun b => b.2.id == "bag",⟨1,1,by decide⟩⟩

#guard byId.impliedBy (hands.map gear.choices) [oneBag]
def parcel : Asset String Look := ⟨"parcel","",⟨"box","cloth",blue⟩⟩
def expanded := { gear with catalog := parcel :: gear.catalog }
#guard !byId.impliedBy (hands.map expanded.choices) [oneBag]

inductive Loadout where
  | oneLamp
  | twoBags

def countRule : Loadout → Assignment.CountRule (String × Asset String Look)
  | .oneLamp => oneBlueLamp
  | .twoBags => ⟨fun b => b.2.id == "bag",⟨2,2,by decide⟩⟩

private def checkResult1 : Bool :=
  gear.diagnoseCounts body hands countRule [.oneLamp,.twoBags]
    matches .conflict [.oneLamp,.twoBags]
#guard checkResult1
private def checkResult2 : Bool :=
  gear.diagnoseCounts body hands countRule [.oneLamp,.twoBags] ready
    matches .conflict [.twoBags]
#guard checkResult2

def penalty : Loadout → Nat
  | .oneLamp => 5
  | .twoBags => 2

private def checkResult3 : Bool :=
  (gear.repairCounts body hands countRule penalty [] [.oneLamp,.twoBags]).any
    fun (parts,unmet,total) => ready parts && (unmet matches [.twoBags]) && total == 2
#guard checkResult3
private def checkResult4 : Bool :=
  gear.repairCounts body hands countRule penalty [.twoBags] [.oneLamp]
    matches some (_, [.oneLamp], 5)
#guard checkResult4

def prices : List (Assignment.CountCost (String × Asset String Look)) :=
  [⟨oneBlueLamp,5,1⟩, ⟨countRule .twoBags,3,0⟩]

private def checkResult5 : Bool :=
  (gear.balanceCounts body hands [] prices).any fun (parts,total) =>
    ready parts && total == 3
#guard checkResult5
#guard (gear.balanceCounts body hands [countRule .twoBags] prices).map Prod.snd == some 5

def mounting : Assignment.Objective (String × Asset String Look) :=
  .additive fun (hand,item) => if hand == "right" && item.id == "lamp" then 4 else 0

private def checkResult6 : Bool :=
  (gear.minimizeWith body hands [oneBlueLamp]
      (mounting.add (.counts prices))).any fun (parts,total) =>
    total == 3 && (parts.resolve body.id ["left"]).any (·.id == "lamp")
#guard checkResult6

#guard (gear.assemble body hands).any (fun parts => !ready parts)
#guard (gear.assembleWhere body hands ready).any fun parts =>
  (parts.resolve body.id ["left"]).any (·.id == "bag") &&
  (parts.resolve body.id ["right"]).any (·.id == "lamp")
end AssetsExamples.SelectAssetsUnderASharedQuota
```

`assembleWhere` reserves the root ID and fills each requested slot with a direct attachment. It tries slots in the supplied order and candidates in catalog order. It checks eligibility and both directions of each pairwise relation before applying the final predicate to a complete assembly. A failed predicate sends the search back to the remaining choices. The number of complete combinations can grow exponentially. Put single-slot checks in `eligible` and pairwise checks in `relates` to prune candidates early.

`assembleWhere_spec` proves that a returned assembly has valid links, resolves every selected asset and passes the final check. By `assembleWhere_iff`, failure means duplicate catalog IDs, duplicate slots or no satisfying assignment. `AssetPlan.joined` builds the assembly from given bindings without checking them. For other kinds of assignments, use `Assignment.solveWhere` with a predicate on the selected list.

Use `assembleCounted` when the rule counts slots. Each `Assignment.CountRule` tests a slot and its proposed asset. A shared asset counts once per matching slot. Include the slot in the test to restrict the count to selected locations. To count distinct IDs, pass a final predicate using `MountQuota` with `unit := .asset`.

For each count rule, the search adds the current count to the number of remaining slots where every candidate matches. This gives a lower bound. Counting slots with at least one matching candidate gives the corresponding upper bound. If the resulting range misses the required interval, the search skips the entire branch. Other constraints may still rule out counts inside that range.

Use {name Gamelib.Assignment.CountRule.impliedBy}`Assignment.CountRule.impliedBy` to check whether existing counts and candidate rows guarantee a new count. In this catalog, the lamp is the only blue lantern, so requiring one blue lantern guarantees one item with the lamp ID. The hands alone provide no such guarantee.

A bag in exactly one hand also guarantees one lamp because each hand must hold one of the two items. Add a parcel to the catalog and the other hand could hold that parcel instead. The check uses the complement of each count and accounts for rows where the two predicates overlap or both fail.

{name Gamelib.Assignment.CountRule.accepts_of_impliedBy}`Assignment.CountRule.accepts_of_impliedBy` covers every selection of one candidate per row that meets the existing counts. Each bound can use a different rule. A true result can also mean no assignment satisfies the premises, as when a row has no candidates. Use `solveCounted` to check existence. A false result leaves the question open. The check ignores pairwise compatibility and can miss implications that require combining counts.

`Assignment.solveCounted_eq` proves that pruning returns the same first assignment as testing the counts on complete combinations with `solveWhere`. `AssetPlan.assembleCounted_spec` proves that a returned assembly meets all counts and the optional final predicate. With unique catalog IDs and slots, `none` rules out every assignment meeting those conditions.

Use `diagnoseCounts` to find which named counts conflict. Two hands can hold one lamp or two bags. Requiring both fails. When the final check `ready` already requires a lamp, the two-bag rule alone causes the conflict.

The result distinguishes duplicate catalog IDs, duplicate slots, failure even without counts (`.impossible`), a valid assembly (`.assembled`) and a nonempty list of conflicting labels (`.conflict`). The search keeps the root, slots, base constraints and final check fixed. On failure it can repeat the search once per label.

`diagnoseCounts_spec` proves that the reported labels form an infeasible sublist and every proper sublist is feasible. Input order can affect which conflict you see. Another conflict may have fewer labels.

Use `repairCounts` to keep mandatory counts and minimize the total penalty for missed preferences. In the example, skipping the lamp costs 5 and skipping the two-bag rule costs 2. When both are preferences, the solver picks a lamp and a bag. Making the two bags mandatory forces a penalty of 5.

The result contains the assembly, missed labels in input order and the total penalty. Each missed occurrence costs its full weight regardless of the shortage or excess. Zero-cost misses still appear in the list. Equal totals can have different solutions. Duplicate IDs, repeated slots or infeasible mandatory checks return `none`. The search can explore exponentially many preference subsets and assignments.

`AssetPlan.repairCounts_spec` proves the assembly passes the final check, meets all required counts and has minimum penalty across all eligible combinations. For arbitrary rows of choices, `Assignment.repairCounts` gives the same guarantee under the supplied compatibility and final checks.

Use `balanceCounts` when the size of a shortage matters. Each `Assignment.CountCost` specifies a preferred count interval, a cost per missing unit and a cost per excess unit. Counts inside the interval cost zero. The example charges 5 for a missing lamp, 1 for each extra lamp and 3 for each missing bag.

:::table +header
*
  * Contents
  * Lamp penalty
  * Bag penalty
  * Total
*
  * Two bags
  * 5
  * 0
  * 5
*
  * One lamp and one bag
  * 0
  * 3
  * 3
*
  * Two lamps
  * 1
  * 6
  * 7
:::

The first call picks one lamp and one bag. The second requires two bags, so the missing lamp costs 5. Both calls return the assembly and total cost. Duplicate catalog IDs, repeated slots or infeasible mandatory checks return `none`.

To inspect an existing selection, check the count and cost separately. A free excess can still violate a required count.

Import `Gamelib.Verification.Assignment.Optimization.Costs`.

```lean
namespace AssetsExamples.CheckLampCounts
open Gamelib.Assignment

def lamps : CountRule String := ⟨(· == "lamp"),⟨1,1,by decide⟩⟩
def price : CountCost String := ⟨lamps,5,0⟩
def power : Limit String := ⟨.additive (fun item => if item == "lamp" then 3 else 0),4⟩
def pair := ["lamp","lamp"]

#guard lamps.shortage ["bag","bag"] == 1
#guard lamps.excess pair == 1 && !lamps.accepts pair
#guard price.penalty pair == 0
#guard !power.accepts pair && power.excess pair == 2
end AssetsExamples.CheckLampCounts
```

{name Gamelib.Assignment.CountRule.accepts_iff}`CountRule.accepts_iff` requires both shortage and excess to be zero. With positive prices on both sides, {name Gamelib.Assignment.CountCost.penalty_eq_zero_iff}`CountCost.penalty_eq_zero_iff` proves that zero penalty implies acceptance and conversely. For a budget, {name Gamelib.Assignment.Limit.accepts_iff}`Limit.accepts_iff` requires only zero excess.

`Assignment.balanceCounts_spec` and `AssetPlan.balanceCounts_spec` prove that the total is minimal among all assignments passing the required counts and final check. The search keeps the first solution in input order on ties. It bounds each count using the remaining slots that must or could contribute, then skips branches whose minimum possible cost cannot improve the best result so far. In the worst case it visits every combination.

### Combine mounting costs and quotas
%%%
tag := "assets-combine-mounting-costs-and-quotas"
%%%

The example requires one blue lamp. Mounting it on the right costs four extra units. The left hand has no mounting charge, so the cheapest assembly places the lamp there and pays three units for the missing second bag.

`AssetPlan.minimizeWith` checks the same slot, catalog, count and final assembly requirements as `balanceCounts`. `Assignment.minimizeWith` works on arbitrary candidate rows. Both return the first minimum in search order. Their `minimizeWith_spec` theorems prove that the reported score is minimal.

- `Objective.additive` charges each selected occurrence. Its lower bound includes the cheapest remaining choice in each unfilled row.
- `Objective.counts` charges for missing and excess units.
- `Objective.shared` charges once per resource key across the selection.
- `Objective.ofScore` prices a complete selection, for example by comparing the final layout to a reference. Its lower bound is zero.
- `Objective.add` sums two scores and their lower bounds.

A custom `Objective` supplies a score, a lower bound and a proof that the bound holds for every completion. The bound receives the selected prefix in reverse order and the remaining rows after compatibility filtering. Better bounds can skip more combinations. The search can still visit every complete assignment.

See the example in {ref "assets-select-assets-under-a-shared-quota"}[Select assets under a shared quota].

### Charge once for shared resources
%%%
tag := "assets-charge-once-for-shared-resources"
%%%

A menu needs a confirm sound and a cancel sound. The standalone clips cost four units each. The alternate clips use one shared bank that costs six units. Both choices in each row also use a common mixer that costs one unit.

Import `Gamelib.Verification.Assignment.Shared`, `Gamelib.Verification.Assignment.Optimization.Minimum`.

```lean
namespace AssetsExamples.ChargeOnceForSharedResources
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
private def checkResult1 : Bool :=
  (Assignment.minimizeWith (fun _ _ => true) clips [] memory).any fun (chosen,total) =>
    chosen.map Prod.fst == ["confirm-alt","cancel-alt"] &&
      Assignment.sharedKeys Prod.snd chosen == ["mixer","bank"] && total == 7
#guard checkResult1

def threeKeys : Assignment.Limit Clip := .distinct Prod.snd ⟨3,3,by decide⟩
private def checkResult2 : Bool :=
  (Assignment.minimizeWithin (fun _ _ => true) clips [] [threeKeys] memory).any
    fun (chosen,total) => Assignment.sharedKeys Prod.snd chosen == ["mixer","a","b"] && total == 9
#guard checkResult2
end AssetsExamples.ChargeOnceForSharedResources
```

`Objective.shared` charges each resource key once across the whole selection, including keys repeated within an item. Supply a stable key and one price per resource. The example assumes that the two sounds stay loaded together. If each occurrence also needs its own buffer, add an `Objective.additive` charge for that buffer.

`Limit.distinct` sets an inclusive range for the number of keys. Requiring three keys excludes the two clips that share the bank. The solver drops a branch if selected and forced keys exceed the maximum or if all remaining candidates together cannot supply enough keys. Each row contributes at most the largest number of new keys offered by one candidate. The solver also checks this upper bound. Both bounds can still overestimate the number of keys when choices in different rows conflict.

`sharedKeys` lists the selected keys in order of first use. `forcedKeys` finds keys common to every candidate of at least one nonempty row. With nonempty rows, `mem_forcedKeys_iff` proves that these are exactly the keys used by every independent selection. Extra constraints can force more keys. The search combines forced keys with those already selected to bound the cost of each branch.

For assets that enter and leave memory, {ref "transitions-memory-over-time"}[compare peak and cumulative memory] or {ref "transitions-loading-costs"}[price repeated loads]. To schedule preparation around an audio cue, {ref "transitions-schedule-a-cut-under-audio-and-memory-limits"}[check both budgets together].

### Keep several budgets while minimizing delay
%%%
tag := "assets-keep-several-budgets-while-minimizing-delay"
%%%

A transition can preload its textures to reduce delay. The fastest variant uses too much texture memory. The next variant plays too many voices. The third reaches both limits exactly. The fourth is cheaper to run but takes another tick.

Import `Gamelib.Verification.Residency.Memory`, `Gamelib.Verification.Assignment.Limits`.

```lean
namespace AssetsExamples.KeepSeveralBudgetsWhileMinimizingDelay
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

private def checkResult1 : Bool :=
  Assignment.diagnoseLimits (fun _ _ => true) [variants] [] cap
    [.memory,.storage,.voices,.delay] matches .conflict [.memory,.voices,.delay]
#guard checkResult1
private def checkResult2 : Bool :=
  Assignment.diagnoseLimits (fun _ _ => true) [variants] [] cap
    [.memory,.voices] matches .assigned _
#guard checkResult2
private def checkResult3 : Bool :=
  Assignment.diagnoseLimits (fun _ _ => true) [variants] [] cap
    [.memory] (fun xs => xs.isEmpty) matches .impossible
#guard checkResult3

def unitPrice : Budget → Nat
  | .memory => 1
  | .delay => 3
  | _ => 0

private def checkResult4 : Bool :=
  Assignment.repairLimits (fun _ _ => true) [variants] [] cap unitPrice
    [.voices,.storage] [.memory,.delay] matches some ([⟨8,1,0⟩],[(.memory,2)],2)
#guard checkResult4
private def checkResult5 : Bool :=
  Assignment.repairLimits (fun _ _ => true) [variants] [] cap unitPrice
    [.memory,.voices,.storage] [.delay] matches some ([⟨4,1,3⟩],[(.delay,1)],3)
#guard checkResult5
#guard (Assignment.repairLimits (fun _ _ => true) [variants] [] cap unitPrice
  [.memory,.voices,.delay] []).isNone

def charge : Budget → Charge
  | .memory => (Charge.fixed 1).add (.blocks 4 5)
  | .delay => .tiered [(1,3)] 8
  | _ => .linear 0

private def checkResult6 : Bool :=
  Assignment.repairLimitsWith (fun _ _ => true) [variants] [] cap charge
    [.voices,.storage] [.memory,.delay] matches some ([⟨4,1,3⟩],[(.delay,1)],3)
#guard checkResult6
#guard (charge .memory).cost 2 == 6
#guard (charge .memory).cost 5 == 11
#guard (charge .delay).cost 2 == 11
end AssetsExamples.KeepSeveralBudgetsWhileMinimizingDelay
```

Each `Assignment.Limit` pairs a measure with an inclusive maximum. Only the final objective determines which feasible assignment wins. Each variant here uses its own texture. For several slots, give different textures distinct keys even when they have the same size.

The solver checks each limit's lower bound before exploring a branch and its exact score at the end. It keeps the best feasible selection and its cost together. When that cost reaches the lower bound for a partial selection, the solver skips all remaining alternatives for the next slot. The first minimum in candidate order wins ties.

`Assignment.minimizeWithin_spec` proves feasibility and minimum cost, or that no assignment fits. `AssetPlan.minimizeWithin` applies these checks to direct attachments. A duplicate catalog ID or slot also yields `none` there. Pass an empty list of limits to recover `minimizeWith`.

### Compare the cost of slot alternatives
%%%
tag := "assets-compare-the-cost-of-slot-alternatives"
%%%

Two sleeves must use the same fabric. Each catalog entry gives a per-sleeve cost. The budget covers both sleeves.

Import `Gamelib.Presentation.Selection.Budgets`, `Gamelib.Presentation.Selection.Preferences`.

```lean
namespace AssetsExamples.CompareTheCostOfSlotAlternatives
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

private def checkResult1 : Bool :=
  assemblies.any fun results =>
    (results.map fun (id,parts,total) =>
      (id,(parts.resolve coat.id ["right"]).map Asset.id,total)) ==
      [("linen",some "linen",4),("cotton",some "cotton",4),("wool",some "wool",6)]
#guard checkResult1

#guard sleeves.optimalIds coat ["left","right"] [] [⟨cost,6⟩] cost ==
  some (4,[("left",["linen","cotton"]),("right",["linen","cotton"])])

private def checkResult2 : Bool :=
  match sleeves.classifyMinimum coat ["left","right"] [] [⟨cost,6⟩] cost with
    | some (.multiple xs ys) =>
      xs.map (fun b => b.2.id) == ["linen","linen"] &&
      ys.map (fun b => b.2.id) == ["cotton","cotton"]
    | _ => false
#guard checkResult2

def choose (r : String × String) : AssetPlan.Requirement String String Nat :=
  .atSlot r.1 (fun a => a.id == r.2)

def checkRequests := sleeves.requestCost choose coat ["left","right"] [] [⟨cost,6⟩] cost

private def checkResult3 : Bool :=
  checkRequests [("left","cotton")] matches some (.priced 4 _ 4 [])
#guard checkResult3
private def checkResult4 : Bool :=
  checkRequests [("left","wool")] matches some (.priced 4 _ 6 [("left","wool")])
#guard checkResult4
private def checkResult5 : Bool :=
  checkRequests [("left","linen"),("right","cotton")] matches
    some (.conflict [("left","linen"),("right","cotton")])
#guard checkResult5
end AssetsExamples.CompareTheCostOfSlotAlternatives
```

Each number is the minimum cost of the whole assembly with that ID in the requested slot. Switching the left sleeve to wool forces the right sleeve to change too. Silk would cost ten and exceeds the budget. A missing slot, duplicate slot or duplicate catalog ID gives `none`. A valid request with no feasible assembly gives `some []`.

`Assignment.cheapestKeys` keeps all ties in list order. A single cheapest ID means every minimum-cost assembly uses that ID in this slot. Choices from separate slots may require different assemblies, so check compatibility before combining them.

Use `AssetPlan.optimalIds` to get the minimum cost and every slot's alternatives together. It returns slots in request order and IDs in catalog order. A slot with one ID is fixed across all minimum-cost assemblies. Both sleeves above allow linen and cotton, but a linen left sleeve still requires a linen right sleeve. Duplicate IDs, repeated slots and infeasible constraints all give `none`.

Use `AssetPlan.requestCost` to check several requests together. Cotton keeps the total at four. Wool raises it to six. The two different fabrics conflict because the sleeves must match. The same check accepts directed `Requirement.between` rules. Duplicate catalog IDs, repeated slots and invalid slot references give `none`. See {ref "modeling-explain-the-cost-of-combined-requests"}[request costs] for the meaning of each result.

Use `AssetPlan.classifyMinimum` to check whether the entire list of asset IDs is fixed at minimum cost. The example returns two lists of slot bindings, one for linen and one for cotton. Wool meets the budget but costs more. A unique minimum gives `some (.unique bindings)`. Infeasible constraints give `some .impossible`, while duplicate catalog IDs or repeated slots give `none`.

Use `AssetPlan.assembliesById` when you need the other slots too. Each entry holds the requested ID, one complete assembly and its cost. The search keeps the first minimum for each ID in candidate order. `assembliesById_sound` proves that the requested slot resolves to that ID and every other binding resolves to its selected asset. `assembliesById_costs` proves that dropping the assemblies gives exactly the list from `minimumById`.

For other assignments, `Assignment.minimumByKey` groups candidates at a zero-based row by a key you supply. It runs one constrained search per distinct key, keeping the original count rules, limits and final predicate. `mem_minimumByKey` and `AssetPlan.minimumById_spec` prove that each reported cost is attainable and minimal for its key. Use `Assignment.solutionsByKey` to keep the full selection for each key.

### Isolate conflicting budgets
%%%
tag := "assets-isolate-conflicting-budgets"
%%%

In the example, every pair of the memory, voice and delay limits admits a variant. All three together exclude every variant. The storage limit permits all four, so it drops out of the conflict.

Pass labels and a function from labels to limits to `Assignment.diagnoseLimits`. A successful result gives one feasible assignment. Use `minimizeWithin` to optimize it. The diagnostic keeps compatibility, required counts and the final predicate fixed throughout the search.

- `.impossible` means the fixed rules fail even with no limits.
- `.conflict core` gives a nonempty sublist of the labels that fails on its own. Every proper sublist of that core is feasible. Label order can change which conflict appears. Other limits outside the core may still conflict.

`AssetPlan.diagnoseLimits` checks duplicate catalog IDs and duplicate slots before searching. On success it returns an assembled asset. Both `diagnoseLimits_spec` theorems prove the conflict and feasibility guarantees. Isolating a conflict can require one additional search per label.

See the example in {ref "assets-keep-several-budgets-while-minimizing-delay"}[Keep several budgets while minimizing delay].

### Price the smallest budget increases
%%%
tag := "assets-price-the-smallest-budget-increases"
%%%

Keep the voice and storage limits fixed. Raising the memory limit from six to eight costs two units. Allowing a third tick of delay costs three. The first call to `repairLimits` selects the faster variant and reports a memory increase of two. Fixing memory as well leaves only the delay increase.

Pass the fixed labels first, followed by the flexible labels. `Assignment.repairLimits` returns the selection, the positive increases in flexible label order and their total price. `AssetPlan.repairLimits` returns the assembled parts with the same report. An increase is the amount to add to a cap. A free increase still appears in the report. Repeated flexible labels incur repeated charges.

`Limit.excess_le_iff` proves that each increase is the smallest one that admits the selected combination. Both `repairLimits_spec` theorems prove that no other eligible selection and sufficient increases cost less. The result minimizes total price. Depending on the prices, several small increases can cost less than changing a single cap. For a combined objective, add `Objective.overages` to another cost with `Objective.add`.

See the example in {ref "assets-keep-several-budgets-while-minimizing-delay"}[Keep several budgets while minimizing delay].

### Charge for blocks and tiers
%%%
tag := "assets-charge-for-blocks-and-tiers"
%%%

The last example changes the optimal choice. Memory costs one setup unit plus five units for each started block of four. Increasing memory by two costs six. The first extra tick costs three, so the solver now chooses the delay increase.

Use `repairLimitsWith` on an assignment or asset plan to supply a `Charge` per label. The report still lists the minimum extra quantities needed. A block charge rounds the bill up without rounding the reported quantity.

- `Charge.fixed fee` charges once for a positive quantity.
- `Charge.linear price` multiplies the quantity by the unit price.
- `Charge.blocks width price` charges for each started block. The width must be positive.
- `Charge.tiered [(2,3),(4,1)] 5` charges three each for the first two units, one each for the next four and five each thereafter. Tier widths count units within that tier.
- `Charge.add` combines two charges on the same quantity.

Custom charges must prove zero cost at zero and a nondecreasing total cost. Unit prices can fall between tiers. A discount that lowers the total bill when quantity increases violates the assumption behind `repairLimitsWith_spec`.

See the example in {ref "assets-keep-several-budgets-while-minimizing-delay"}[Keep several budgets while minimizing delay].

## Identify conflicting asset rules
%%%
tag := "assets-identify-conflicting-asset-rules"
%%%

A costume has two ribbons. The left ribbon must be blue, the right ribbon must be red, and the two ribbons must match. Each pair of requirements works. All three together fail. A fourth request for silk has no bearing on the conflict.

Import `Gamelib.Presentation.Selection.Preferences`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.IdentifyConflictingAssetRules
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

private def checkResult1 : Bool :=
  match ribbons.diagnose rule ["left","right"]
      [.blueLeft,.silkLeft,.redRight,.matchColors] with
    | .conflict core => core == [.blueLeft,.redRight,.matchColors]
    | _ => false
#guard checkResult1

#guard (ribbons.constrain rule [.redRight,.matchColors]).viableIds
  ["left","right"] "left" == some ["rose"]

def penalty : Request → Nat
  | .blueLeft => 2
  | .redRight => 7
  | _ => 1

private def checkResult2 : Bool :=
  match ribbons.repair rule penalty ["left","right"]
      [.matchColors] [.blueLeft,.redRight,.silkLeft] with
    | some (bs,unmet,total) =>
      bs.map (fun b => b.2.id) == ["rose","rose"] &&
      unmet == [.blueLeft] && total == 2
    | none => false
#guard checkResult2
end AssetsExamples.IdentifyConflictingAssetRules
```

Use `AssetPlan.diagnose` to keep every slot and base condition fixed. It checks duplicate catalog IDs, duplicate slots, then the first request with an unknown slot or a relation from a slot to itself. A valid request list yields a selection, an impossible base plan or a conflict among the requests.

`diagnose_sound` proves that every proper sublist of the reported conflict works. Other conflicts can remain in the full list. Request order can change which conflict appears. The search can try one additional selection per request.

Use `constrain` to pass a revised plan to selection or assembly. It assumes the same slot names you validated with `diagnose`. An absent slot never triggers its predicate.

Use `repair` when some requests can yield. The example requires matching colors. Giving up blue costs 2 and giving up red costs 7, so both slots get the red ribbon. `repair_spec` proves that the selection meets every hard requirement and minimizes the total penalty across all such selections.

The result lists unmet preferences in input order. Repeated preferences count separately, including entries with zero cost. Ties favor satisfying earlier preferences. Invalid slot references, duplicate identifiers or infeasible hard requirements yield `none`. Use `diagnose` to check the hard requirements and `Requirement.valid` to check each preference.

`Preference.minimize` also works with a custom solver. Each search step first tries all remaining preferences together. If that fails, the solver checks each preference against the current requirements. It adds the cost of every impossible preference once per occurrence and branches on the first remaining choice. It skips relaxing that choice when the penalty alone would meet or exceed the cost of keeping it. The worst case takes exponentially many solver calls. To use `minimize_spec`, prove `Preference.SolverSpec` for the supplied solver, base condition and request predicate.

# Nested assets and revisions
%%%
tag := "assets-nested-assets-and-revisions"
%%%

## Assemble nested assets
%%%
tag := "assets-assemble-nested-assets"
%%%

Two lamps use the same frame asset. The left lamp has a blue lens and the right one has an amber lens. Each instance has its own children because the mounting path identifies the instance.

Import `Gamelib.Presentation.Hierarchy.Optimization`, `Gamelib.Verification.Assignment.Shared`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.AssembleNestedAssets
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
private def checkResult1 : Bool :=
  match plan.assembleTree paths with
    | .built parts =>
      (plan.auditTree paths parts.reverse).isEmpty &&
      (parts.source [left,lens]).map Asset.id == some "cool" &&
      (parts.source [right,lens]).map Asset.id == some "warm"
    | _ => false
#guard checkResult1
private def checkResult2 : Bool :=
  match plan.assembleTree [[],[left,lens]] with
    | .missingPath [left] => true
    | _ => false
#guard checkResult2

abbrev Binding := List Slot × Asset String Model

def options := {plan with catalog := stock ++ [(⟨"compact","",⟨"glass",(),blue⟩⟩ : Asset String Model)]}
def memory : Assignment.Objective Binding :=
  .shared (fun b => [b.2.id]) (fun id => if id == "cool" then 4 else 1)
def qualityLoss : Assignment.Objective Binding :=
  .additive fun b => if b.2.id == "compact" then 1 else 0

def build (budget : Nat) := options.minimizeTree paths qualityLoss [] [⟨memory,budget⟩]

#guard (build 7).map Prod.snd == some 0
private def checkResult3 : Bool :=
  (build 4).any fun (parts,loss) =>
    loss == 1 && (parts.source [left,lens]).map Asset.id == some "compact" &&
      (options.auditTree paths parts).isEmpty
#guard checkResult3
#guard (build 3).isNone

def singleLamp := AssetPlan.completePaths [[left,lens]]
def layouts := AssetPlan.pathLayouts [[left,lens]] [[right,lens]]
#guard layouts == [[[],[left],[left,lens],[right],[right,lens]],singleLamp]
def chooseLayout (budget : Nat) :=
  options.minimizeTrees layouts qualityLoss [] [⟨memory,budget⟩]

#guard (chooseLayout 7).map Prod.fst == layouts.head?
private def checkResult4 : Bool :=
  (chooseLayout 6).any fun (ps,parts,loss) =>
    ps == singleLamp && loss == 0 && (options.auditTree ps parts).isEmpty
#guard checkResult4
#guard (chooseLayout 2).isNone

def noAmberLens := {options with catalog := options.catalog.filter (·.id != "warm")}
def inStock := noAmberLens.feasibleLayouts [[left,lens]] [[right,lens]]
#guard inStock == [singleLamp]
#guard (noAmberLens.minimizeTrees inStock qualityLoss).map Prod.fst == some singleLamp
end AssetsExamples.AssembleNestedAssets
```

Include the root `[]` and every intermediate path exactly once. Paths can appear in any order. The search checks for a missing root first, then missing parents in input order, duplicate catalog IDs and duplicate paths. A `.conflict` lists incompatible selection requirements. That sublist can omit parents because it describes a conflict among choices.

`assembleTree_iff` proves that a tree exists exactly when the paths are complete, both sets of identifiers are unique and the selection is feasible. `assembleTree_sound` proves structural validity, preservation of the path list and recovery of every chosen source asset. Use `parts.source path` to retrieve the original ID and payload. In the underlying assembly the instance ID is the full path and the content is the original asset. For example, `Assembly.resolve parts [] [left]` returns the left instance.

## Select catalog parts with relative mount rules
%%%
tag := "assets-select-catalog-parts-with-relative-mount-rules"
%%%

Both hands use the same lantern model. Each instance needs a blue pane. The catalog offers a cheaper amber pane, so cost alone would choose the wrong color.

Import `Gamelib.Presentation.Hierarchy.Groups`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.SelectCatalogPartsWithRelativeMountRules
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
private def checkResult1 : Bool :=
  (plan.minimizeGroupedTree VisualRule.accepts [lamps] paths price).any fun (parts,total) =>
    total == 7 && (parts.auditSourceGroups VisualRule.accepts [lamps]).isEmpty &&
      (parts.source ["left","window"]).map Asset.id == some "cool" &&
      (parts.source ["right","window"]).map Asset.id == some "cool"
#guard checkResult1
end AssetsExamples.SelectCatalogPartsWithRelativeMountRules
```

Use `[]` for the root instance. In `Hierarchy.acceptsGroups`, rules inspect the source asset, so `.id "lamp"` refers to the catalog ID. The quota counts distinct source IDs with `.asset` and distinct matching paths with `.path`. A path is a pair of a root and a relative path. For example, `⟨[],["left","window"]⟩` and `⟨["left"],["window"]⟩` count as two paths and one asset when both resolve to the same pane. Repeating either pair adds nothing. Both choices check the details at every matched position. Here the layout and eligibility rules require both hands to carry lanterns. The quota alone would also allow a single lantern.

`minimizeGroupedTree` first checks the layout. A missing window or a child attached to a pane excludes the lantern at that position. Other assets can still fill the position if their own rules allow it. The solver checks brass when it considers a lantern and checks blue when it pairs the lantern with a pane. During search, `groupLimits` applies a distinct-key limit for each quota. The solver checks the full group again on the finished assembly. `minimizeGroupedTree_spec` proves minimum cost against the original plan with all group rules and any extra `accept` predicate.

For a fixed layout, use `plan.screenLayout VisualRule.accepts [lamps] paths` with `rebuildWithin`. For multiple layouts, use `plan.screenGroups VisualRule.accepts [lamps]` with `minimizeTrees` or `rebuildLayouts`. A missing path in one layout may exist in another. In both cases add `AssetPlan.groupLimits VisualRule.accepts [lamps]` to `limits` for early quota checks and pass `AssetPlan.Hierarchy.acceptsGroups VisualRule.accepts [lamps]` as `accept`. Screening alone skips the final group check.

To diagnose a supplied hierarchy, use `auditSourceGroups` for group failures and `auditTree` for catalog and layout consistency. Failure IDs in the group report are instance paths.

For other assembly types, `Assembly.auditGroupsBy` takes a key function on instance IDs. Only distinct-asset counts use that key. `auditGroupsBy_iff` characterizes a clean report and `auditGroupsBy_resolves` proves detail resolution for each match.

## Check a nested rule across alternative layouts
%%%
tag := "assets-audit-tree-rule"
%%%

A courier carries a lantern. The full layout mounts a lens under the lantern. A compact layout omits it. A palette rule excludes amber lenses, but the compact layout still fails the requirement that a blue lens be present.

Import `Gamelib.Presentation.Hierarchy.Diagnosis`.

```lean
namespace AssetsExamples.AuditTreeRule
open Gamelib

def plan : AssetPlan String (List String) String where
  catalog := [⟨"courier","","body"⟩,⟨"lantern","","lamp"⟩,
              ⟨"glass","","blue"⟩,⟨"resin","","amber"⟩]
  eligible path a := match path with
    | [] => a.id == "courier"
    | ["hand"] => a.id == "lantern"
    | ["hand","lens"] => a.id == "glass" || a.id == "resin"
    | _ => false

def compact := [[],["hand"]]
def full := compact ++ [["hand","lens"]]
def color (name : String) (a : Asset String String) := a.content == name
def palette (_ : Unit) : AssetPlan.TreeRules String String String String where
  counts := [⟨fun b => color "amber" b.2,⟨0,0,by decide⟩⟩]

def hasBlue (h : AssetPlan.Hierarchy String String String) :=
  (h.source ["hand","lens"]).any (color "blue")

def audit (layouts : List (List (List String))) :=
  plan.auditTreeRule color palette [()] layouts hasBlue

private def examples : Bool :=
  match audit [compact,full], audit [full], audit [compact] with
  | .mixed pass fail, .always _, .never _ =>
    pass.paths == full && fail.paths == compact &&
    (pass.parts.source ["hand","lens"]).map Asset.id == some "glass" &&
    (fail.parts.source ["hand","lens"]).isNone
  | _, _, _ => false
#guard examples

inductive Requirement where
  | lens | noAmber | lamp | blueGlass | noLens
  deriving DecidableEq

def requirements : Requirement → AssetPlan.TreeRules String String String String
  | .lens => { counts := [⟨fun b => b.1 == ["hand","lens"],⟨1,1,by decide⟩⟩] }
  | .noAmber => palette ()
  | .noLens => { counts := [⟨fun b => b.1 == ["hand","lens"],⟨0,0,by decide⟩⟩] }
  | .blueGlass => { counts := [⟨fun b => b.2.id == "glass",⟨1,1,by decide⟩⟩] }
  | .lamp => { counts := [⟨fun b => b.2.id == "lantern",⟨1,1,by decide⟩⟩] }

#guard !AssetPlan.validLayout [["hand"]]
#guard (plan.findTree? color requirements [.lamp] [[["hand"]],compact,full]).any fun x =>
  x.paths == compact &&
    AssetPlan.TreeRules.missed color requirements [.lens,.lamp,.blueGlass,.lens] x.parts ==
      [.lens,.blueGlass,.lens]
#guard (plan.findTree? color requirements [.blueGlass] [compact,full]).map (·.paths) == some full

def explain (labels : List Requirement) :=
  plan.explainTreeRule color requirements labels [compact,full] hasBlue

#guard explain [.lens,.lamp,.noAmber] == some (true,[.lens,.noAmber])
#guard explain [.lens] == none
#guard explain [.noAmber] == none

def counterexample (labels : List Requirement) :=
  match plan.auditTreeRule color requirements labels [compact,full] hasBlue with
  | .mixed _ fail => some fail
  | _ => none

#guard (counterexample [.lens]).any fun x =>
  (x.parts.source ["hand","lens"]).any (color "amber")
#guard (counterexample [.noAmber]).any fun x => x.paths == compact

def labels : List Requirement := [.blueGlass,.lens,.noAmber,.lamp]
def price : Requirement → Nat
  | .blueGlass => 5
  | _ => 1

#guard plan.minimumTreeExplanation color requirements labels [compact,full] hasBlue ==
  some (true,[.blueGlass])
#guard plan.minimumTreeExplanation color requirements labels [compact,full] hasBlue price ==
  some (true,[.lens,.noAmber])

def compactOnly (p : AssetPlan.Hierarchy String String String) :=
  (p.source ["hand","lens"]).isNone

def hasLens (p : AssetPlan.Hierarchy String String String) := !compactOnly p
def allowed (p : AssetPlan.Hierarchy String String String) := compactOnly p || hasBlue p
def changeCost (l : Requirement) := if l == .noLens then 1 else 2
def choose (keep : List (AssetPlan.Hierarchy String String String → Bool)) :=
  plan.enforceTreeRule color requirements [.lamp] [.noLens,.noAmber] [compact,full]
    allowed changeCost (keep := keep)

#guard choose [] == some [.noLens]
#guard choose [compactOnly,hasLens] == some [.noAmber]
#guard plan.enforceTreeRule color requirements [.lamp] labels [compact,full] hasBlue price ==
  some [.lens,.noAmber]
#guard plan.enforceTreeRule color requirements [.lamp] labels [compact,full] hasBlue price
  (keep := [compactOnly]) == none

inductive Model where
  | compact | full | anyModel
  deriving DecidableEq

def protect : Model → AssetPlan.Hierarchy String String String → Bool
  | .compact => compactOnly
  | .full => hasLens
  | .anyModel => fun _ => true

def diagnose (options : List Requirement) (models : List Model) :=
  plan.diagnoseEnforcement color requirements [.lamp] options [compact,full] allowed protect models

private def diagnosisExamples : Bool :=
  let both := [Model.compact,.anyModel,.full]
  match diagnose [.noLens,.blueGlass] both, diagnose [.lens] [], diagnose [.noAmber] both with
  | .conflict core, .insufficient passing, .enforced added =>
    core == [.compact,.full] && allowed passing.parts && added == [.noAmber]
  | _, _, _ => false
#guard diagnosisExamples
def previews (added : List Requirement) :=
  plan.treeCaseExamples color requirements ([.lamp] ++ added) [compact,full]
    protect [.compact,.full]

def previewPaths (added : List Requirement) :=
  (previews added).map fun rows => rows.map fun (key,x) => (key,x.map AssetPlan.TreeExample.paths)

#guard (choose [compactOnly,hasLens] >>= previewPaths) ==
  some [(.compact,some compact),(.full,some full)]
#guard previewPaths [.noLens] == some [(.compact,some compact),(.full,none)]
#guard (previews [.noAmber]).any fun rows =>
  rows.any fun (key,x) => key == .full && x.any fun y =>
    (y.parts.source ["hand","lens"]).map Asset.id == some "glass"
def compareModels (old new : List Requirement) :=
  plan.compareTreeRules color requirements old new [compact,full]

#guard (compareModels [.noLens] [.blueGlass]).any fun change =>
  change.lost.any (fun row => row.1.paths == compact && row.2 == [.blueGlass]) &&
  change.gained.any (fun row => hasBlue row.1.parts && row.2 == [.noLens])

#guard (compareModels [.blueGlass] [.lens,.noAmber]).any fun change =>
  change.lost.isNone && change.gained.isNone
end AssetsExamples.AuditTreeRule
```

Use {name Gamelib.AssetPlan.findTree?}`AssetPlan.findTree?` when you need one assembly. It skips the layout missing its root and picks the compact model for the lamp. Requiring blue glass forces the full model. {name Gamelib.AssetPlan.findTree?_spec}`AssetPlan.findTree?_spec` proves that no earlier layout admits a solution. A result of `none` rules out every admitted assembly. It gives no reason for failure.

{name Gamelib.AssetPlan.auditTreeRule}`AssetPlan.auditTreeRule` checks duplicate catalog IDs first. It then rejects the first layout with a missing root, missing parent or duplicate path. Each witness includes its layout and mounted instances. Use the optional final predicate to restrict admission independently of the rule under test.

{name Gamelib.AssetPlan.auditTreeRule_spec}`AssetPlan.auditTreeRule_spec` covers all admitted bindings across the supplied layouts, including group, count and budget restrictions. Both uniform verdicts require a witness. An empty list of layouts yields `.infeasible` for a valid catalog. To investigate a single infeasible layout, {ref "assets-isolate-conflicting-assembly-rules"}[check its labeled rules].

## Explain a uniform verdict
%%%
tag := "assets-explain-tree-rule"
%%%

In the {ref "assets-audit-tree-rule"}[courier example], the lantern requirement adds nothing because both layouts already include the lantern. Requiring a lens and excluding amber together guarantee blue. Removing the color restriction allows an amber lens. Removing the lens requirement allows the compact layout.

{name Gamelib.AssetPlan.explainTreeRule}`AssetPlan.explainTreeRule` returns the verdict and one sufficient sublist of labels. An empty sublist means the fixed assumptions alone determine the verdict. A result of `none` means there is no uniform verdict. Use `auditTreeRule` to distinguish mixed outcomes, infeasibility and input errors.

{name Gamelib.AssetPlan.explainTreeRule_spec}`AssetPlan.explainTreeRule_spec` proves that every proper sublist of the explanation admits an opposite example. Run the audit on that shorter list to retrieve both examples. Label order can affect which explanation survives. Another explanation may use fewer labels.

## Choose the cheapest explanation
%%%
tag := "assets-minimum-tree-explanation"
%%%

In the {ref "assets-audit-tree-rule"}[courier example], requiring the glass asset alone guarantees a blue lens. Assigning that label a cost of five makes the two general rules cheaper. Requiring a lens and excluding amber costs two.

{name Gamelib.AssetPlan.minimumTreeExplanation}`AssetPlan.minimumTreeExplanation` chooses the fewest labels by default. Supply a natural number cost per label to minimize their sum first. Equal costs favor fewer labels. Remaining ties favor skipping the earliest differing input label. The result preserves input order.

{name Gamelib.AssetPlan.minimumTreeExplanation_spec}`AssetPlan.minimumTreeExplanation_spec` compares the result with every sufficient sublist of the original labels. The search discards a branch when even keeping all remaining labels admits a counterexample. It can still take exponential time. Use {ref "assets-explain-tree-rule"}[deletion] when any irreducible explanation will do.

## Add rules while preserving loadout choices
%%%
tag := "assets-enforce-tree-rule"
%%%

In the {ref "assets-audit-tree-rule"}[courier example], the artist allows a missing lens or a blue one. Omitting the lens costs one unit and removes the full layout. Excluding amber costs two units and preserves both layouts. Passing `[compactOnly,hasLens]` as `keep` selects the second change. Requiring a blue lens on every model while preserving a model without a lens has no solution.

{name Gamelib.AssetPlan.enforceTreeRule}`AssetPlan.enforceTreeRule` keeps the required labels and returns only the additions. Each protected predicate must hold for at least one surviving assembly. Different assemblies can satisfy different predicates. At least one assembly must survive even with an empty protection list. The optional admission predicate restricts the entire search.

{name Gamelib.AssetPlan.enforceTreeRule_spec}`AssetPlan.enforceTreeRule_spec` proves that the result minimizes added cost, then the number of additions. Omitting costs selects the fewest additions. A result of `some []` means the required labels already suffice. For a valid catalog and layouts, `none` rules out every candidate sublist. Invalid inputs also return `none`. Use `auditTreeRule` to check for duplicate IDs or malformed layouts. The search can take exponential time in the number of candidates.

## Compare all permitted assemblies before and after a change
%%%
tag := "assets-compare-tree-rules"
%%%

In the {ref "assets-audit-tree-rule"}[courier example], replacing the ban on lenses with a blue glass requirement removes the compact model and admits a full model. Replacing the glass requirement with a lens requirement and a ban on amber preserves every assembly in this catalog.

Use {name Gamelib.AssetPlan.compareTreeRules}`AssetPlan.compareTreeRules` with the old and new label lists. Keep the catalog, label definitions, layouts and optional admission check fixed. Duplicate catalog IDs or an invalid layout give an outer `none`. Otherwise, inspect `lost` for one assembly that only the old rules admit and `gained` for one that only the new rules admit. Each example lists all labels that reject it on the other side, including duplicates in input order.

{name Gamelib.AssetPlan.compareTreeRules_spec}`AssetPlan.compareTreeRules_spec` proves that an empty `lost` field guarantees every previously allowed assembly still works. If both fields are empty, the two lists admit the same assemblies. Both sets can be empty. Use {ref "assets-audit-tree-rule"}[a rule audit] to verify that a model exists.

The search skips a direction when the other list only uses labels already required on this side. For each layout, it also skips the search if the only new restrictions are counts that {ref "assets-select-assets-under-a-shared-quota"}[follow from candidate rows and existing counts]. Otherwise it can visit every eligible assembly to rule out a difference.

## Preview each loadout after a rule change
%%%
tag := "assets-tree-case-examples"
%%%

Pass the required labels and the proposed additions together to {name Gamelib.AssetPlan.treeCaseExamples}`AssetPlan.treeCaseExamples`. In the {ref "assets-audit-tree-rule"}[courier example], excluding amber leaves a compact model and a full model with the glass lens. Removing all lenses leaves the compact preview intact and gives `none` for the full model.

You get one row per case in input order, including repeated cases. Each search stops at the first layout with a matching assembly. Two cases can use the same assembly. The outer result is `none` for duplicate catalog IDs or any invalid layout. With valid inputs, an empty case list gives `some []` even when no assembly exists.

{name Gamelib.AssetPlan.treeCaseExamples_spec}`AssetPlan.treeCaseExamples_spec` proves that each preview meets its case, all labels and the admission check. A missing preview rules out a match across all supplied layouts. Use {ref "assets-audit-tree-rule"}[a rule audit] to check whether every assembly passes.

## Diagnose a failed rule change
%%%
tag := "assets-diagnose-enforcement"
%%%

In the {ref "assets-audit-tree-rule"}[courier example], removing every lens saves the compact model. Requiring blue glass saves the full model. Neither change keeps both models, and combining them leaves no model. The conflict names the compact and full models. It drops the redundant request for any model. Adding the option to exclude amber solves the conflict.

{name Gamelib.AssetPlan.diagnoseEnforcement}`AssetPlan.diagnoseEnforcement` reports duplicate IDs or an invalid layout before searching. With valid inputs, `.infeasible` means no assembly meets the fixed requirements. A `.noPassing` result includes a failing assembly and means every eligible assembly fails. An `.insufficient` result includes a passing assembly, but no candidate subset can enforce the rule even without protected cases.

{name Gamelib.AssetPlan.diagnoseEnforcement_spec}`AssetPlan.diagnoseEnforcement_spec` proves that a reported conflict has no solution on its own and every proper sublist has a solution. Another conflict can survive outside that sublist. On success, `.enforced` returns the same additions as {ref "assets-enforce-tree-rule"}[the minimum-cost search].

## Isolate conflicting assembly rules
%%%
tag := "assets-isolate-conflicting-assembly-rules"
%%%

Two lights share a memory budget. The left light must be blue, at least one must be amber, and the budget covers only one distinct color. Any two of these requirements can hold together.

Import `Gamelib.Presentation.Hierarchy.Repair`.

```lean
namespace AssetsExamples.IsolateConflictingAssemblyRules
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
private def checkResult1 : Bool :=
  match plan.diagnoseTree check paths rules [bothLights,leftBlue,amber,memory] with
    | .conflict labels => labels == [leftBlue,amber,memory]
    | _ => false
#guard checkResult1
private def checkResult2 : Bool :=
  match plan.diagnoseTree check paths rules [leftBlue,amber] with
    | .built parts => (parts.source [1]).map Asset.id == some "amber"
    | _ => false
#guard checkResult2

def penalty : Request → Nat
  | leftBlue => 5
  | amber => 2
  | _ => 1

private def checkResult3 : Bool :=
  (plan.repairTree check paths rules penalty [memory] [leftBlue,amber]).any
    fun (parts,missed,total) =>
      missed == [amber] && total == 2 &&
      (parts.source [0]).map Asset.id == some "blue" &&
      (parts.source [1]).map Asset.id == some "blue"
#guard checkResult3

def old := (plan.repairTree check paths rules penalty [memory,amber] []).map Prod.fst
private def checkResult4 : Bool :=
  old.any fun parts =>
    (plan.repairRebuild check [[[],[0]],paths] rules (fun _ => 1) [memory]
      [leftBlue,amber] parts (fun _ => 3) (fun _ => 1)).any fun (edit,missed,total) =>
        missed == [leftBlue] && total == 1 && edit.paths == paths &&
        edit.changed.isEmpty && edit.removed.isEmpty && edit.total == 0
#guard checkResult4
end AssetsExamples.IsolateConflictingAssemblyRules
```

The base consumes one of the two memory units. Sharing a color costs one more unit. The two different colors required together cost two more. The layout already requires both lights, so the solver drops `bothLights` from the conflict.

Each label can bundle several groups, counts and limits. `diagnoseTree` holds the catalog, layout, eligibility, relations and optional `accept` predicate fixed. It reports missing parents or a missing root before duplicate catalog IDs and duplicate paths. For valid inputs, `.built` gives a feasible assembly and `.impossible` means the fixed constraints fail even without labels.

`diagnoseTree_spec` proves that the reported conflict fails on its own and every proper sublist succeeds. Input order can change which conflict the solver reports. Other conflicts may contain fewer labels or persist after a label is removed from the full request.

## Minimize penalties for unmet assembly rules
%%%
tag := "assets-minimize-penalties-for-unmet-assembly-rules"
%%%

In the {ref "assets-isolate-conflicting-assembly-rules"}[two-light example], `repairTree` keeps the memory budget fixed. Two blue lights miss the amber preference at a cost of 2. Two amber lights miss the left blue preference at a cost of 5. The solver returns the two blue lights, the list `[amber]` and the penalty `2`.

Pass required labels first, then preferences. The optional `accept` predicate always applies. A preference incurs its cost once per occurrence if any rule in its bundle fails. The returned list preserves input order, duplicates and missed preferences with zero cost. To charge once for each label, supply unique preferences.

`repairTree_spec` proves that no feasible assembly has a lower penalty. A tie can yield multiple optimal assemblies. If the result is `none`, run `diagnoseTree` with the required labels and the same final predicate to check the layout, catalog and required rules.

`TreeRules.accepts` evaluates one bundle on an assembly. {name Gamelib.AssetPlan.TreeRules.missed}`TreeRules.missed` checks a list of labels against the same parts and returns each failed occurrence in input order. An empty result covers only those labels. Use `auditTree` to check the assembly itself.

`Hierarchy.bindings` reads its path and source pairs in storage order. Generated assemblies follow the supplied path order. For imported assemblies, check that order before applying an order-sensitive limit.

## Break preference ties across layouts
%%%
tag := "assets-break-preference-ties-across-layouts"
%%%

The {ref "assets-isolate-conflicting-assembly-rules"}[two-light example] starts the rebuild with two amber lights. Both color preferences now have weight 1. Keeping both lights, removing one or switching both to blue each misses one preference. Keeping both amber lights costs nothing to edit, so the solver keeps them.

Use `repairLayouts` with a secondary `Assignment.Objective` such as memory use. The solver finds the lowest penalty for each feasible layout. It revisits all layouts tied for the lowest penalty and considers every way to attain that penalty, including different sets of missed labels. Ties on both scores favor the first layout. `LayoutRepair.penalty` records the preference cost and `LayoutRepair.score` records the secondary cost.

Use `repairRebuild` to minimize edit cost after preference cost. Supply separate prices for changing or adding a path and for removing one. The result contains a `RebuildResult`, the missed labels and the preference penalty. `RebuildResult.total` covers edits alone. A cheaper edit cannot justify a higher preference penalty. Use a single layout in the list to keep the paths fixed.

`repairLayouts_spec` and `repairRebuild_spec` prove both minima. Both solvers skip invalid or infeasible target layouts and return `none` if none qualify. `repairRebuild` also returns `none` if the old assembly has structural errors. Inspect those with `Assembly.issues`.

## Optimize nested assets under a budget
%%%
tag := "assets-optimize-nested-assets-under-a-budget"
%%%

The lamp example adds a compact blue lens. The stand, shared frame and amber lens each cost one memory unit. The original blue lens costs four more. A budget of seven preserves full quality. At four units the solver switches to the compact lens. The shared frame costs one unit even though the design mounts it twice.

`AssetPlan.minimizeTree` takes the paths and a cost objective. Optional arguments supply count rules, hard limits and a final check on the assembled hierarchy. The root participates in the selection. Count rules and additive costs apply per path, including repeated uses of an asset. Use `Objective.shared` to charge once per source ID. The returned number is the objective score, which measures quality loss in this example.

`minimizeTree_spec` proves that a solution meets the constraints and has minimum cost. With unique catalog IDs and complete, unique paths, `none` rules out every selection satisfying the checks. `minimizeTree_audit` proves that the result passes `auditTree`. `Hierarchy.ofBindings` builds instances from supplied bindings without validating them.

See the example in {ref "assets-assemble-nested-assets"}[Assemble nested assets].

## Choose optional branches
%%%
tag := "assets-choose-optional-branches"
%%%

Use `AssetPlan.missingPath?` to check a path list before choosing assets. It reports the root first if absent, then the first missing parent in child order. A result of `none` means the path list is closed. Check for duplicates separately.

Pass the required endpoints to `AssetPlan.completePaths` to add the root and all missing ancestors. With no endpoints you get just the root. Use `AssetPlan.pathLayouts required optional` to try subsets of optional endpoints. Here the left lens is required. Choosing the right lens adds its frame too. Include the frame in `required` if it must stay when the lens is absent.

The full layout visits required paths first, then optional paths, adding ancestors before children and keeping the first occurrence of each path. Every smaller layout preserves that order. The search tries inclusion before omission for each optional endpoint in input order. It removes duplicate layouts at each step. Independent branches can still produce exponentially many layouts.

`mem_pathLayouts` characterizes the results by the chosen subset. `pathLayouts_valid` proves that every layout includes all required paths and their ancestors, has no duplicate paths and stays within the full design. `pathLayouts_nodup` rules out repeated layouts.

Use `minimizeTrees` to compare the layouts. At seven units both layouts can use the blue lens at full quality. The first layout wins the tie. At six units only the single lamp can keep that lens. The search skips malformed and infeasible layouts. It runs `minimizeTree` once per supplied layout and returns the winning paths, instances and cost. `minimizeTrees_spec` proves optimality across all valid bindings for the supplied layouts. If none qualify, the result is `none`.

See the example in {ref "assets-assemble-nested-assets"}[Assemble nested assets].

## Skip layouts the catalog cannot fill
%%%
tag := "assets-skip-layouts-the-catalog-cannot-fill"
%%%

Use `plan.feasibleLayouts required optional` when many combinations lack compatible assets. In the lamp example, removing the amber lens rules out every layout that includes the right lens. The generator also checks whether all slots can satisfy their relations together. For example, three lamps that require distinct lens colors cannot share a catalog of two colors, even though every pair can.

`mem_feasibleLayouts` proves that the result contains exactly the generated layouts that `assembleTree` can build. Duplicate catalog IDs rule out every layout. The check runs during generation, so it can save work when conflicts are common. If most layouts work, `pathLayouts` avoids a separate assignment search for each new candidate.

Pass the surviving layouts to `minimizeTrees` for quotas, resource limits and final checks. `minimizeTrees_feasibleLayouts` proves that the optimizer returns the same result as it would with every layout, including ties and failure.

See the example in {ref "assets-assemble-nested-assets"}[Assemble nested assets].

## Limit paths during generation
%%%
tag := "assets-limit-paths-during-generation"
%%%

Use `pathLayoutsWithin` when each mounted instance has a known cost before asset selection. The design supports up to two lamps. Each lamp needs a frame and a lens. The stand takes no space in this limit. With three slots, the optional right lamp cannot fit.

Import `Gamelib.Presentation.Hierarchy.Paths`.

```lean
namespace AssetsExamples.LimitPathsDuringGeneration
open Gamelib.AssetPlan

#guard missingPath? [[],["left","lens"]] == some ["left"]
#guard missingPath? (completePaths [["left","lens"]]) == none

def slots (p : List String) := if p.isEmpty then 0 else 1
def lamps (limit : Nat) :=
  pathLayoutsWithin [["left","lens"]] [["right","lens"]] slots limit

#guard lamps 1 == []
#guard lamps 3 == [[[],["left"],["left","lens"]]]
#guard (lamps 4).length == 2
end AssetsExamples.LimitPathsDuringGeneration
```

The generator charges each distinct path once, including the root and any parents it inserts. It stops expanding a layout when its cost exceeds the limit. `pathLayoutsWithin_eq` proves that this gives the same layouts in the same order as filtering the full list. Pass the result to `minimizeTrees` for limits that depend on the selected assets, such as memory shared across instances.

For other checks, `pathLayoutsWhere` requires a proof that every sublist of a passing layout also passes. An upper bound on the number of paths qualifies. A minimum count can fail on a partial layout and pass after another branch joins it. Apply minimum counts during asset selection. `pathLayoutsWhere_eq` proves the same filtering guarantee for custom checks.

## Check a supplied assembly against the plan
%%%
tag := "assets-check-a-supplied-assembly-against-the-plan"
%%%

If you already have a source asset for each path, `ofBindings` creates the parent links. The following layout uses one lens twice and lists the frame last.

Import `Gamelib.Presentation.Hierarchy.Bindings`.

```lean
namespace AssetsExamples.SuppliedBindings
open Gamelib Gamelib.AssetPlan

def frame : Asset Nat Bool := ⟨0,"frame",false⟩
def lens : Asset Nat Bool := ⟨1,"lens",true⟩
def supplied : List (List String × Asset Nat Bool) :=
  [(["left"],lens),(["right"],lens),([],frame)]
def parts := Hierarchy.ofBindings (supplied.map Prod.fst) supplied

#guard parts.source ["right"] == some lens
#guard parts.source ["center"] == none
#guard parts.resolveSources [["left"],["center"],["left"]] ==
  ([["center"]],[(["left"],lens),(["left"],lens)])
example : parts.bindings = supplied := Hierarchy.bindings_ofBindings _ _
end AssetsExamples.SuppliedBindings
```

`bindings` preserves the supplied order even when a parent is missing. Lookup with `source` follows links from the root. For a list of requests, `resolveSources` returns unresolved paths first and resolved bindings second. Both lists keep the request order and duplicates. The example requests the left lens twice.

Use `resolveSources_eq_iff` to prove that a batch resolved completely. The returned keys must match the requests in order and each returned asset must match its individual lookup. For a hierarchy built with `ofBindings`, `source_ofBindings_iff` relates individual lookups to the supplied bindings when the keys match the declared paths in order, the paths are unique and every prefix is present.

Use `auditTree` on a hierarchy supplied by another tool or assembled by hand. In this example the frame and the lens have the right IDs. Changing the recorded lens color without updating the catalog triggers a `.changed` issue.

Import `Gamelib.Presentation.Hierarchy.Audit`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.CheckASuppliedAssemblyAgainstThePlan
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
end AssetsExamples.CheckASuppliedAssemblyAgainstThePlan
```

The audit accepts any part order and any selection that satisfies the plan. Structural errors, duplicate identifiers and missing parent declarations take precedence. The audit reports extra parts and incorrect links in part order. It then reports missing paths in request order, followed by unknown, changed or ineligible sources in request order. Finally it checks each pair of resolved paths in both directions, starting with the earlier path as the source. A pair can produce two errors.

The audit requires decidable equality on the payload. It compares the source ID, intent string and payload with the catalog entry. The outer instance's intent string is independent. `auditTree_iff` characterizes an empty report. In `Gamelib.Presentation.Hierarchy.Basic`, `assembleTree_audit` proves that every successful automatic assembly passes this audit.

## Rebuild a costume after a rule change
%%%
tag := "assets-rebuild-a-costume-after-a-rule-change"
%%%

To compare two assemblies, pass the target paths to `changes` and `removals`. Moving the same patch from one sleeve to the other changes the right sleeve and removes the old left path.

Import `Gamelib.Presentation.Hierarchy.Changes`.

```lean
namespace AssetsExamples.CompareSleeves
open Gamelib Gamelib.AssetPlan

def coat : Asset Nat Bool := ⟨0,"coat",false⟩
def patch : Asset Nat Bool := ⟨1,"patch",true⟩
def old := Hierarchy.ofBindings [[],["left"]] [([],coat),(["left"],patch)]
def target := [[],["right"]]
def updated := Hierarchy.ofBindings target [([],coat),(["right"],patch)]

#guard old.changes target updated == [["right"]]
#guard old.removals target == [["left"]]
#guard missed old.retains updated.bindings == [["right"]]
end AssetsExamples.CompareSleeves
```

`changes` compares full source entries in request order, including repeated paths. A path missing from both assemblies contributes no change. `removals` lists the old instances whose paths the target omits, in the order stored in the old assembly.

To price a proposed update before searching for alternatives, pass the bindings to `editCost`. This example charges two points for the new path and one for the old path.

Import `Gamelib.Presentation.Hierarchy.EditCost`.

```lean
namespace AssetsExamples.PriceSleeves
open Gamelib Gamelib.AssetPlan

def coat : Asset Nat Bool := ⟨0,"coat",false⟩
def patch : Asset Nat Bool := ⟨1,"patch",true⟩
def old := Hierarchy.ofBindings [[],["left"]] [([],coat),(["left"],patch)]
def proposed := [([],coat),(["right"],patch)]
def price := old.editCost (fun _ => 2) (fun _ => 1)

#guard price.score proposed == 3
#guard price.score (proposed ++ [(["right"],patch)]) == 5
end AssetsExamples.PriceSleeves
```

Direct scoring charges each supplied binding independently. It does not validate the layout. If `updated.resolveSources paths = ([],bs)`, `editCost_eq_of_resolved` proves that scoring `bs` gives the sum of the change and removal fees. This equality requires no catalog.

The two sleeve patches used to match. A new rule requires distinct colors. Replacing the left patch costs eight points and replacing the right one costs two. The new assembly keeps the left patch.

Import `Gamelib.Presentation.Hierarchy.Rebuild`, `Gamelib.Presentation.RGB`.

```lean
namespace AssetsExamples.RebuildACostumeAfterARuleChange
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

private def checkResult1 : Bool :=
  match original.assembleTree paths with
    | .built old =>
      match revised.rebuild old price paths with
      | some (parts,changed,total) =>
        changed == [["right"]] && total == 2 &&
        parts.source ["left"] == some blue && parts.source ["right"] == some gold
      | none => false
    | _ => false
#guard checkResult1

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

example (old : AssetPlan.Hierarchy String String RGB) :
    old.prepareEditCost price (fun _ => 1) [paths,[[],["left"]]] =
      old.editCost price (fun _ => 1) :=
  old.prepareEditCost_eq _ _ _
end AssetsExamples.RebuildACostumeAfterARuleChange
```

Pass the old hierarchy, a cost per path and the target path list. `rebuild` returns the new hierarchy, the changed paths in target order and their total cost. A change to a source ID, intent string or payload incurs the full cost of that path. New paths also count. Removed paths incur no cost. Two instances of one asset count separately. Equal costs can yield several optimal results.

`rebuild_valid` proves that the result passes `auditTree` and minimizes total cost across all hierarchies that pass it. By `rebuild_iff`, failure means the old assembly has structural issues or the new plan admits no hierarchy. Check `Assembly.issues old` and `revised.assembleTree paths` to diagnose failures. The old selection can violate the revised rules.

For a flat selection or a custom definition of change, use `plan.prefer keep cost slots`. The predicate `keep slot asset` identifies choices that incur no cost. The theorem `prefer_spec` covers the returned bindings, missed preferences and minimum cost. Both searches can take exponential time.

## Rebuild under a budget
%%%
tag := "assets-rebuild-under-a-budget"
%%%

In the coat example, gold embroidery uses four units of thread on the right sleeve and two on the left. With four units available, changing the right patch costs two points. With only two units of thread, the solver must change the left patch for eight points. One unit cannot cover either patch.

`rebuildWithin` takes the same inputs as `rebuild`, followed by optional count rules, hard limits and a final check. Counts and limits apply to the entire target assembly, including unchanged parts. The final check sees the new instances in target path order. `rebuildWithin_spec` proves that the returned assembly passes the audit and the supplied checks, the reported paths match the changes and the replacement cost is minimal. Failure means the old assembly has structural errors or no target assignment qualifies.

Use `old.changeCost price` as an objective or a hard limit in `minimizeTree` when you want to combine replacement costs with another measure. The objective alone does not validate the old assembly.

See the example in {ref "assets-rebuild-a-costume-after-a-rule-change"}[Rebuild a costume after a rule change].

## Compare replacement and removal costs
%%%
tag := "assets-compare-replacement-and-removal-costs"
%%%

Use `rebuildLayouts` to choose between keeping both patches and removing the right one. A removal fee of one point makes the single-patch coat cheaper. At two points the layouts tie, so the first layout wins and the right patch changes color.

The solver takes separate price functions for changes and removals, a list of target layouts and the same optional checks as `rebuildWithin`. Each new or replaced source costs one change fee. Each old path absent from the target costs one removal fee, including parents that disappear with a branch. Moving an instance to a new path incurs both fees.

The result includes the winning `paths`, assembled `parts` and combined `total`. The `changed` list follows target path order and the `removed` list follows old assembly order. Both include edits priced at zero. `rebuildLayouts_spec` proves that the total matches these lists and is minimal across all qualifying layouts and assignments. Use `old.editCost price remove` as a separate budget when optimizing another objective.

For repeated scoring, `old.prepareChangeCost price paths` saves the old sources for one layout. `old.prepareEditCost price remove layouts` shares the saved sources across layouts and charges removals for the assignment under review. Both objectives resolve unlisted paths directly. The equalities `prepareChangeCost_eq` and `prepareEditCost_eq` cover both the final score and the lower bound used during search.

See the example in {ref "assets-rebuild-a-costume-after-a-rule-change"}[Rebuild a costume after a rule change].

# Check a spotlight cone without rounding directions
%%%
tag := "assets-unit-direction"
%%%

A helmet lamp points along positive X. A target at offset `(1, -1, 0)` has a cosine of `1 / √2` with the beam axis. The lamp lights the target at a minimum cosine of `7/10` and misses at `71/100`.

Import `Gamelib.Space.UnitDirection`.

```lean
namespace AssetExamples.HelmetLamp
open Gamelib

def beam : UnitDirection := {axis := ⟨1,0,0⟩}
def target : UnitDirection := {axis := ⟨1,-1,0⟩}
def alignment := beam.cosine target

#guard (UnitDirection.ofVector ⟨0,0,0⟩).isNone
#guard alignment.toRat? == none
#guard alignment.square == 1/2
#guard alignment.atLeast (7/10)
#guard !alignment.atLeast (71/100)
#guard alignment.bounds? 10 == some (7/10,3/4)

def turn : Rotation3 := {q := ⟨1,0,0,1⟩}
#guard !((beam.rotate turn).cosine target).atLeast 0

example (r : Rotation3) : (beam.rotate r).cosine (target.rotate r) = alignment :=
  beam.cosine_rotate target r
end AssetExamples.HelmetLamp
```

{name Gamelib.UnitDirection.cosine}`UnitDirection.cosine` keeps the square root in the denominator. {name Gamelib.RootRatio.atLeast}`RootRatio.atLeast` checks the sign as well as the square, so turning the lamp away excludes the target. Use {name Gamelib.RootRatio.bounds?}`RootRatio.bounds?` for a display interval. The interval above spans both thresholds, so it cannot resolve the two lighting decisions.
