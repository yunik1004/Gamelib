import Gamelib.Presentation.ContentRepair
import Gamelib.Presentation.Revision

namespace GamelibTest.ContentRepair
open Gamelib

private abbrev Look := Visual Nat Nat Nat
private abbrev Rule := VisualRule Nat Nat Nat Nat
private def scene (tint : Nat) : Assembly Nat Nat Look :=
  [⟨⟨0,"carrier",⟨1,2,3⟩⟩,[⟨1,1⟩,⟨2,1⟩]⟩,⟨⟨1,"light",⟨4,5,tint⟩⟩,[]⟩]
private def shades (_ : Nat) (v : Look) := [1,2,3,4].map fun c => {v with color := c}
private def rules : List (MountSpec Nat Nat Rule) :=
  [⟨0,[1],[.palette [1,3,4]],none⟩,⟨0,[2],[.palette [2,3,4]],some []⟩]
private def repair (n : Nat) := (scene n).repairContent VisualRule.accepts shades rules

-- A shared light has to satisfy both paths. The carrier itself has no color rule.
example (edit : Nat → Look → Look)
    (ok : ((scene 0).mapContent edit).audit VisualRule.accepts rules = []) :
    (edit 1 ⟨4,5,0⟩).color ∈ [1,3,4] ∧ (edit 1 ⟨4,5,0⟩).color ∈ [2,3,4] := by
  have all := ((scene 0).audit_mapContent_shared_iff VisualRule.accepts rules edit).mp ok
  have light := all.2 ⟨1,"light",⟨4,5,0⟩⟩ rfl
  constructor
  · simpa [VisualRule.accepts] using light (.palette [1,3,4]) (by decide)
  · simpa [VisualRule.accepts] using light (.palette [2,3,4]) (by decide)

-- Satisfying all payload rules cannot remove a forbidden child.
example (edit : Nat → Look → Look) :
    ((scene 0).mapContent edit).audit VisualRule.accepts
      (⟨0,[],[],some [1]⟩ :: rules) ≠ [] := by
  rw [Ne,(scene 0).audit_mapContent_iff]
  exact fun ok => (by decide : (scene 0).audit (fun _ _ => true)
    (⟨0,[],[],some [1]⟩ :: rules) ≠ []) ok.1

-- Unresolved paths disappear from the resolved rows but still fail the full audit.
private def missing : MountSpec Nat Nat Rule := ⟨0,[3],[.color 0],none⟩
#guard ((scene 0).resolvedSpecs (missing :: rules ++ rules)).map Prod.snd == rules ++ rules
#guard Assembly.rulesForAsset ((scene 0).resolvedSpecs rules) 1 == (scene 0).contentRules rules 1
#guard ((scene 0).repairContent VisualRule.accepts shades (missing :: rules)).toOption == none
#guard (repair 0).toOption == some (scene 3)
#guard (repair 4).toOption == some (scene 4)
#guard ((repair 0).toOption.map fun updated => (scene 0).contentDiff updated) ==
  some [⟨⟨1,[]⟩,⟨4,5,3⟩⟩]
#guard ((scene 0).repairContent VisualRule.accepts shades rules.reverse).toOption ==
  some (scene 3)

private def errors {α β : Type} : Except (List α) β → List α
  | .error xs => xs
  | .ok _ => []

#guard errors ((scene 0).repairContent VisualRule.accepts shades
  [⟨0,[1],[.color 1],none⟩,⟨0,[2],[.color 2],none⟩]) ==
  [.atPath 0 [1] (.rejected 1 (.color 1)),.atPath 0 [2] (.rejected 1 (.color 2))]
#guard errors ((scene 0).repairContent VisualRule.accepts shades
  [⟨0,[1],[.material 2],none⟩,⟨0,[3],[],none⟩,⟨0,[],[],some [2]⟩]) ==
  [.atPath 0 [1] (.rejected 1 (.material 2)),.atPath 0 [3] (.missingSlot 0 3),
   .atPath 0 [] (.unexpected 0 1 1)]
#guard errors (Assembly.repairContent ((scene 0).take 1) VisualRule.accepts shades rules) ==
  [.invalid (.missing 0 1 1),.invalid (.missing 0 2 1)]
#guard ((scene 0).repairContent VisualRule.accepts (fun _ _ => []) rules).toOption.isNone

-- Two roots share a light. Keep repeated rules and paths, skip missing paths and other IDs.
private def shared : Assembly Nat Nat Look :=
  ⟨⟨2,"stand",⟨0,0,0⟩⟩,[⟨4,1⟩]⟩ :: scene 0
private def stand : MountSpec Nat Nat Rule := ⟨2,[4],[.material 5,.color 3,.color 3],none⟩
private def other : MountSpec Nat Nat Rule := ⟨0,[],[.color 9],none⟩
private def mixed := [stand,missing,other] ++ rules ++ [stand]

#guard shared.sharedRules mixed 1 ==
  stand.rules ++ [.palette [1,3,4],.palette [2,3,4]] ++ stand.rules
#guard shared.sharedRules mixed 0 == [.color 9]
#guard shared.sharedRules mixed 2 == []
#guard shared.sharedRules mixed 9 == []
#guard (shared.contentRules mixed 1).map Prod.fst ==
  [⟨2,[4]⟩,⟨2,[4]⟩,⟨2,[4]⟩,⟨0,[1]⟩,⟨0,[2]⟩,⟨2,[4]⟩,⟨2,[4]⟩,⟨2,[4]⟩]

-- The original passes the first color rule. Recoloring to satisfy the second
-- would break it. Both paths matter, but the material rule is irrelevant.
private def incompatible : List (MountSpec Nat Nat Rule) :=
  [⟨0,[1],[.material 5,.color 0],none⟩,⟨0,[2],[.color 2],none⟩]
private def explain := (scene 0).contentConflicts VisualRule.accepts shades

#guard (explain rules).toOption == some []
#guard (explain incompatible).toOption == some [
  ⟨⟨1,"light",⟨4,5,0⟩⟩,[(⟨0,[1]⟩,.color 0),(⟨0,[2]⟩,.color 2)]⟩]
#guard (explain (incompatible ++ [⟨0,[],[.geometry 8],none⟩])).toOption == some [
  ⟨⟨1,"light",⟨4,5,0⟩⟩,[(⟨0,[1]⟩,.color 0),(⟨0,[2]⟩,.color 2)]⟩,
  ⟨⟨0,"carrier",⟨1,2,3⟩⟩,[(⟨0,[]⟩,.geometry 8)]⟩]
#guard errors (explain (incompatible ++ [⟨0,[3],[],none⟩])) ==
  [.atPath 0 [3] (.missingSlot 0 3)]
#guard (explain [⟨0,[1],[.color 8,.color 8],none⟩]).toOption ==
  some [⟨⟨1,"light",⟨4,5,0⟩⟩,[(⟨0,[1]⟩,.color 8)]⟩]

private def alternatives := (scene 0).contentAlternatives VisualRule.accepts shades

#guard (alternatives incompatible 1).toOption == some [
  ⟨⟨4,5,0⟩,[(⟨0,[2]⟩,.color 2)]⟩,
  ⟨⟨4,5,2⟩,[(⟨0,[1]⟩,.color 0)]⟩]
#guard (alternatives rules 1).toOption == some [⟨⟨4,5,3⟩,[]⟩]
#guard (alternatives rules 0).toOption == some [⟨⟨1,2,3⟩,[]⟩]
#guard errors (alternatives rules 8) == [.atPath 8 [] (.missingPart 8)]
#guard errors (alternatives [⟨0,[3],[],none⟩] 1) == [.atPath 0 [3] (.missingSlot 0 3)]
#guard (alternatives [⟨0,[1],[.color 0],none⟩,⟨0,[2],[.color 1,.palette [1,2]],none⟩] 1).toOption ==
  some [⟨⟨4,5,0⟩,[(⟨0,[2]⟩,.color 1),(⟨0,[2]⟩,.palette [1,2])]⟩,
    ⟨⟨4,5,1⟩,[(⟨0,[1]⟩,.color 0)]⟩]
#guard (alternatives [⟨0,[1],[.color 9,.color 9],none⟩] 1).toOption ==
  some [⟨⟨4,5,0⟩,[(⟨0,[1]⟩,.color 9),(⟨0,[1]⟩,.color 9)]⟩]

private def waiveLeft : List (MountWaiver Nat Nat Rule) := [⟨1,⟨0,[1]⟩,.color 0⟩]
private def waiveRight : List (MountWaiver Nat Nat Rule) := [⟨1,⟨0,[2]⟩,.color 2⟩]
#guard (alternatives incompatible 1).toOption.map
  (fun rows => rows.map (·.proposedWaivers 1)) == some [waiveRight,waiveLeft]
#guard ((scene 0).repairWithWaivers VisualRule.accepts shades incompatible waiveLeft).toOption ==
  some (scene 2)
#guard ((scene 0).repairWithWaivers VisualRule.accepts shades incompatible waiveRight).toOption ==
  some (scene 0)
#guard (scene 0).auditWithWaivers VisualRule.accepts incompatible waiveLeft ==
  [.atPath 0 [2] (.rejected 1 (.color 2))]
#guard (scene 0).auditWithWaivers VisualRule.accepts incompatible waiveRight == []
#guard (scene 0).staleWaivers incompatible waiveRight == []
#guard (scene 0).staleWaivers rules waiveRight == waiveRight

private def swapped : Assembly Nat Nat Look :=
  [⟨⟨0,"carrier",⟨1,2,3⟩⟩,[⟨1,1⟩,⟨2,2⟩]⟩,⟨⟨1,"light",⟨4,5,0⟩⟩,[]⟩,
   ⟨⟨2,"replacement",⟨4,5,0⟩⟩,[]⟩]
#guard swapped.staleWaivers incompatible (waiveLeft ++ waiveRight) == waiveRight
#guard swapped.auditWithWaivers VisualRule.accepts incompatible waiveRight ==
  [.atPath 0 [2] (.rejected 2 (.color 2))]
#guard errors (swapped.repairWithWaivers VisualRule.accepts (fun _ _ => []) incompatible waiveRight) ==
  [.atPath 0 [2] (.rejected 2 (.color 2))]
#guard (scene 0).auditWithWaivers VisualRule.accepts
  [⟨0,[1],[.color 2],none⟩,⟨0,[2],[.color 2,.color 3],none⟩,⟨0,[],[],some [1]⟩] waiveRight ==
  [.atPath 0 [1] (.rejected 1 (.color 2)),.atPath 0 [2] (.rejected 1 (.color 3)),
    .atPath 0 [] (.unexpected 0 2 1)]
#guard errors ((scene 0).repairWithWaivers VisualRule.accepts shades
  (incompatible ++ [⟨0,[3],[],none⟩]) waiveRight) == [.atPath 0 [3] (.missingSlot 0 3)]

private def review (parts : Assembly Nat Nat Look) :=
  parts.reviewWaivers VisualRule.accepts incompatible
    (waiveLeft ++ waiveRight ++ waiveRight ++ waiveLeft)

#guard (review (scene 0)).toOption == some ⟨waiveRight,waiveLeft,[]⟩
#guard (review (scene 2)).toOption == some ⟨waiveLeft,waiveRight,[]⟩
#guard (review (scene 3)).toOption == some ⟨waiveLeft ++ waiveRight,[],[]⟩
#guard (review swapped).toOption == some ⟨[],waiveLeft,waiveRight⟩
#guard errors (review ((scene 0).take 1)) ==
  [.invalid (.missing 0 1 1),.invalid (.missing 0 2 1)]
#guard errors ((scene 0).reviewWaivers VisualRule.accepts
  (incompatible ++ [⟨0,[3],[],none⟩,⟨0,[],[],some [2]⟩]) waiveRight) ==
  [.atPath 0 [3] (.missingSlot 0 3),.atPath 0 [] (.unexpected 0 1 1)]

-- Keep the distinction between an undeclared rule and a declared rule that passes.
private def checkReview (mask : Nat) :=
  let choices := (List.range 3).flatMap fun slot =>
    (List.range 3).map fun color =>
      (⟨1,⟨0,[slot]⟩,.color color⟩ : MountWaiver Nat Nat Rule)
  let selected := choices.zipIdx.filterMap fun (w,i) => if mask.testBit i then some w else none
  let active := selected.filter fun w => w.target.path == [2] && w.rule == .color 2
  let satisfied := selected.filter fun w => w.target.path == [1] && w.rule == .color 0
  let stale := selected.filter fun w => !(active ++ satisfied).contains w
  let all := selected ++ selected
  let rows := ((alternatives incompatible 1).toOption).getD []
  (rows.map (·.coveredBy 1 all)) == [!active.isEmpty,!satisfied.isEmpty] &&
    !(rows.any (·.coveredBy 2 all)) &&
    (rows.any (·.coveredBy 1 all)) ==
      ((scene 0).repairWithWaivers VisualRule.accepts shades incompatible all).toOption.isSome &&
    ((scene 0).reviewWaivers VisualRule.accepts incompatible all).toOption ==
    some ⟨active,satisfied,stale⟩ &&
    (scene 0).auditWithWaivers VisualRule.accepts incompatible all ==
      (scene 0).auditWithWaivers VisualRule.accepts incompatible active

example : (List.range 512).all checkReview = true := by native_decide

-- Compare each pair of palettes with a direct scan over all possible tints.
private def check (mask : Nat) :=
  let palette := fun offset => (List.range 5).filter fun i => mask.testBit (offset+i)
  let left := palette 0
  let right := palette 5
  let specs : List (MountSpec Nat Nat Rule) :=
    [⟨0,[1],[.palette left],none⟩,⟨0,[2],[.palette right],none⟩]
  let expected := (List.range 5).find? fun c => left.contains c && right.contains c
  let size := if expected.isSome then 0 else if left.isEmpty || right.isEmpty then 1 else 2
  let choices := (List.range 5).filter fun c =>
    !(List.range 5).any fun other =>
      let keep := (!left.contains c || left.contains other) && (!right.contains c || right.contains other)
      let gain := (!left.contains c && left.contains other) || (!right.contains c && right.contains other)
      keep && (gain || other < c)
  let waiveFirst : List (MountWaiver Nat Nat Rule) := [⟨1,⟨0,[1]⟩,.palette left⟩]
  let expectedRight := (List.range 5).find? fun c => right.contains c
  ((scene 0).repairWithWaivers VisualRule.accepts shades specs waiveFirst).toOption ==
      expectedRight.map scene &&
    (alternatives specs 1).toOption.map (fun rows => rows.map (·.value.color)) == some choices &&
    ((scene 0).repairContent VisualRule.accepts shades specs).toOption == expected.map scene &&
    (explain specs).toOption.map (fun reports => (reports.flatMap (·.rules)).length) == some size

example : (List.range 1024).all check = true := by native_decide

end GamelibTest.ContentRepair
