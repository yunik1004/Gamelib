import Gamelib.Presentation.Assembly.Slots
import Gamelib.Presentation.RGB
import Gamelib.Simulation.StateAudit

namespace GamelibTest.SlotExpectations
open Gamelib

private def parts : Assembly Nat Nat Nat :=
  [⟨⟨0,"",0⟩,[⟨0,1⟩,⟨1,2⟩,⟨2,9⟩]⟩,⟨⟨1,"",4⟩,[]⟩,⟨⟨2,"",4⟩,[]⟩]
private def want (slot : Nat) (value : Option Nat) : SlotExpectation Nat Nat Nat :=
  ⟨⟨0,[]⟩,slot,value⟩
private def checks := [want 0 (some 4),want 1 (some 4),want 3 none]
private def bad := [want 2 none,want 0 none,want 3 (some 4),want 0 none]
private def errors : List (SlotIssue Nat Nat Nat) :=
  [.broken 3 (.missingPart 9),.mismatch 4 none (some 4),
    .mismatch 5 (some 4) none,.mismatch 6 none (some 4)]

#guard parts.slotIssues Asset.content checks == []
#guard parts.slotIssues Asset.content (checks ++ bad) == errors
#guard parts.index.slotIssues Asset.content (checks ++ bad) == errors
#guard parts.firstSlotIssue? Asset.content (checks ++ bad) == errors.head?
#guard parts.index.firstSlotIssue? Asset.id checks == some (.mismatch 0 (some 4) (some 1))
#guard parts.firstSlotIssue? Asset.id [⟨⟨0,[3]⟩,1,none⟩] == some (.broken 0 (.missingSlot 0 3))
#guard parts.index.firstSlotIssue? Asset.content (List.replicate 100000 (want 3 none) ++ bad) ==
  some (.broken 100000 (.missingPart 9))

private inductive Role where
  | mesh | sprite
  deriving DecidableEq

private def scarf : String × RGB := ("scarf",⟨200,70,20⟩)

private def outfit (model icon : Role) : Assembly String String (Visual String Role RGB) :=
  [⟨⟨"character","",⟨"body",.mesh,scarf.2⟩⟩,[⟨"neck","worn"⟩]⟩,
   ⟨⟨"hud","",⟨"panel",.sprite,scarf.2⟩⟩,[⟨"badge","preview"⟩]⟩,
   ⟨⟨"worn","",⟨scarf.1,model,scarf.2⟩⟩,[]⟩,
   ⟨⟨"preview","",⟨scarf.1,icon,scarf.2⟩⟩,[]⟩]

private def checkRoles (model icon : Role) :=
  (outfit model icon).index.slotIssues
    (fun a => ((a.content.geometry,a.content.color),a.content.material))
    [⟨⟨"character",[]⟩,"neck",some (scarf,.mesh)⟩,
     ⟨⟨"hud",[]⟩,"badge",some (scarf,.sprite)⟩]

private def wrongModel : SlotIssue String String ((String × RGB) × Role) :=
  .mismatch 0 (some (scarf,.mesh)) (some (scarf,.sprite))
private def wrongIcon : SlotIssue String String ((String × RGB) × Role) :=
  .mismatch 1 (some (scarf,.sprite)) (some (scarf,.mesh))

#guard checkRoles .mesh .sprite == []
#guard checkRoles .sprite .mesh == [wrongModel,wrongIcon]
#guard checkRoles .mesh .mesh == [wrongIcon]
#guard checkRoles .sprite .sprite == [wrongModel]

-- The final parent is the last part. Slot 0 points at an undeclared child.
private def chain : Assembly Nat Nat Nat :=
  (List.range 10001).map fun i => ⟨⟨i,"",i⟩,[⟨0,i+1⟩]⟩
private def deep : MountPath Nat Nat := ⟨0,List.replicate 10000 0⟩
#guard chain.index.slotIssues Asset.id [⟨deep,1,none⟩,⟨deep,0,none⟩] ==
  [.broken 1 (.missingPart 10001)]

example {I S D K State Action Event : Type} [DecidableEq I] [DecidableEq S] [DecidableEq K]
    (game : Gamelib.System State Action Event) (scene : State → Assembly I S D)
    (project : Asset I D → K) (expect : State → List (SlotExpectation I S K)) (path : List Action) :
    game.firstStateIssue? (fun s => (scene s).firstSlotIssue? project (expect s)) path = none ↔
      ∀ pre, pre <+: path → ∃ s, game.endpoint game.initial pre = some s ∧
        ∀ r ∈ expect s, ∃ asset, (scene s).readSlot r.parent r.slot = .ok asset ∧
          asset.map project = r.expected := by
  simp only [System.firstStateIssue?_eq_none,Assembly.firstSlotIssue?_eq_none_iff]

end GamelibTest.SlotExpectations
