import Aquarium.Data
import Gamelib.Progress
namespace Aquarium
open Gamelib

def assetErrors (catalog : List Data.Asset) : List String :=
  Data.assetRefs.filter fun id => (catalog.map Data.Asset.id).count id != 1

def AssetsComplete : Prop := assetErrors Data.assets = [] ∧
  (Data.assets.map Data.Asset.file).Nodup ∧
  Data.assets.all (fun a => !a.file.isEmpty && !a.trigger.isEmpty) = true
theorem all_assets_defined : AssetsComplete := by
  unfold AssetsComplete
  native_decide

#guard !(assetErrors Data.assets.tail).isEmpty
#guard Data.dialogue.length == 132 && (Data.dialogue.map Data.Line.id).eraseDups.length == 132

namespace UI
inductive Origin where
  | explore | safe
  deriving DecidableEq, Repr

inductive Screen where
  | title | settings | explore | safe | record (fromScreen : Origin)
  | dialogue (fromScreen : Origin) | device | failure | ending
  deriving DecidableEq, Repr

def Origin.back : Origin → Screen
  | .explore => .explore
  | .safe => .safe

def Screen.id : Screen → String
  | .title => "scr_title"
  | .settings => "scr_settings"
  | .explore => "scr_explore"
  | .safe => "scr_safe"
  | .record _ => "scr_record"
  | .dialogue _ => "scr_dialogue"
  | .device => "scr_device"
  | .failure => "scr_failure"
  | .ending => "scr_ending"

def screens : List Screen := [.title,.settings,.explore,.safe,.device,.record .explore,
  .record .safe,.dialogue .explore,.dialogue .safe,.failure,.ending]

/-- Edges model possible events, including restored checkpoint modes. -/
def edges : Screen → List (String × Screen)
  | .title => [("TR-NEW",.explore),("TR-SET",.settings),("TR-CONT",.safe)]
  | .settings => [("TR-SETBACK",.title)]
  | .explore => [("TR-DLG",.dialogue .explore),("TR-REC",.record .explore),
      ("TR-DEV",.device),("TR-SAFE",.safe),("TR-CHASE",.explore),("TR-FAIL",.failure)]
  | .safe => [("TR-SAFEOUT",.explore),("TR-DLG",.dialogue .safe),("TR-REC",.record .safe)]
  | .record o => [("TR-RECBACK",o.back)]
  | .dialogue o => [("TR-DLGBACK",o.back)] ++
      if o == .explore then [("TR-END",.ending)] else []
  | .device => [("TR-DEVBK",.explore)]
  | .failure => [("TR-RETRY",.explore),("TR-RETRY",.safe),("TR-FAILTITLE",.title)]
  | .ending => [("TR-ENDTITLE",.title),("TR-ENDCONT",.safe)]

def nav : Progress Screen := ⟨screens, fun s => (edges s).map Prod.snd,
  fun s => s == .title || s == .explore,
  fun s => match s with | .title | .explore => 0 | .record .safe | .dialogue .safe => 2 | _ => 1⟩

theorem can_return : nav.SoftlockFree .title :=
  nav.safe (nav.checked (by native_decide)) (by native_decide)

def network : Network Screen := ⟨nav.next⟩
#guard (network.unreachable .title screens screens.length).isEmpty
#guard Data.screens.all (screens.map Screen.id).contains
#guard Data.transitions.all ("TR-BOOT" :: ((screens.flatMap edges).map Prod.fst)).contains

inductive Speed where | slow | normal | fast

def autoWait (chars : Nat) (speed : Speed) : Rat :=
  let cps : Rat := match speed with | .slow => 18 | .normal => 30 | .fast => 60
  max 1 (chars / cps + 3/5)

def skip (seen choice result : Bool) := seen && !choice && !result
def canClose (l : Data.Line) (shown : Bool) :=
  shown && (l.id.startsWith "doc_" || l.id.startsWith "fb_")

def gain (level : Fin 11) (linear : Rat) : Rat := linear * level.val / 10

#guard gain 8 (1/2) == 2/5 && gain 0 1 == 0
#guard autoWait 1 .fast == 1 && autoWait 30 .normal == 8/5
#guard !skip true true false && !skip true false true && skip true false false
#guard Data.dialogue.all fun l => canClose l true != l.id.startsWith "scr_"

end UI
end Aquarium
