import Footprints.Presentation
open Gamelib
namespace Footprints

inductive AssetId where
  | cat | head | ear | eyes | coat | prop (item : Item) | motion (i : Item) | sound (i : Item)
  deriving Repr, DecidableEq

inductive Socket where
  | head | leftEar | eyes | coat | onUse | voice
  deriving Repr, DecidableEq

inductive Material where
  | ceramic | cardboard | wool | newspaper
  deriving Repr, DecidableEq

inductive Palette where
  | cream | kraft | russetCheck | offWhite | amber | greyBrown
  deriving Repr, DecidableEq

inductive Data where
  | adult (length : Nat)
  | head
  | ear (clipped : Bool)
  | eyes (color : Palette)
  | coat (color : Palette) (striped : Bool)
  | prop (visual : Visual Pixel Material Palette)
  | animation (clip : Clip)
  | sound (s : Sound)
  deriving Repr

def appearance : Item → Visual Pixel Material Palette
  | .water => ⟨(96,32),.ceramic,.cream⟩
  | .box => ⟨(210,170),.cardboard,.kraft⟩
  | .blanket => ⟨(230,150),.wool,.russetCheck⟩
  | .ball => ⟨(42,42),.newspaper,.offWhite⟩

abbrev Catalog := Assembly AssetId Socket Data
def catParts : Catalog := [
  ⟨⟨.cat,"CAT-01",.adult 320⟩,[⟨.head,.head⟩,⟨.coat,.coat⟩]⟩,
  ⟨⟨.head,"CAT-01",.head⟩,[⟨.leftEar,.ear⟩,⟨.eyes,.eyes⟩]⟩,
  ⟨⟨.ear,"CAT-01",.ear true⟩,[]⟩,
  ⟨⟨.eyes,"CAT-01",.eyes .amber⟩,[]⟩,
  ⟨⟨.coat,"CAT-01",.coat .greyBrown true⟩,[]⟩]

def propParts (i : Item) : Catalog := [
  ⟨⟨.prop i,"ITEM",.prop (appearance i)⟩,[⟨.onUse,.motion i⟩,⟨.voice,.sound i⟩]⟩,
  ⟨⟨.motion i,"ITEM",.animation (useItem i)⟩,[]⟩,
  ⟨⟨.sound i,"ITEM",.sound (itemSound i)⟩,[]⟩]

def catalog : Catalog := catParts ++ items.flatMap propParts

def artDirection (a : Catalog) : Bool :=
  a.issues.isEmpty &&
  a.needs .cat [] (fun | .adult 320 => true | _ => false) &&
  a.needs .cat [.head,.leftEar] (fun | .ear true => true | _ => false) &&
  a.needs .cat [.head,.eyes] (fun | .eyes .amber => true | _ => false) &&
  a.needs .cat [.coat] (fun | .coat .greyBrown true => true | _ => false) &&
  items.all fun i =>
    a.needs (.prop i) [] (fun
      | .prop v => v.geometry == (appearance i).geometry && v.material == (appearance i).material &&
        v.color == (appearance i).color
      | _ => false) &&
    a.needs (.prop i) [.onUse] (fun | .animation clip => !clip.frames.isEmpty | _ => false) &&
    a.needs (.prop i) [.voice] (fun | .sound s => s == itemSound i | _ => false)

theorem catalogValid : artDirection catalog = true := by decide +kernel

theorem motionLinked (i : Item) :
    ((catalog.resolve (.prop i) [.onUse]).map Asset.content) = some (.animation (useItem i)) := by
  cases i <;> rfl

end Footprints

namespace Footprints
open Gamelib

/-- Evaluate a tightly cropped item sprite at its specified display scale. -/
def spriteRules (item : Item) : Inspection ImageFacts :=
  let (w,h) := (appearance item).geometry
  [ImageFacts.dimensions w h, ⟨"empty sprite",fun image => image.visible > 0⟩]

#guard (spriteRules .ball).errors ⟨42,42,800,600,none,none,0⟩ == []
#guard !((spriteRules .blanket).errors ⟨42,42,800,600,none,none,0⟩).isEmpty
end Footprints
