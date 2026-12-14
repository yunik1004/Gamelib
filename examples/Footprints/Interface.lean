import Footprints.Campaign
open Gamelib
namespace Footprints

abbrev Pixel := Point2
def viewport : Rect := ⟨0,0,1920,1080⟩

def ledge : Zones Distance :=
  .indexed [.near,.middle,.far] { first := ⟨816,648,288,168⟩, columns := 3 }
    (144,72)

def sill := ledge.layout
def anchor := ledge.anchor
def insideZone : Rect := ⟨480,648,288,192⟩
def cushionAnchor := insideZone.offset (144,84)

inductive Control where
  | drag (i : Item) | cushion | click
  deriving Repr

inductive Target where
  | zone (d : Distance) | inside | observe
  deriving DecidableEq, Repr

def playfield : Panel Target Phase Control Action where
  viewport := viewport
  widgets := (ledge.ids.map fun d => {
    id := .zone d
    frame := ledge.area d
    visible := fun | .prep .. => true | _ => false
    handle := fun | .drag item, _ => some (.place ⟨item,d⟩) | _, _ => none
  }) ++ [
    { id := .inside, frame := insideZone
      visible := fun | .finalPrep _ => true | _ => false
      handle := fun | .cushion, _ => some .cushionInside | _, _ => none },
    { id := .observe, frame := viewport
      visible := fun | .observe _ => true | _ => false
      handle := fun | .click, _ => some .exitCat | _, _ => none }]

def pointer := playfield.binding

inductive Button where
  | shelf (item : Item) | cushion | journal | previous | next | page
  deriving DecidableEq, Repr

structure Context where
  state : State
  page : Option Nat := none

def Context.pages (ctx : Context) := max 1 ((ctx.state.journal.length + 5) / 6)
def Context.preparing (c : Context) := c.page.isNone && match c.state.phase with
  | .prep .. => true
  | _ => false

def shelf : Grid := { first := ⟨120,864,120,144⟩, columns := 4 }
def items := [Item.water,.box,.blanket,.ball]
abbrev ButtonSpec := Widget Button Context Unit Button

def button (id : Button) (frame : Rect) (visible : Context → Bool)
    (enabled : Context → Bool := fun _ => true) : ButtonSpec :=
  { id, frame, visible, enabled, handle := fun _ _ => some id }

def toolbar : Panel Button Context Unit Button where
  viewport := viewport
  widgets := (items.zipIdx.map fun (i,index) =>
    button (.shelf i) (shelf.cell index)
      (fun ctx => ctx.preparing && (i == .box || !ctx.state.journal.isEmpty))) ++ [
    button .cushion ⟨288,840,192,192⟩ (fun ctx => ctx.page.isNone && match ctx.state.phase with
      | .finalPrep _ => true | _ => false),
    button .journal ⟨48,936,168,72⟩ (fun ctx => ctx.page.isNone && match ctx.state.phase with
      | .prep .. | .finalPrep _ | .trace _ => true | _ => false),
    button .previous ⟨1008,900,48,48⟩ (·.page.isSome) (fun c => c.page.any (· > 0)),
    button .page ⟨1260,900,120,48⟩ (·.page.isSome) (fun _ => false),
    button .next ⟨1496,900,48,48⟩ (·.page.isSome) (fun c => c.page.any (· + 1 < c.pages))]

def draggable : Button → Bool
  | .shelf _ | .cushion => true
  | _ => false

def clickPanel := toolbar.forGesture (fun id => !draggable id)
def dragPanel := toolbar.forGesture draggable

def click (c : Context) (p : Pixel) := clickPanel.binding.resolve c ⟨(),(),p⟩

def navigate (ctx : Context) (p : Pixel) : Option Context := do
  let action ← click ctx p
  match action with
  | .journal => return { ctx with page := some 0 }
  | .previous => return { ctx with page := ctx.page.map (· - 1) }
  | .next => return { ctx with page := ctx.page.map (· + 1) }
  | _ => none

def closeJournal (c : Context) : Context := { c with page := none }

def drag (ctx : Context) (src dst : Pixel) : Option Update := do
  let control ← match ← dragPanel.binding.resolve ctx ⟨(),(),src⟩ with
    | .shelf i => some (Control.drag i)
    | .cushion => some Control.cushion
    | _ => none
  let a ← pointer.resolve ctx.state.phase ⟨(),control,dst⟩
  step ctx.state a

end Footprints
