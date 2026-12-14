import Gamelib.Space.Space3
import Gamelib.Space.Basic
namespace Gamelib

structure ImageFacts where
  width : Nat
  height : Nat
  visible : Nat
  opaqueCount : Nat
  ink : Option Rect
  dominant : Option RGB
  dominantCount : Nat
  deriving Repr

structure MeshPart where
  name : String
  material : String
  diffuse : Option RGB
  bounds : Box3
  triangles : Nat
  deriving Repr

structure MeshFacts where
  vertices : Nat
  parts : List MeshPart
  deriving Repr

def MeshFacts.triangles (m : MeshFacts) := (m.parts.map MeshPart.triangles).sum

def MeshFacts.bounds (m : MeshFacts) : Option Box3 := do
  let p :: rest := m.parts | none
  return rest.foldl (fun box part => box.merge part.bounds) p.bounds

def MeshFacts.select (m : MeshFacts) (name : String) :=
  m.parts.filter (·.name == name)

def RGB.near (a b : RGB) (tolerance : Nat) : Bool :=
  let close := fun (x y : UInt8) => max x.toNat y.toNat - min x.toNat y.toNat ≤ tolerance
  decide (close a.red b.red ∧ close a.green b.green ∧ close a.blue b.blue)

abbrev Inspection (Facts : Type) := List (Check Facts)
def Inspection.errors {F : Type} (rules : Inspection F) (f : F) :=
  (rules.filter fun r => !r.test f).map Check.message

theorem Inspection.passed {F : Type} (rules : Inspection F) (f : F) :
    rules.errors f = [] ↔ ∀ r ∈ rules, r.test f = true := by
  simp [errors,List.filter_eq_nil_iff]

namespace ImageFacts
def dimensions (w h : Nat) : Check ImageFacts :=
  ⟨s!"expected {w}x{h}",fun i => i.width == w && i.height == h⟩

/-- Counts and optional measurements must describe the same raster. -/
def consistent (i : ImageFacts) : Bool :=
  let canvas : Rect := ⟨0, 0, i.width, i.height⟩
  let extent := match i.ink with
    | none => i.visible == 0
    | some box =>
      let area := box.width * box.height
      let minimum := if area == 1 then 1 else 2
      canvas.fits box && minimum ≤ i.visible && i.visible ≤ area
  let colorCounts := match i.dominant with
    | none => i.opaqueCount == 0 && i.dominantCount == 0
    | some _ => 0 < i.dominantCount && i.dominantCount ≤ i.opaqueCount
  extent && colorCounts && i.opaqueCount ≤ i.visible

def transparentMargin (pixels : Nat) : Check ImageFacts :=
  ⟨s!"expected transparent margin >= {pixels}px",fun i => i.consistent && i.ink.any fun box =>
    box.x ≥ pixels && box.y ≥ pixels && box.x + box.width + pixels ≤ i.width &&
      box.y + box.height + pixels ≤ i.height⟩
def color (rgb : RGB) (tolerance minPixels : Nat) : Check ImageFacts :=
  ⟨s!"expected dominant opaque color {repr rgb} +/- {tolerance} on >= {minPixels} pixels",
    fun i => i.consistent && i.dominantCount ≥ minPixels && i.dominant.any (·.near rgb tolerance)⟩
end ImageFacts

namespace MeshFacts
def budget (vertices triangles : Nat) : Check MeshFacts :=
  ⟨s!"budget {vertices} vertices, {triangles} triangles",fun m =>
    m.vertices ≤ vertices && m.triangles ≤ triangles⟩
def fits (world : Box3) : Check MeshFacts :=
  ⟨"mesh outside world bounds",fun m => !m.parts.isEmpty && m.parts.all (world.encloses ·.bounds)⟩
def materialColor (name : String) (rgb : RGB) (tolerance : Nat) : Check MeshFacts :=
  ⟨s!"missing or incorrect diffuse color for {name}",fun m =>
    let parts := m.parts.filter (·.material == name)
    !parts.isEmpty && parts.all fun p => p.diffuse.any (·.near rgb tolerance)⟩
def component (name material : String) : Check MeshFacts :=
  ⟨s!"expected {name} using {material}",fun m =>
    (m.select name).any (·.material == material)⟩
end MeshFacts
end Gamelib
