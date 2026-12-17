import Gamelib.Core.Foundation.Checks
import Gamelib.Core.Foundation.Sum
import Gamelib.Presentation.RGB
import Gamelib.Space.Space3
import Gamelib.Space.Rect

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

private def trianglesTR (m : MeshFacts) := sumBy MeshPart.triangles m.parts

@[csimp] private theorem triangles_fast : MeshFacts.triangles = trianglesTR := rfl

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
  Check.failures rules f

theorem Inspection.passed {F : Type} (rules : Inspection F) (f : F) :
    rules.errors f = [] ↔ ∀ r ∈ rules, r.test f = true := by
  exact Check.failures_iff rules f

namespace ImageFacts
def dimensions (w h : Nat) : Check ImageFacts :=
  ⟨s!"expected {w}x{h}",fun i => i.width == w && i.height == h⟩

/-- Check whether a histogram of opaque RGB pixels could have the reported
maximum frequency. Ties are allowed. No histogram is allocated. -/
def colorCountsFit (i : ImageFacts) : Bool :=
  match i.dominant with
  | none => i.opaqueCount == 0 && i.dominantCount == 0
  | some _ => 0 < i.dominantCount && i.dominantCount ≤ i.opaqueCount &&
      i.opaqueCount ≤ 256^3 * i.dominantCount

private theorem bins (slots total peak : Nat) :
    total ≤ slots * peak ↔ ∃ counts : List Nat, counts.length ≤ slots ∧
      counts.sum = total ∧ ∀ n ∈ counts, 0 < n ∧ n ≤ peak := by
  constructor
  · induction slots generalizing total with
    | zero =>
      simp only [Nat.zero_mul]
      intro h
      exact ⟨[],by simp,by simp; omega,by simp⟩
    | succ slots ih =>
      intro h
      rw [Nat.succ_mul] at h
      by_cases z : total = 0
      · exact ⟨[],by simp,by simp [z],by simp⟩
      have pos : 0 < peak := by
        by_cases hp : peak = 0
        · simp [hp] at h; omega
        omega
      obtain ⟨xs,len,sum,ok⟩ := ih (total - peak) (by omega)
      refine ⟨min total peak :: xs, by simp [len], ?_, ?_⟩
      · rw [List.sum_cons,sum]; omega
      · intro n hn
        rcases List.mem_cons.mp hn with rfl | mem
        · omega
        · exact ok n mem
  · rintro ⟨xs,len,rfl,ok⟩
    apply Nat.le_trans _ (Nat.mul_le_mul_right peak len)
    clear len
    induction xs with
    | nil => simp
    | cons n xs ih =>
      have head := (ok n (by simp)).2
      have tail := ih (fun m hm => ok m (by simp [hm]))
      rw [List.sum_cons,List.length_cons,Nat.succ_mul]
      omega

/-- With a reported dominant color, a consistent histogram assigns its count
to that color and positive counts no larger to at most 256³ − 1 other colors. -/
theorem colorCountsFit_iff (i : ImageFacts) :
    i.colorCountsFit = true ↔
      match i.dominant with
      | none => i.opaqueCount = 0 ∧ i.dominantCount = 0
      | some _ => 0 < i.dominantCount ∧ ∃ others : List Nat, others.length ≤ 256^3 - 1 ∧
          i.dominantCount + others.sum = i.opaqueCount ∧
          ∀ n ∈ others, 0 < n ∧ n ≤ i.dominantCount := by
  unfold colorCountsFit
  cases i.dominant with
  | none => simp
  | some _ =>
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨pos,le⟩,bound⟩
      obtain ⟨xs,len,sum,ok⟩ := (bins (256^3 - 1) (i.opaqueCount - i.dominantCount)
        i.dominantCount).mp (by omega)
      exact ⟨pos,xs,len,by omega,ok⟩
    · rintro ⟨pos,xs,len,total,ok⟩
      have := (bins (256^3 - 1) xs.sum i.dominantCount).mpr ⟨xs,len,rfl,ok⟩
      omega

/-- Counts and optional measurements must describe the same raster. -/
def consistent (i : ImageFacts) : Bool :=
  let canvas : Rect := ⟨0, 0, i.width, i.height⟩
  let extent := match i.ink with
    | none => i.visible == 0
    | some box =>
      let area := box.width * box.height
      let minimum := if area == 1 then 1 else 2
      canvas.fits box && minimum ≤ i.visible && i.visible ≤ area
  extent && i.colorCountsFit && i.opaqueCount ≤ i.visible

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
