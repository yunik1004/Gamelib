import Gamelib.Presentation.CaptionLayers.Style
import Gamelib.Presentation.CaptionPanel
import Gamelib.Time.Runs.Duration

namespace Gamelib.Caption

namespace Panel
variable {C T : Type} (p : Panel C T) (style : Caption C → LayerStyle)

/-- Row predicate for retimeWhere and minimumWhere. -/
def layerRule (row : Caption C) := (style row).accepts row (p.ticks row.content)

/-- Return failing rows in input order, retaining each readable interval. -/
def layerIssues (rows : List (Caption C)) :=
  rows.filterMap fun row =>
    let s := style row
    let spans := s.runs row
    if Window.meetsDuration spans (p.ticks row.content) s.minimumRun
    then none else some (row,spans)

theorem layerIssues_empty (rows : List (Caption C)) :
    p.layerIssues style rows = [] ↔ rows.all (p.layerRule style) := by
  simp only [layerIssues,List.filterMap_eq_nil_iff,List.all_eq_true,layerRule,LayerStyle.accepts]
  apply forall_congr'
  intro r
  split <;> grind

/-- Reserve lines for the whole slot, including any unreadable intervals. -/
def checkLayers (rows : List (Caption C)) (width : Nat) :=
  p.check rows width && rows.all (p.layerRule style)

theorem checkLayers_iff (rows : List (Caption C)) (width : Nat) :
    p.checkLayers style rows width ↔ p.Fits rows width ∧
      ∀ r ∈ rows, (style r).Enough r (p.ticks r.content) := by
  simp only [checkLayers,Bool.and_eq_true,check_iff,List.all_eq_true,layerRule,LayerStyle.accepts_iff]

end Panel

end Gamelib.Caption
