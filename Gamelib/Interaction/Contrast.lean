import Gamelib.Core.Foundation.Checks
import Gamelib.Interaction.Contrast.Basic
import Gamelib.Interaction.Interface
import Gamelib.Presentation.RGB

/-! Report missing styles, invalid ranges and low contrast on visible widgets. -/

namespace Gamelib

inductive ContrastIssue (Id : Type) where
  | missing (widget : Id)
  | invalid (widget : Id)
  | low (widget : Id) (background actual required : Rat)
  deriving Repr, DecidableEq

namespace Panel

variable {I C K A : Type} (p : Panel I C K A) (style : C → I → Option Contrast)

private def contrastIssue (ctx : C) (w : Widget I C K A) : Option (ContrastIssue I) :=
  match style ctx w.id with
  | none => some (.missing w.id)
  | some c =>
    if !c.valid then some (.invalid w.id)
    else if c.passes then none
    else some (.low w.id c.worst (Contrast.ratio c.ink c.worst) c.minimum)

/-- Audit every visible widget in declaration order, including disabled controls. -/
def contrastIssues (ctx : C) :=
  (p.shown ctx).filterMap (contrastIssue style ctx)

def readable : Check C :=
  ⟨"visible widget contrast",fun ctx => (p.contrastIssues style ctx).isEmpty⟩

theorem readable_iff (ctx : C) :
    (p.readable style).test ctx ↔
      ∀ w ∈ p.shown ctx, ∃ c, style ctx w.id = some c ∧ c.valid ∧
        ∀ b, c.low ≤ b → b ≤ c.high → c.minimum ≤ Contrast.ratio c.ink b := by
  have single (w : Widget I C K A) :
      contrastIssue style ctx w = none ↔ ∃ c, style ctx w.id = some c ∧ c.passes := by
    cases h : style ctx w.id with
    | none => simp [contrastIssue,h]
    | some c =>
      by_cases ok : c.valid
      · simp [contrastIssue,h,ok]
      · simp [contrastIssue,h,ok,Contrast.passes]
  simp [readable,contrastIssues,List.filterMap_eq_nil_iff,single,Contrast.passes_iff]

end Panel
end Gamelib
