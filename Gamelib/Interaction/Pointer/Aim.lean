import Gamelib.Core.Threshold.Basic
import Gamelib.Interaction.PointerArea

/-! Measure how far a click can miss its intended point on either axis while
still triggering the same action through the requested widget. -/

namespace Gamelib

/-- Negative coordinates cannot be represented by a pixel in a panel. -/
inductive AimIssue (I : Type) where
  | negativeCoordinate
  | area (reason : AreaIssue I)
  deriving DecidableEq, Repr

namespace RegionPanel
variable {I S K A : Type} [DecidableEq I] [DecidableEq A]
  (layout : RegionPanel I S K A) (s : S) (widget : I) (key : K) (expected : A)
  (center : Point2)

private def aimBox (radius : Nat) : Rect :=
  ⟨center.1 - radius,center.2 - radius,2 * radius + 1,2 * radius + 1⟩

private theorem aimBox_contains {radius : Nat} (bound : radius ≤ min center.1 center.2)
    (pt : Point2) :
    (aimBox center radius).contains pt ↔
      center.1 ≤ pt.1 + radius ∧ pt.1 ≤ center.1 + radius ∧
      center.2 ≤ pt.2 + radius ∧ pt.2 ≤ center.2 + radius := by
  simp [aimBox,Rect.contains]
  omega

/-- Check the whole square, including all four corners. Report negative coordinates
before checking the panel. A square that crosses the viewport fails without clipping. -/
def aimIssue (radius : Nat) : Option (AimIssue I) :=
  if radius ≤ min center.1 center.2 then
    (layout.areaIssue s widget key expected (aimBox center radius)).map .area
  else some .negativeCoordinate

/-- Each coordinate may vary independently by up to the given number of pixels.
The target must receive the click and dispatch the expected action at every point. -/
def AimWorks (radius : Nat) : Prop :=
  radius ≤ min center.1 center.2 ∧ layout.panel.valid ∧
    ∀ pt : Point2, center.1 ≤ pt.1 + radius → pt.1 ≤ center.1 + radius →
      center.2 ≤ pt.2 + radius → pt.2 ≤ center.2 + radius →
      (layout.panel.top s pt).map Widget.id = some widget ∧
      layout.panel.binding.resolve s ⟨(),key,pt⟩ = some expected

theorem aimIssue_none_iff (radius : Nat) :
    layout.aimIssue s widget key expected center radius = none ↔
      layout.AimWorks s widget key expected center radius := by
  unfold aimIssue AimWorks
  split
  · rename_i bound
    rw [Option.map_eq_none_iff,areaIssue_none_iff]
    simp only [AreaWorks,aimBox_contains center bound,and_imp,bound,true_and]
    simp [aimBox]
  · rename_i outside; simp [outside]

/-- Report the first failing pixel in row order, from left to right. -/
theorem aimIssue_pixel {radius : Nat} {pt : Point2} {reason : AccessIssue I}
    (hit : layout.aimIssue s widget key expected center radius = some (.area (.pixel pt reason))) :
    (center.1 ≤ pt.1 + radius ∧ pt.1 ≤ center.1 + radius ∧
      center.2 ≤ pt.2 + radius ∧ pt.2 ≤ center.2 + radius) ∧
    layout.panel.diagnose s ⟨widget,key,pt,expected⟩ = some reason ∧
    ∀ q : Point2, center.1 ≤ q.1 + radius → q.1 ≤ center.1 + radius →
      center.2 ≤ q.2 + radius → q.2 ≤ center.2 + radius → Rect.beforePixel q pt →
      layout.panel.diagnose s ⟨widget,key,q,expected⟩ = none := by
  unfold aimIssue at hit
  split at hit
  · obtain ⟨_,fail,eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    rename_i bound
    simpa only [aimBox_contains center bound,and_imp] using
      layout.areaIssue_first s widget key expected _ fail
  · cases hit

/-- Largest safe radius around a fixed aim point. Return zero for an exact hit
with no margin and none when the center itself fails. -/
def aimRadius? : Option Nat :=
  Threshold.greatest? (fun r => (layout.aimIssue s widget key expected center r).isNone)
    (min center.1 center.2)

theorem aimRadius?_spec (radius : Nat) :
    layout.AimWorks s widget key expected center radius ↔
      ∃ best, layout.aimRadius? s widget key expected center = some best ∧ radius ≤ best := by
  have down {a b : Nat} (ok : layout.AimWorks s widget key expected center b) (le : a ≤ b) :
      layout.AimWorks s widget key expected center a := by
    obtain ⟨bound,valid,all⟩ := ok
    exact ⟨Nat.le_trans le bound,valid,fun pt _ _ _ _ =>
      all pt (by omega) (by omega) (by omega) (by omega)⟩
  have spec := Threshold.greatest_spec
    (fun r => (layout.aimIssue s widget key expected center r).isNone)
    (layout.AimWorks s widget key expected center)
    (fun r => by simp [aimIssue_none_iff]) down (min center.1 center.2)
  unfold aimRadius?
  split at spec <;> rename_i hit <;> rw [hit]
  · exact ⟨fun ok => (spec radius ok.1 ok).elim,by simp⟩
  · obtain ⟨ok,_,maximum⟩ := spec
    simp only [Option.some.injEq,exists_eq_left']
    exact ⟨fun h => maximum _ h.1 h,down ok⟩

end RegionPanel
end Gamelib
