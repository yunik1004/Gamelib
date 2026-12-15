import Gamelib.Interaction.Pointer

namespace Gamelib

inductive AreaIssue (I : Type) where
  | empty
  | invalidPanel
  | pixel (point : Point2) (reason : AccessIssue I)
  deriving Repr, DecidableEq

/-- The path ends on the failing screen, before testing the target. -/
inductive AreaReport (I S K : Type) where
  | found (path : List (Input Unit K Point2)) (state : S) (issue : AreaIssue I)
  | unreachable
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

namespace RegionPanel
variable {I S K A E : Type} [DecidableEq I] [DecidableEq A]
    (layout : RegionPanel I S K A) (s : S) (widget : I) (key : K) (expected : A) (area : Rect)

/-- Check a fixed rectangle, including any points outside the viewport. -/
def areaIssue : Option (AreaIssue I) :=
  if area.width == 0 || area.height == 0 then some .empty
  else if !layout.panel.valid then some .invalidPanel
  else
    (area.firstRegionIssue layout.inputRegions fun pt =>
      layout.panel.diagnose s ⟨widget,key,pt,expected⟩).map fun (pt,why) => .pixel pt why

/-- The target has positive dimensions and every pixel dispatches through the named widget. -/
def AreaWorks : Prop :=
  0 < area.width ∧ 0 < area.height ∧ layout.panel.valid ∧
    ∀ pt, area.contains pt →
      (layout.panel.top s pt).map Widget.id = some widget ∧
      layout.panel.binding.resolve s ⟨(),key,pt⟩ = some expected

theorem areaIssue_none_iff :
    layout.areaIssue s widget key expected area = none ↔
      layout.AreaWorks s widget key expected area := by
  unfold areaIssue AreaWorks
  split
  · rename_i h
    simp at h
    rcases h with h|h <;> simp [h]
  · rename_i h
    have pos : 0 < area.width ∧ 0 < area.height := by simp at h; omega
    cases valid : layout.panel.valid with
    | false => simp
    | true =>
      have spec := area.firstRegionIssue_none_iff layout.inputRegions _
        (layout.diagnose_stable s widget key expected)
      simpa [pos.1,pos.2,Panel.diagnose_iff] using spec

/-- Every pixel before the reported failure works, including unsampled points. -/
theorem areaIssue_first {pt : Point2} {reason : AccessIssue I}
    (hit : layout.areaIssue s widget key expected area = some (.pixel pt reason)) :
    area.contains pt ∧ layout.panel.diagnose s ⟨widget,key,pt,expected⟩ = some reason ∧
      ∀ q, area.contains q → Rect.beforePixel q pt →
        layout.panel.diagnose s ⟨widget,key,q,expected⟩ = none := by
  unfold areaIssue at hit
  split at hit
  · cases hit
  split at hit
  · cases hit
  obtain ⟨⟨p,why⟩,run,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  have spec := area.firstRegionIssue_spec layout.inputRegions _
    (layout.diagnose_stable s widget key expected)
  rw [run] at spec
  exact spec

theorem areaIssue_pixel {pt : Point2} {reason : AccessIssue I}
    (hit : layout.areaIssue s widget key expected area = some (.pixel pt reason)) :
    area.contains pt ∧ layout.panel.diagnose s ⟨widget,key,pt,expected⟩ = some reason := by
  have spec := layout.areaIssue_first s widget key expected area hit
  exact ⟨spec.1,spec.2.1⟩

variable [Hashable A] [DecidableEq S] [Hashable S] [DecidableEq K]
    (game : System S A E) (controls : List K) (limit : Nat)

/-- Return a shortest replay and the failing screen with its coordinate diagnosis. -/
def findAreaIssue : AreaReport I S K :=
  let controller := layout.panel.binding.controller game id
  let issue := fun state => layout.areaIssue state widget key expected area
  match controller.findRoute (layout.pointerInputs controls) limit (fun st => (issue st).isSome) with
  | .found path =>
    match controller.replay path with
    | some out =>
      match issue out.state with
      | some why => .found path out.state why
      | none => .invalidCertificate
    | none => .invalidCertificate
  | .cutoff => .cutoff
  | .unreachable => .unreachable
  | .invalidCertificate => .invalidCertificate

omit [Hashable A] [DecidableEq S] [Hashable S] [DecidableEq K] in
def AreaFailsAfter (path : List (Input Unit K Point2)) : Prop :=
  (∀ i ∈ path, i.control ∈ controls ∧ layout.viewport.contains i.value) ∧
    ∃ out, (layout.panel.binding.controller game id).replay path = some out ∧
      ¬layout.AreaWorks out.state widget key expected area

theorem findAreaIssue_sound :
    let fails := layout.AreaFailsAfter widget key expected area game controls
    match layout.findAreaIssue widget key expected area game controls limit with
    | .found path state why =>
      RouteResult.Spec fails limit (.found path) ∧
      (∃ out, (layout.panel.binding.controller game id).replay path = some out ∧ out.state = state) ∧
      layout.areaIssue state widget key expected area = some why
    | .unreachable => ∀ path, ¬fails path
    | .cutoff => ∀ path, fails path → limit < path.length
    | .invalidCertificate => True := by
  let controller := layout.panel.binding.controller game id
  let goal := fun st => (layout.areaIssue st widget key expected area).isSome
  have result : RouteResult.Spec (layout.AreaFailsAfter widget key expected area game controls)
      limit (controller.findRoute (layout.pointerInputs controls) limit goal) := by
    apply RouteResult.Spec.transfer ((layout.pointerInputs_complete controls).route_sound game limit goal)
    intro path
    simp [goal,AreaFailsAfter,Option.isSome_iff_ne_none,areaIssue_none_iff,panel]
  unfold findAreaIssue
  dsimp only
  cases h : controller.findRoute (layout.pointerInputs controls) limit goal <;>
    rw [h] at result
  · rename_i path
    obtain ⟨_,out,run,bad⟩ := result.1
    cases eq : layout.areaIssue out.state widget key expected area with
    | none => exact (bad ((layout.areaIssue_none_iff ..).mp eq)).elim
    | some reason =>
      simp only [run,eq]
      exact ⟨result,⟨out,rfl,rfl⟩,trivial⟩
  all_goals
    exact result

end RegionPanel
end Gamelib
