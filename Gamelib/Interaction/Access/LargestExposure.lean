import Gamelib.Interaction.Access.ActionArea
import Gamelib.Interaction.Access.Exposure
import Gamelib.Space.Clearance.Largest

namespace Gamelib.Panel

variable {I S K A : Type} [DecidableEq I] (p : Panel I S K A) (s : S) (id : I)

/-- Maximize the integer scale of an exposed target. Reuse the same visible
blockers for all sizes. At the winning scale, use the first fit from `exposed`.
The widget need not handle a control or dispatch an action. -/
def largestExposed (base : Point2) : Option (Nat × Rect) :=
  (p.prepareExposure s id).bind (p.viewport.largestPatchWith base)

/-- Maximize the hit area for every focus candidate at the same aspect ratio.
Retain covered candidates with a `none` result. -/
def ExposureIndex.largestExposed (idx : ExposureIndex I) (base : Point2) :
    List (I × Option (Nat × Rect)) :=
  idx.queries.map fun (id,find) => (id,idx.viewport.largestPatchWith base find)

theorem prepareExposures_largestExposed {p : Panel I S K A} {s : S} {idx : ExposureIndex I}
    (ready : p.prepareExposures s = some idx) (base : Point2) :
    idx.largestExposed base =
      ((p.focusOrder s).map fun id => (id,p.largestExposed s id base)) := by
  obtain ⟨view,qs⟩ := prepareExposures_spec ready
  rw [ExposureIndex.largestExposed,view,qs,List.map_map]
  apply List.map_congr_left
  intro id mem
  have valid := (p.prepareExposures_iff s).mp (by rw [ready]; rfl)
  obtain ⟨find,eq⟩ := Option.isSome_iff_exists.mp ((p.prepareExposure_iff s id).mpr ⟨valid,mem⟩)
  have same : p.exposed s id = find := by
    funext size
    rw [← prepareExposure_eq,eq,Option.bind_some]
  simp [largestExposed,same,eq]

theorem largestExposed_spec (base : Point2) :
    Rect.LargestSpec base
      (fun size r => p.valid ∧ p.viewport.Patch size (fun pt => decide (p.hit s pt = some id)) r)
      (p.largestExposed s id base) := by
  unfold largestExposed
  cases ready : p.prepareExposure s id with
  | none =>
    intro n _ r ok
    have hit := (p.exposed_iff s id (Rect.scaledSize base n)).mpr ⟨ok.1,r,ok.2⟩
    rw [← prepareExposure_eq,ready] at hit
    contradiction
  | some find =>
    have valid := ((p.prepareExposure_iff s id).mp (by rw [ready]; rfl)).1
    simp only [valid,true_and,Option.bind_some]
    apply p.viewport.largestPatchWith_spec
    intro size
    have same := p.prepareExposure_eq s id size
    rw [ready,Option.bind_some] at same
    rw [same]
    cases found : p.exposed s id size with
    | some r => exact (exposed_patch found).2
    | none =>
      intro r ok
      have hit := (p.exposed_iff s id size).mpr ⟨valid,r,ok⟩
      rw [found] at hit
      contradiction

theorem largestExposed_found {base : Point2} {n : Nat} {r : Rect}
    (found : p.largestExposed s id base = some (n,r)) :
    p.exposed s id (Rect.scaledSize base n) = some r := by
  obtain ⟨find,ready,hit⟩ := Option.bind_eq_some_iff.mp found
  rw [← prepareExposure_eq,ready,Option.bind_some]
  exact Rect.largestPatchWith_found hit

/-- Every pixel that dispatches the expected action through this widget
must first hit the widget. A hit alone does not guarantee an action. -/
theorem ActionArea.exposed_patch {p : Panel I S K A} {s : S} {id : I} {key : K}
    {expected : A} {size : Point2} {r : Rect} (ok : p.ActionArea s id key expected size r) :
    p.valid ∧ p.viewport.Patch size (fun pt => decide (p.hit s pt = some id)) r := by
  obtain ⟨valid,w,found,_,_,width,height,fit,pass⟩ := ok
  refine ⟨valid,width,height,?_,?_⟩
  · have inside := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 w
      (List.mem_of_find?_eq_some found)
    simp [Rect.fits] at inside fit ⊢
    omega
  · intro pt mem
    obtain ⟨front,resolved⟩ := pass pt mem
    cases e : p.top s pt with
    | none => simp [e] at front
    | some w =>
      cases on : w.enabled s
      · simp [binding,e,on,guard,failure] at resolved
      · simp [hit,e,on,guard] at front ⊢
        exact front

/-- An action-specific target cannot exceed the exposed scale. -/
theorem largestActionArea_le_largestExposed [DecidableEq A] (key : K) (expected : A)
    (base : Point2) :
    ((p.largestActionArea s id key expected base).map Prod.fst).getD 0 ≤
      ((p.largestExposed s id base).map Prod.fst).getD 0 :=
  (p.largestActionArea_spec s id key expected base).scale_le (p.largestExposed_spec s id base)
    (fun _ _ ok => ok.exposed_patch)

end Gamelib.Panel
