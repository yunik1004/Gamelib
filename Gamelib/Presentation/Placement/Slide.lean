import Gamelib.Presentation.Placement.Contact

/-! Check continuous contact and compute closest approach for translating joints. -/

namespace Gamelib

namespace Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S]
  (a : Assembly I S D) (root : I) (c : MountContact S)
  (slides : I → S → I → Option JointSlide)

/-- For linear joint translations with fixed local rotations, testing the
two endpoints is equivalent to contact at every rational fraction and root pose. -/
theorem slideContact_iff [Hashable S] :
    a.firstContactIssue root c (slideFrames slides) [0,1] = none ↔
      ∀ t : Rat, 0 ≤ t → t ≤ 1 → ∀ world, a.MeetsContact root c (slideFrames slides t) world := by
  rw [firstContactIssue_iff]
  constructor
  · intro ends t lo hi world
    obtain ⟨limit,x,p,y,q,l,r,d⟩ := ends 0 (by simp) world
    obtain ⟨_,x',p',y',q',l',r',d'⟩ := ends 1 (by simp) world
    obtain ⟨u,left,hu⟩ := a.placeAt_slide root slides l l' t c.leftPoint
    obtain ⟨v,right,hv⟩ := a.placeAt_slide root slides r r' t c.rightPoint
    refine ⟨limit,x,u,y,v,left,right,?_⟩
    rw [hu,hv,← Vector3.lerp_sub]
    exact Vector3.lerp_normSq_le _ _ lo hi d d'
  · intro all t mem
    simp at mem
    rcases mem with rfl | rfl <;> exact all _ (by decide) (by decide)

/-- A minimizing fraction of a slide and the squared distance at that fraction. -/
structure ClosestApproach where
  fraction : Rat
  gapSq : Rat
  deriving DecidableEq, Repr

/-- The offset between mounted points interpolates at the shared joint fraction. -/
theorem mountOffset_slide {d e : Vector3}
    (first : a.mountOffset root c (slideFrames slides 0) = .ok d)
    (last : a.mountOffset root c (slideFrames slides 1) = .ok e) (t : Rat) :
    a.mountOffset root c (slideFrames slides t) = .ok (d.lerp e t) := by
  obtain ⟨x,p,y,q,l,r,rfl⟩ := a.mountOffset_ok root c first
  obtain ⟨x',p',y',q',l',r',rfl⟩ := a.mountOffset_ok root c last
  obtain ⟨u,left,hu⟩ := a.placeAt_slide root slides l l' t c.leftPoint
  obtain ⟨v,right,hv⟩ := a.placeAt_slide root slides r r' t c.rightPoint
  simp only [mountOffset,left,right,hu,hv,Vector3.lerp_sub]

/-- Measure the smallest gap during a linear slide, irrespective of the
contact limit. Report a placement failure before computing any distance.
A constant relative offset gives fraction zero. -/
def closestSlide : Except (ContactIssue I S) ClosestApproach :=
  match a.mountOffset root c (slideFrames slides 0) with
  | .error e => .error e
  | .ok d =>
    match a.mountOffset root c (slideFrames slides 1) with
    | .error err => .error err
    | .ok e =>
      let u := d.closestFraction e
      .ok ⟨u,(d.lerp e u).normSq⟩

/-- The reported minimum is attained and bounds every gap on the segment. -/
theorem closestSlide_spec {m : ClosestApproach} (ok : a.closestSlide root c slides = .ok m) :
    0 ≤ m.fraction ∧ m.fraction ≤ 1 ∧
    ∀ t : Rat, 0 ≤ t → t ≤ 1 → ∃ d,
      a.mountOffset root c (slideFrames slides t) = .ok d ∧
      m.gapSq ≤ d.normSq ∧ (t = m.fraction → m.gapSq = d.normSq) := by
  unfold closestSlide at ok
  split at ok <;> try contradiction
  rename_i d first
  split at ok <;> try contradiction
  rename_i e last
  cases ok
  obtain ⟨lo,hi,best⟩ := d.closestFraction_spec e
  exact ⟨lo,hi,fun t l h => ⟨_,a.mountOffset_slide root c slides first last t,
    best t l h,fun eq => by rw [eq]⟩⟩

/-- Compare the measured gap with the limit to decide whether contact
occurs at least once, including a single instant of tangency. -/
theorem closestSlide_contact_iff {m : ClosestApproach}
    (ok : a.closestSlide root c slides = .ok m) (world : Rigid3) :
    (∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ a.MeetsContact root c (slideFrames slides t) world) ↔
      0 ≤ c.maxGap ∧ m.gapSq ≤ c.maxGap*c.maxGap := by
  obtain ⟨lo,hi,best⟩ := a.closestSlide_spec root c slides ok
  constructor
  · rintro ⟨t,l,h,hit⟩
    obtain ⟨d,found,le,_⟩ := best t l h
    obtain ⟨limit,bound⟩ := (a.mountOffset_contact root c found world).mp hit
    exact ⟨limit,Rat.le_trans le bound⟩
  · rintro ⟨limit,bound⟩
    obtain ⟨d,found,_,eq⟩ := best m.fraction lo hi
    exact ⟨_,lo,hi,(a.mountOffset_contact root c found world).mpr
      ⟨limit,by rw [← eq rfl]; exact bound⟩⟩

end Assembly
end Gamelib
