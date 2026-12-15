import Gamelib.Interaction.Scroll
import Gamelib.Space.Occlusion

namespace Gamelib

inductive ScrollIssue where
  | unavailable
  | noRoom
  | obscured
  deriving Repr, DecidableEq, Hashable

namespace ScrollView

variable (v : ScrollView)

/-- The targets use content coordinates. Fixed overlays use screen coordinates. -/
def Clear (targets overlays : List Rect) (p : Point2) : Prop :=
  ∀ t ∈ targets, v.Shows t p ∧ ∀ b ∈ overlays, ¬(v.clip p t).overlaps b

private def rig : CameraRig :=
  ⟨v.content,(min v.content.width v.screen.width,min v.content.height v.screen.height)⟩

private def subject (t : Rect) : CameraRig.Target Unit := ⟨(),t,v.rig.screen⟩

-- Trim anything before the screen origin before switching to unsigned local coordinates.
private def localBlock (b : Rect) : Rect :=
  ⟨b.x-v.screen.x,b.y-v.screen.y,b.x+b.width-max b.x v.screen.x,
    b.y+b.height-max b.y v.screen.y⟩

private theorem overlap_axis (s a n x w b k : Nat)
    (lo : a ≤ x) (hi : x+w ≤ a+n) :
    max (s+(x-a)) b < min (s+(x-a)+(min (a+n) (x+w)-max a x)) (b+k) ↔
    max x (a+(b-s)) < min (x+w) (a+(b-s)+(b+k-max b s)) := by
  omega

private theorem overlap_iff (p : Point2) (t b : Rect) (h : v.Shows t p) :
    (v.clip p t).overlaps b ↔ t.overlaps (CameraRig.atOrigin (v.content.offset p) (v.localBlock b)) := by
  obtain ⟨x,y,fit⟩ := h
  simp only [Rect.fits,Bool.and_eq_true,decide_eq_true_eq,window,clamp,
    Nat.min_eq_left x,Nat.min_eq_left y] at fit
  obtain ⟨⟨⟨⟨_,xl⟩,xh⟩,yl⟩,yh⟩ := fit
  simp only [Rect.overlaps,Bool.and_eq_true,decide_eq_true_eq]
  simp only [clip,window,clamp,
    Nat.min_eq_left x,Nat.min_eq_left y,localBlock,Rect.offset,CameraRig.atOrigin]
  exact and_congr (overlap_axis v.screen.x _ _ _ _ b.x b.width xl xh)
    (overlap_axis v.screen.y _ _ _ _ b.y b.height yl yh)

private theorem fits_iff (t : Rect) (ts : List Rect) (p : Point2) :
    v.rig.Fits ((t :: ts).map v.subject) (v.content.offset p) ↔
      ∀ a ∈ t :: ts, v.Shows a p := by
  simp only [CameraRig.Fits,List.forall_mem_map,subject]
  constructor
  · rintro ⟨bound,targets⟩ a mem
    have fit := (targets a mem).2
    simp only [Rect.fits,Bool.and_eq_true,decide_eq_true_eq] at bound
    simp only [CameraRig.viewport,rig,Rect.offset] at bound
    have x : p.1 ≤ v.limit.1 := by simp [limit]; omega
    have y : p.2 ≤ v.limit.2 := by simp [limit]; omega
    refine ⟨x,y,?_⟩
    simpa [window,clamp,Nat.min_eq_left x,Nat.min_eq_left y,CameraRig.atOrigin,
      CameraRig.screen,rig,Rect.offset] using fit
  · intro all
    obtain ⟨x,y,first⟩ := all t (by simp)
    have pos : 0 < v.rig.size.1 ∧ 0 < v.rig.size.2 := by
      simp [Rect.fits] at first
      simp only [window] at first
      simp only [rig]
      omega
    constructor
    · simp only [Rect.fits,Bool.and_eq_true,decide_eq_true_eq]
      simp only [CameraRig.viewport,Rect.offset]
      simp only [limit] at x y
      simp only [rig] at pos ⊢
      omega
    · intro a m
      refine ⟨by simp [CameraRig.screen,Rect.fits,pos.1,pos.2],?_⟩
      simpa [window,clamp,Nat.min_eq_left x,Nat.min_eq_left y,CameraRig.atOrigin,
        CameraRig.screen,rig,Rect.offset] using (all a m).2.2

variable (target : Rect) (others overlays : List Rect)

private theorem clear_iff (p : Point2) :
    v.rig.Unobscured ((target :: others).map v.subject) (overlays.map v.localBlock)
      (v.content.offset p) ↔ v.Clear (target :: others) overlays p := by
  rw [CameraRig.Unobscured,v.fits_iff]
  simp only [List.forall_mem_map,subject]
  constructor
  · rintro ⟨fits,avoid⟩ t m
    exact ⟨fits t m,fun b n hit => avoid t m b n ((v.overlap_iff p t b (fits t m)).mp hit)⟩
  · intro ok
    exact ⟨fun t m => (ok t m).1,fun t m b n hit =>
      (ok t m).2 b n ((v.overlap_iff p t b (ok t m).1).mpr hit)⟩

private def toOffset (origin : Point2) : Point2 :=
  (origin.1-v.content.x,origin.2-v.content.y)

/-- Show the target and any companions without crossing fixed screen overlays.
Minimize total horizontal and vertical movement from the requested offset. -/
def resolveClear (current : Point2) : Except ScrollIssue Point2 :=
  match v.rig.frameClear ((target :: others).map v.subject) (overlays.map v.localBlock)
      (v.content.offset current) with
  | .error _ => .error .noRoom
  | .ok none => .error .obscured
  | .ok (some origin) => .ok (v.toOffset origin)

/-- Return only the offset. Use resolveClear to distinguish space and overlay failures. -/
def revealClear (current : Point2) : Option Point2 :=
  (v.resolveClear target others overlays current).toOption

private theorem offset_travel (p q : Point2) :
    CameraRig.travel (v.content.offset p) (v.content.offset q) = CameraRig.travel p q := by
  simp [CameraRig.travel,Rect.offset]
  omega

private theorem offset_inv (origin : Point2) (h : v.rig.bounds.fits (v.rig.viewport origin)) :
    v.content.offset (v.toOffset origin) = origin := by
  simp only [Rect.fits,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [rig,CameraRig.viewport] at h
  simp [Rect.offset,toOffset,Prod.ext_iff]
  omega

theorem resolveClear_spec (current : Point2) :
    match v.resolveClear target others overlays current with
    | .error .unavailable => False
    | .error .noRoom => ∀ p, ¬v.Clear (target :: others) [] p
    | .error .obscured => (∃ p, v.Clear (target :: others) [] p) ∧
        ∀ p, ¬v.Clear (target :: others) overlays p
    | .ok p => v.Clear (target :: others) overlays p ∧
        ∀ q, v.Clear (target :: others) overlays q →
          CameraRig.travel p current ≤ CameraRig.travel q current := by
  have spec := v.rig.frameClear_spec ((target :: others).map v.subject)
    (overlays.map v.localBlock) (v.content.offset current)
  unfold resolveClear
  cases h : v.rig.frameClear _ _ _ <;> rw [h] at spec
  · exact fun p clear => spec.2 (v.content.offset p) ((v.clear_iff _ _ [] _).mpr clear).1
  · rename_i result
    cases result with
    | none =>
      refine ⟨?_,fun p clear => spec.2 (v.content.offset p) ((v.clear_iff _ _ _ _).mpr clear)⟩
      obtain ⟨origin,fit⟩ := spec.1
      have inv := v.offset_inv origin fit.1
      refine ⟨v.toOffset origin,fun t m => ⟨?_,by simp⟩⟩
      exact (v.fits_iff target others _).mp (by rw [inv]; exact fit) t m
    | some origin =>
      obtain ⟨ok,best⟩ := spec
      have inv := v.offset_inv origin ok.1.1
      refine ⟨(v.clear_iff _ _ _ _).mp (by rw [inv]; exact ok),?_⟩
      intro q clear
      have le := best _ ((v.clear_iff _ _ _ _).mpr clear)
      rw [← v.offset_travel (v.toOffset origin),← v.offset_travel q,inv]
      exact le

theorem revealClear_spec (current : Point2) :
    match v.revealClear target others overlays current with
    | none => ∀ p, ¬v.Clear (target :: others) overlays p
    | some p => v.Clear (target :: others) overlays p ∧
        ∀ q, v.Clear (target :: others) overlays q →
          CameraRig.travel p current ≤ CameraRig.travel q current := by
  have spec := v.resolveClear_spec target others overlays current
  unfold revealClear
  cases h : v.resolveClear target others overlays current <;> rw [h] at spec
  · rename_i reason
    cases reason with
    | unavailable => contradiction
    | noRoom => exact fun p clear => spec p (fun t m => ⟨(clear t m).1,by simp⟩)
    | obscured => exact spec.2
  · exact spec

end ScrollView

/-- Follow the first visible, enabled match and keep its companions clear of
fixed overlays. Supply only the overlays active in the current state. -/
def Panel.revealFocusClear {I C K A : Type} [DecidableEq I] (p : Panel I C K A)
    (screen : Rect) (ctx : C) (id : I) (others overlays : List Rect) (offset : Point2) :=
  let view : ScrollView := ⟨p.viewport,screen⟩
  (p.focusFrame ctx id).bind fun frame => view.revealClear frame others overlays offset

end Gamelib
