import Gamelib.Interaction.Interface

namespace Gamelib

/-- A screen rectangle displays part of a content rectangle. Offsets start at
the content's top left, independently of both rectangles' origins. -/
structure ScrollView where
  content : Rect
  screen : Rect
  deriving Repr, DecidableEq

namespace ScrollView

variable (v : ScrollView)

def limit : Point2 :=
  (v.content.width - v.screen.width, v.content.height - v.screen.height)

def clamp (p : Point2) : Point2 := (min p.1 v.limit.1, min p.2 v.limit.2)

/-- The visible rectangle in content coordinates. A short document leaves blank
space on the right or bottom of the screen. -/
def window (p : Point2) : Rect :=
  ⟨v.content.x + (v.clamp p).1, v.content.y + (v.clamp p).2,
    min v.content.width v.screen.width, min v.content.height v.screen.height⟩

def Shows (target : Rect) (p : Point2) : Prop :=
  p.1 ≤ v.limit.1 ∧ p.2 ≤ v.limit.2 ∧ (v.window p).fits target

private def shift (base size span first len current : Nat) :=
  min (min (size - span) (first - base)) (max current (first + len - (base + span)))

/-- Move each axis the least distance needed to expose the entire target.
Reject empty targets, targets outside the document and oversized targets. -/
def reveal (target : Rect) (current : Point2) : Option Point2 :=
  if v.content.fits target ∧ target.width ≤ v.screen.width ∧ target.height ≤ v.screen.height then
    some (shift v.content.x v.content.width v.screen.width target.x target.width current.1,
          shift v.content.y v.content.height v.screen.height target.y target.height current.2)
  else none

private theorem shift_spec (b n w a k p : Nat) (lo : b ≤ a) (hi : a+k ≤ b+n) (small : k ≤ w) :
    let x := shift b n w a k p
    x ≤ n-w ∧ b+x ≤ a ∧ a+k ≤ b+x+min n w ∧
    ∀ y, y ≤ n-w → b+y ≤ a → a+k ≤ b+y+min n w → min p y ≤ x ∧ x ≤ max p y := by
  simp only [shift]
  refine ⟨by omega,by omega,by omega,?_⟩
  intros
  constructor <;> omega

/-- Each coordinate lies between the initial offset and every feasible offset. -/
theorem reveal_spec {t : Rect} {p q : Point2} (h : v.reveal t p = some q) :
    v.Shows t q ∧ ∀ u, v.Shows t u →
      min p.1 u.1 ≤ q.1 ∧ q.1 ≤ max p.1 u.1 ∧
      min p.2 u.2 ≤ q.2 ∧ q.2 ≤ max p.2 u.2 := by
  unfold reveal at h
  split at h
  · rename_i good
    cases h
    simp only [Rect.fits,Bool.and_eq_true,decide_eq_true_eq] at good
    obtain ⟨⟨⟨⟨⟨⟨w,h⟩,l⟩,r⟩,a⟩,b⟩,sw,sh⟩ := good
    obtain ⟨xl,xlo,xhi,xbest⟩ := shift_spec _ _ _ _ _ p.1 l r sw
    obtain ⟨yl,ylo,yhi,ybest⟩ := shift_spec _ _ _ _ _ p.2 a b sh
    constructor
    · simp only [Shows,window,clamp,limit,Nat.min_eq_left xl,Nat.min_eq_left yl,
        Rect.fits,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨xl,yl,⟨⟨⟨⟨w,h⟩,xlo⟩,xhi⟩,ylo⟩,yhi⟩
    · rintro u ⟨ux,uy,fit⟩
      simp only [window,clamp,Nat.min_eq_left ux,Nat.min_eq_left uy,
        Rect.fits,Bool.and_eq_true,decide_eq_true_eq] at fit
      obtain ⟨⟨⟨⟨_,x⟩,xx⟩,y⟩,yy⟩ := fit
      exact ⟨(xbest _ ux x xx).1,(xbest _ ux x xx).2,ybest _ uy y yy⟩
  · contradiction

theorem reveal_iff (t : Rect) (p : Point2) :
    (v.reveal t p).isSome ↔ ∃ q, v.Shows t q := by
  constructor
  · intro h
    obtain ⟨q,e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨q,(v.reveal_spec e).1⟩
  · rintro ⟨q,x,y,fit⟩
    simp only [window,clamp,Nat.min_eq_left x,Nat.min_eq_left y,Rect.fits,
      Bool.and_eq_true,decide_eq_true_eq] at fit
    simp [limit] at x y
    simp [reveal,Rect.fits]
    omega

/-- Translate screen coordinates before calling a content handler. Use this
only for points in the displayed portion of the document. -/
def toContent (offset p : Point2) : Point2 :=
  (v.window offset).offset (p.1 - v.screen.x,p.2 - v.screen.y)

/-- Clip to the visible content before translating to screen coordinates. -/
def clip (offset : Point2) (r : Rect) : Rect :=
  let w := v.window offset
  let shared := w.intersection r
  ⟨v.screen.x + (r.x-w.x),v.screen.y + (r.y-w.y),shared.width,shared.height⟩

private theorem clip_axis (screen base span first len p : Nat) :
    let start := screen + (first-base)
    (start ≤ p ∧ p < start + (min (base+span) (first+len) - max base first)) ↔
      screen ≤ p ∧ base+(p-screen) < base+span ∧
      first ≤ base+(p-screen) ∧ base+(p-screen) < first+len := by
  dsimp only
  omega

theorem clip_contains (offset p : Point2) (r : Rect) :
    (v.clip offset r).contains p ↔ v.screen.contains p ∧
      (v.window offset).contains (v.toContent offset p) ∧ r.contains (v.toContent offset p) := by
  have dims : (v.window offset).width ≤ v.screen.width ∧
      (v.window offset).height ≤ v.screen.height := by simp [window]; omega
  simp only [Rect.contains,decide_eq_true_eq]
  simp only [clip,Rect.intersection,toContent,Rect.offset]
  rw [← and_assoc]
  simp only [clip_axis]
  omega

theorem window_inside {offset p : Point2} (h : (v.window offset).contains p) :
    v.content.contains p := by
  simp [Rect.contains] at h ⊢
  simp only [window,clamp,limit] at h
  omega

variable {I C K A : Type}

private def project (offset : Point2) (w : Widget I C K A) : Option (Widget I C K A) :=
  let b := v.clip offset w.frame
  if 0 < b.width ∧ 0 < b.height then
    some {w with frame := b, handle := fun k p => w.handle k (v.toContent offset p)}
  else none

private theorem projected_hit (offset p : Point2) (ctx : C) (w : Widget I C K A) :
    (v.project offset w).any (fun b => b.visible ctx && b.frame.contains p) =
      (v.screen.contains p && (v.window offset).contains (v.toContent offset p) &&
       (w.visible ctx && w.frame.contains (v.toContent offset p))) := by
  have hit := v.clip_contains offset p w.frame
  apply Bool.eq_iff_iff.mpr
  unfold project
  dsimp only
  split
  · simp [hit,and_comm,and_assoc,and_left_comm]
  · have miss : ¬(v.clip offset w.frame).contains p := by
      simp [Rect.contains]
      omega
    rw [hit] at miss
    simp
    grind

end ScrollView

namespace Panel

variable {I C K A : Type} (p : Panel I C K A)

/-- Find the first visible, enabled frame with the requested ID. -/
def focusFrame [DecidableEq I] (ctx : C) (id : I) :=
  (p.widgets.find? fun w => w.id == id && w.visible ctx && w.enabled ctx).map Widget.frame

theorem focusFrame_iff [DecidableEq I] (ctx : C) (id : I) :
    (p.focusFrame ctx id).isSome ↔ id ∈ p.focusOrder ctx := by
  simp [focusFrame,List.find?_isSome,focusOrder,shown,List.mem_map,and_assoc,and_comm,and_left_comm]

/-- Follow an enabled, visible widget on the original panel. IDs must be unique
to identify a single widget. With duplicates, use the first eligible match. -/
def revealFocus [DecidableEq I] (screen : Rect) (ctx : C) (id : I) (offset : Point2) :=
  let view : ScrollView := ⟨p.viewport,screen⟩
  (p.focusFrame ctx id).bind fun frame => view.reveal frame offset

/-- A screen-space panel for pointer input. Keep focus navigation on the original
panel so controls beyond the current window remain reachable. -/
def scrolled (screen : Rect) (offset : Point2) : Panel I C K A :=
  let view : ScrollView := ⟨p.viewport,screen⟩
  ⟨screen,p.widgets.filterMap (view.project offset)⟩

private theorem projected_ids (v : ScrollView) (offset : Point2) (ws : List (Widget I C K A)) :
    ((ws.filterMap (v.project offset)).map Widget.id).Sublist (ws.map Widget.id) := by
  induction ws with
  | nil => exact .slnil
  | cons w ws ih =>
    rw [List.filterMap_cons,List.map_cons]
    cases h : v.project offset w with
    | none => exact .cons _ ih
    | some b =>
      unfold ScrollView.project at h
      dsimp only at h
      split at h
      · cases h
        exact .cons_cons _ ih
      · contradiction

/-- Projection clips every frame to the screen, even if a source frame
extends beyond the content. Only the retained IDs need to be distinct. -/
theorem scrolled_valid_iff [DecidableEq I] (screen : Rect) (offset : Point2) :
    (p.scrolled screen offset).valid ↔
      ((p.scrolled screen offset).widgets.map Widget.id).Nodup := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨And.left,fun unique => ⟨unique,?_⟩⟩
  let v : ScrollView := ⟨p.viewport,screen⟩

  intro b m
  obtain ⟨w,_,eq⟩ := List.mem_filterMap.mp m
  unfold ScrollView.project at eq
  dsimp only at eq
  split at eq
  · rename_i pos
    cases eq
    let r := v.clip offset w.frame
    have size : 0 < r.width ∧ 0 < r.height := pos
    have edge : r.contains (r.x+r.width-1,r.y+r.height-1) := by simp [Rect.contains]; omega
    have corner : r.contains (r.x,r.y) := by simp [Rect.contains]; omega
    have lo : screen.contains (r.x,r.y) := ((v.clip_contains _ _ _).mp corner).1
    have hi : screen.contains (r.x+r.width-1,r.y+r.height-1) :=
      ((v.clip_contains _ _ _).mp edge).1
    change screen.fits r
    simp [Rect.contains,Rect.fits] at lo hi ⊢
    omega
  · contradiction

theorem scrolled_valid [DecidableEq I] (screen : Rect) (offset : Point2) (ok : p.valid) :
    (p.scrolled screen offset).valid := by
  rw [scrolled_valid_iff]
  exact (projected_ids ⟨p.viewport,screen⟩ offset p.widgets).nodup
    (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)

theorem scrolled_focusOrder (screen : Rect) (offset : Point2) (ctx : C) :
    ((p.scrolled screen offset).focusOrder ctx).Sublist (p.focusOrder ctx) := by
  simp only [scrolled,focusOrder,shown]
  induction p.widgets with
  | nil => exact .slnil
  | cons w ws ih =>
    rw [List.filterMap_cons]
    cases h : (ScrollView.mk p.viewport screen).project offset w with
    | none =>
      cases vis : w.visible ctx <;> cases on : w.enabled ctx <;>
        simp only [List.filter_cons,vis,on,Bool.false_eq_true,↓reduceIte,List.map_cons] <;>
          first | exact ih | exact .cons _ ih
    | some b =>
      unfold ScrollView.project at h
      dsimp only at h
      split at h
      · cases h
        cases vis : w.visible ctx <;> cases on : w.enabled ctx <;>
          simp only [List.filter_cons,vis,on,Bool.false_eq_true,↓reduceIte,List.map_cons] <;>
            first | exact ih | exact .cons_cons _ ih
      · contradiction

private theorem scrolled_input (screen : Rect) (offset : Point2) (ctx : C) (pt : Point2) :
    let v : ScrollView := ⟨p.viewport,screen⟩
    let q := v.toContent offset pt
    let panel := p.scrolled screen offset
    (panel.hit ctx pt, fun k => panel.binding.resolve ctx ⟨(),k,pt⟩) =
      if screen.contains pt && (v.window offset).contains q then
        (p.hit ctx q, fun k => p.binding.resolve ctx ⟨(),k,q⟩)
      else (none,fun _ => none) := by
  let v : ScrollView := ⟨p.viewport,screen⟩
  let q := v.toContent offset pt
  have projected := fun w : Widget I C K A => v.projected_hit offset pt ctx w
  dsimp only
  simp only [hit,binding,top,scrolled,List.findRev?_eq_find?_reverse,← List.filterMap_reverse,
    List.find?_filterMap,ScrollView.projected_hit]
  by_cases inside : screen.contains pt
  · by_cases visible : (v.window offset).contains q
    · have inDoc : p.viewport.contains q := v.window_inside visible
      unfold q v at visible inDoc
      simp only [inside,visible,inDoc,Bool.true_and,ite_true]
      cases h : p.widgets.reverse.find? (fun w => w.visible ctx && w.frame.contains q) with
      | none => rfl
      | some w =>
        have found := List.find?_some h
        have live := projected w
        unfold q v at found
        unfold v at live
        simp only [inside,visible,found,Bool.true_and] at live
        simp only [Option.bind_some]
        unfold ScrollView.project at live ⊢
        dsimp only at live ⊢
        split at live
        · rename_i ok
          rw [ite_eq_left ok]
          rfl
        · contradiction
    · have noHit : p.widgets.reverse.find? (fun _ => false) = none := by simp [List.find?_eq_none]
      unfold q v at visible
      simp [inside,visible,noHit]
  · simp [inside]

/-- The hit ID follows the same coordinate translation as the action.
Blank screen space and disabled foreground widgets produce no hit. -/
theorem scrolled_hit (screen : Rect) (offset : Point2) (ctx : C) (pt : Point2) :
    let v : ScrollView := ⟨p.viewport,screen⟩
    let q := v.toContent offset pt
    (p.scrolled screen offset).hit ctx pt =
      if screen.contains pt && (v.window offset).contains q then p.hit ctx q else none := by
  simpa only [apply_ite Prod.fst] using congrArg Prod.fst (p.scrolled_input screen offset ctx pt)

theorem scrolled_binding (screen : Rect) (offset : Point2) (ctx : C) (i : Input Unit K Point2) :
    let v : ScrollView := ⟨p.viewport,screen⟩
    let q := v.toContent offset i.value
    (p.scrolled screen offset).binding.resolve ctx i =
      if screen.contains i.value && (v.window offset).contains q then
        p.binding.resolve ctx {i with value := q}
      else none := by
  let read := fun x : Option I × (K → Option A) => x.2 i.control
  simpa only [apply_ite read] using congrArg read (p.scrolled_input screen offset ctx i.value)

/-- Intersect widget frames with the viewport and drop empty intersections.
Use this panel for size and overlap checks on the screen. Keep the original
panel for navigation to controls outside the viewport. -/
def trimToViewport : Panel I C K A := p.scrolled p.viewport (0,0)

private theorem same_window (r : Rect) : (ScrollView.mk r r).window (0,0) = r := by
  simp [ScrollView.window,ScrollView.clamp]

private theorem same_point (r : Rect) (pt : Point2) (inside : r.contains pt) :
    (ScrollView.mk r r).toContent (0,0) pt = pt := by
  simp [ScrollView.toContent,same_window,Rect.offset,Prod.ext_iff]
  simp [Rect.contains] at inside
  omega

theorem trimToViewport_hit (ctx : C) (pt : Point2) :
    p.trimToViewport.hit ctx pt = p.hit ctx pt := by
  rw [trimToViewport,scrolled_hit]
  by_cases inside : p.viewport.contains pt
  · simp [same_window,same_point _ _ inside,inside]
  · simp [inside,hit,top]

theorem trimToViewport_binding (ctx : C) (i : Input Unit K Point2) :
    p.trimToViewport.binding.resolve ctx i = p.binding.resolve ctx i := by
  rw [trimToViewport,scrolled_binding]
  by_cases inside : p.viewport.contains i.value
  · simp [same_window,same_point _ _ inside,inside]
  · simp [inside,binding,top]

theorem trimToViewport_valid [DecidableEq I] (unique : (p.widgets.map Widget.id).Nodup) :
    p.trimToViewport.valid := by
  rw [trimToViewport,scrolled_valid_iff]
  exact (projected_ids ⟨p.viewport,p.viewport⟩ (0,0) p.widgets).nodup unique

private theorem same_clip (r b : Rect) : (ScrollView.mk r r).clip (0,0) b = r.intersection b := by
  simp only [ScrollView.clip,same_window,Rect.intersection,Rect.mk.injEq]
  simp only [and_true]
  omega

/-- Retain each overlapping frame in declaration order, including hidden
or disabled widgets. Visibility and enablement still depend on context. -/
theorem trimToViewport_frames :
    p.trimToViewport.widgets.map Widget.frame =
      (p.widgets.filter fun w => p.viewport.overlaps w.frame).map
        fun w => p.viewport.intersection w.frame := by
  simp only [trimToViewport,scrolled]
  induction p.widgets with
  | nil => rfl
  | cons w ws ih =>
    rw [List.filterMap_cons,List.filter_cons]
    have pos : (0 < (p.viewport.intersection w.frame).width ∧
        0 < (p.viewport.intersection w.frame).height) ↔ p.viewport.overlaps w.frame := by
      simp [Rect.intersection,Rect.overlaps]
      omega
    simp only [ScrollView.project,same_clip,pos] at ih ⊢
    cases p.viewport.overlaps w.frame <;> simp [ih]

theorem trimToViewport_focusOrder (ctx : C) :
    (p.trimToViewport.focusOrder ctx).Sublist (p.focusOrder ctx) :=
  p.scrolled_focusOrder p.viewport (0,0) ctx

end Panel
end Gamelib
