import Gamelib.Interaction.Interface
import Gamelib.Space.Clearance.Free
import Gamelib.Space.Clearance.Patch

namespace Gamelib.Panel
variable {I S K A : Type} [DecidableEq I]

private def locate (s : S) (id : I) (view : Rect) (covered : List Rect) :
    List (Widget I S K A) → Option (Point2 → Option Rect)
  | [] => none
  | w::ws =>
    if w.id = id then
      if w.visible s && w.enabled s && view.fits w.frame then some (w.frame.findSpace covered)
      else none
    else locate s id view (if w.visible s then w.frame :: covered else covered) ws

private def seek (s : S) (id : I) (size : Point2) (view : Rect) (covered : List Rect)
    (ws : List (Widget I S K A)) : Option Rect :=
  (locate s id view covered ws).bind (· size)

private theorem seek_cons (s : S) (id : I) (size : Point2) (view : Rect) (covered : List Rect)
    (w : Widget I S K A) (ws : List (Widget I S K A)) :
    seek s id size view covered (w::ws) =
      if w.id = id then
        if w.visible s && w.enabled s && view.fits w.frame then w.frame.findSpace covered size
        else none
      else seek s id size view (if w.visible s then w.frame :: covered else covered) ws := by
  unfold seek
  rw [locate]
  split <;> try split
  all_goals rfl

/-- Prepare one widget for repeated size queries. Invalid panels and missing,
hidden or disabled targets return `none`. A fully covered target still yields
a finder, but every size query fails. -/
def prepareExposure (p : Panel I S K A) (s : S) (id : I) : Option (Point2 → Option Rect) :=
  if p.valid then locate s id p.viewport [] p.widgets.reverse else none

private theorem locate_iff (s : S) (id : I) (view : Rect) (covered : List Rect)
    (ws : List (Widget I S K A)) (unique : (ws.map Widget.id).Nodup)
    (valid : ∀ w ∈ ws, view.fits w.frame) :
    (locate s id view covered ws).isSome ↔
      ∃ w ∈ ws, w.visible s ∧ w.enabled s ∧ w.id = id := by
  induction ws generalizing covered with
  | nil => simp [locate]
  | cons w ws ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    simp only [List.forall_mem_cons] at valid
    rw [locate]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    split
    · rename_i eq
      have missing : ¬ ∃ b ∈ ws, b.visible s ∧ b.enabled s ∧ b.id = id := by
        rintro ⟨b,mem,_,_,same⟩
        exact unique.1 (List.mem_map.mpr ⟨b,mem,same.trans eq.symm⟩)
      simp [eq,valid.1,missing]
    · rename_i ne
      simp [ne,ih _ unique.2 valid.2]

theorem prepareExposure_iff (p : Panel I S K A) (s : S) (id : I) :
    (p.prepareExposure s id).isSome ↔ p.valid ∧ id ∈ p.focusOrder s := by
  unfold prepareExposure
  split
  · rename_i ok
    rw [and_iff_right ok]
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    rw [locate_iff _ _ _ _ _ (by rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr ok.1)
      (by simpa using ok.2)]
    simp [focusOrder,shown,List.mem_map,and_comm,and_left_comm]
  · simp_all

/-- Find an exposed rectangle on a visible enabled widget. Disabled overlays block input. -/
def exposed (p : Panel I S K A) (s : S) (id : I) (size : Point2) : Option Rect :=
  if p.valid then seek s id size p.viewport [] p.widgets.reverse else none

theorem prepareExposure_eq (p : Panel I S K A) (s : S) (id : I) (size : Point2) :
    (p.prepareExposure s id).bind (· size) = p.exposed s id size := by
  unfold prepareExposure exposed
  split <;> rfl

private theorem seek_sound (s : S) (id : I) (size pt : Point2) (view : Rect)
    (covered : List Rect) (ws : List (Widget I S K A)) (r : Rect)
    (found : seek s id size view covered ws = some r) (inside : r.contains pt) :
    view.contains pt ∧ (∀ b ∈ covered, b.contains pt = false) ∧
    ((ws.find? fun w => w.visible s && w.frame.contains pt).map
      fun w => (w.id,w.enabled s)) = some (id,true) := by
  induction ws generalizing covered with
  | nil => simp [seek,locate] at found
  | cons w ws ih =>
    rw [seek_cons] at found
    split at found
    · rename_i eq
      split at found
      · rename_i active
        simp only [Bool.and_eq_true] at active
        have free := (Rect.findSpace_sound found).2.2
        simp only [Rect.clear,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at free
        have hit := Rect.contained free.1 inside
        refine ⟨Rect.contained active.2 hit,?_,by simp [active.1.1,hit,eq,active.1.2]⟩
        intro b hb
        apply Bool.eq_false_iff.mpr
        exact fun h => Bool.eq_false_iff.mp (free.2 b hb) (Rect.shared inside h)
      · contradiction
    · obtain ⟨viewOK,free,hit⟩ := ih _ found
      cases vis : w.visible s with
      | false => exact ⟨viewOK,by simpa [vis] using free,by simpa [vis] using hit⟩
      | true =>
        simp [vis] at free
        exact ⟨viewOK,free.2,by simpa [vis,free.1] using hit⟩

theorem exposed_sound {p : Panel I S K A} {s : S} {id : I} {size pt : Point2} {r : Rect}
    (found : p.exposed s id size = some r) (inside : r.contains pt) :
    ((p.top s pt).map fun w => (w.id,w.enabled s)) = some (id,true) := by
  unfold exposed at found
  split at found
  · obtain ⟨view,_,hit⟩ := seek_sound s id size pt p.viewport [] p.widgets.reverse r found inside
    simpa [top,view,List.findRev?_eq_find?_reverse] using hit
  · contradiction

private theorem seek_size (s : S) (id : I) (size : Point2) (view : Rect)
    (covered : List Rect) (ws : List (Widget I S K A)) (r : Rect)
    (found : seek s id size view covered ws = some r) :
    r.width = size.1 ∧ r.height = size.2 ∧ view.fits r := by
  induction ws generalizing covered with
  | nil => contradiction
  | cons w ws ih =>
    rw [seek_cons] at found
    split at found
    · split at found
      · rename_i active
        obtain ⟨width,height,free⟩ := Rect.findSpace_sound found
        refine ⟨width,height,?_⟩
        simp [Rect.clear,Rect.fits] at active free ⊢
        omega
      · contradiction
    · exact ih _ found

private theorem seek_complete (s : S) (id : I) (size : Point2) (view r : Rect)
    (width : r.width = size.1) (height : r.height = size.2) (fits : view.fits r)
    (covered : List Rect) (ws : List (Widget I S K A))
    (unique : (ws.map Widget.id).Nodup) (valid : ∀ w ∈ ws, view.fits w.frame)
    (free : ∀ b ∈ covered, r.overlaps b = false)
    (hits : ∀ pt, r.contains pt →
      ∃ w, ws.find? (fun w => w.visible s && w.frame.contains pt) = some w ∧
        w.id = id ∧ w.enabled s) :
    (seek s id size view covered ws).isSome := by
  have first : r.contains (r.x,r.y) := by simp [Rect.contains]; simp [Rect.fits] at fits; omega
  induction ws generalizing covered with
  | nil => simpa using hits _ first
  | cons w ws ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    simp only [List.forall_mem_cons] at valid
    rw [seek_cons]
    split
    · rename_i eq
      have owns (pt) (inside : r.contains pt) :
          w.visible s ∧ w.frame.contains pt ∧ w.enabled s := by
        obtain ⟨v,find,vi,on⟩ := hits _ inside
        rw [List.find?_cons] at find
        split at find
        · rename_i yes
          cases find
          exact ⟨(Bool.and_eq_true_iff.mp yes).1,(Bool.and_eq_true_iff.mp yes).2,on⟩
        · exact False.elim (unique.1 (List.mem_map.mpr
            ⟨v,List.mem_of_find?_eq_some find,vi.trans eq.symm⟩))
      obtain ⟨vis,lo,on⟩ := owns _ first
      rw [ite_eq_left (by simp [vis,on,valid.1]),Rect.findSpace_iff]
      refine ⟨r,width,height,?_⟩
      simp only [Rect.clear,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true']
      refine ⟨?_,free⟩
      simp [Rect.fits] at fits
      have hi := (owns (r.x+r.width-1,r.y+r.height-1) (by simp [Rect.contains]; omega)).2.1
      simp [Rect.contains,Rect.fits] at lo hi ⊢
      omega
    · rename_i ne
      have skip (pt) (inside : r.contains pt) :
          (w.visible s && w.frame.contains pt) = false := by
        obtain ⟨v,find,vi,_⟩ := hits _ inside
        rw [List.find?_cons] at find
        split at find
        · cases find; contradiction
        · simp_all
      apply ih _ unique.2 valid.2
      · split
        · rename_i vis
          refine List.forall_mem_cons.mpr ⟨?_,free⟩
          apply Bool.eq_false_iff.mpr
          intro overlap
          obtain ⟨pt,inside,covered⟩ := (Rect.overlaps_iff ..).mp overlap
          simpa [vis,covered] using skip pt inside
        · exact free
      · intro pt inside
        simpa [List.find?_cons,skip pt inside] using hits pt inside

/-- Every pixel of the returned rectangle hits the named widget. -/
theorem exposed_patch {p : Panel I S K A} {s : S} {id : I} {size : Point2} {r : Rect}
    (eq : p.exposed s id size = some r) :
    p.valid ∧ p.viewport.Patch size (fun pt => decide (p.hit s pt = some id)) r := by
  have search := eq
  unfold exposed at search
  split at search
  · rename_i valid
    obtain ⟨w,h,fit⟩ := seek_size _ _ _ _ _ _ _ search
    refine ⟨valid,w,h,fit,?_⟩
    intro pt inside
    have top := exposed_sound eq inside
    obtain ⟨widget,e,both⟩ := Option.map_eq_some_iff.mp top
    simp at both
    simp [hit,e,both,guard]
  · contradiction

/-- A valid panel has an exposed patch exactly when every point of some
rectangle of the requested size hits the target. Handlers are irrelevant. -/
theorem exposed_iff (p : Panel I S K A) (s : S) (id : I) (size : Point2) :
    (p.exposed s id size).isSome ↔ p.valid ∧
      ∃ r, p.viewport.Patch size (fun pt => decide (p.hit s pt = some id)) r := by
  constructor
  · rintro found
    obtain ⟨r,eq⟩ := Option.isSome_iff_exists.mp found
    exact ⟨(exposed_patch eq).1,r,(exposed_patch eq).2⟩
  · rintro ⟨valid,r,w,h,fit,hits⟩
    rw [exposed,ite_eq_left valid]
    simp [Panel.valid] at valid
    apply seek_complete s id size p.viewport r w h fit [] p.widgets.reverse
    · rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr valid.1
    · simpa using valid.2
    · simp
    · intro pt inside
      have e := of_decide_eq_true (hits pt inside)
      have view := Rect.contained fit inside
      simp only [hit,top,view,ite_true,List.findRev?_eq_find?_reverse] at e
      cases find : p.widgets.reverse.find? (fun w => w.visible s && w.frame.contains pt) with
      | none => simp [find] at e
      | some v =>
        refine ⟨v,rfl,?_⟩
        cases on : v.enabled s <;> simp [find,on,guard,failure,pure] at e ⊢
        exact e

/-- A snapshot of a valid panel in one context. Each focus candidate
retains a size query with its own stack of visible blockers. -/
structure ExposureIndex (I : Type) where
  private mk ::
  viewport : Rect
  queries : List (I × (Point2 → Option Rect))

-- Walking front to back lets adjacent candidates share the blocker list.
-- Prepending queries restores focus order without reversing the result.
private def collect (s : S) (covered : List Rect)
    (acc : List (I × (Point2 → Option Rect))) :
    List (Widget I S K A) → List (I × (Point2 → Option Rect))
  | [] => acc
  | w :: ws =>
    if w.visible s then
      let next := if w.enabled s then (w.id,w.frame.findSpace covered) :: acc else acc
      collect s (w.frame :: covered) next ws
    else collect s covered acc ws

private def live (s : S) (ws : List (Widget I S K A)) :=
  ((ws.filter (·.visible s)).filter (·.enabled s)).map Widget.id

private theorem collect_eq (s : S) (view : Rect) (covered : List Rect)
    (acc : List (I × (Point2 → Option Rect))) (ws : List (Widget I S K A))
    (unique : (ws.map Widget.id).Nodup) (valid : ∀ w ∈ ws, view.fits w.frame) :
    collect s covered acc ws =
      ((live s ws).map fun id => (id,fun size => seek s id size view covered ws)).reverse ++ acc := by
  induction ws generalizing covered acc with
  | nil => simp [collect,live]
  | cons w ws ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    simp only [List.forall_mem_cons] at valid
    let next := if w.visible s then w.frame :: covered else covered
    have tail : ((live s ws).map fun id =>
        (id,fun size => seek s id size view covered (w :: ws))) =
        ((live s ws).map fun id => (id,fun size => seek s id size view next ws)) := by
      apply List.map_congr_left
      intro id mem
      have diff : w.id ≠ id := by
        obtain ⟨b,m,eq⟩ := List.mem_map.mp mem
        exact fun h => unique.1 (List.mem_map.mpr
          ⟨b,(List.mem_filter.mp (List.mem_filter.mp m).1).1,eq.trans h.symm⟩)
      simp only [seek_cons,diff,↓reduceIte,next]
    have step : live s (w :: ws) =
        if w.visible s && w.enabled s then w.id :: live s ws else live s ws := by
      cases vis : w.visible s <;> cases on : w.enabled s <;> simp [live,vis,on]
    cases vis : w.visible s <;> cases on : w.enabled s <;>
      simp only [step,vis,on,Bool.and_true,Bool.and_false,Bool.false_eq_true,↓reduceIte,
        List.map_cons,tail,collect,List.reverse_cons,List.append_assoc,List.singleton_append] <;>
      simp [next,vis,ih _ _ unique.2 valid.2,seek_cons,on,valid.1]

private theorem collect_panel (p : Panel I S K A) (s : S) (ok : p.valid) :
    collect s [] [] p.widgets.reverse =
      (p.focusOrder s).map fun id => (id,fun size => seek s id size p.viewport [] p.widgets.reverse) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  rw [collect_eq s p.viewport _ _ _
    (by rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr ok.1)
    (by simpa using ok.2)]
  simp only [live,focusOrder,shown,List.filter_reverse,List.map_reverse,List.reverse_reverse,
    List.append_nil]

/-- Prepare all visible, enabled targets in focus order. Return `none` for an
invalid panel. Visible disabled widgets block targets behind them. -/
def prepareExposures (p : Panel I S K A) (s : S) : Option (ExposureIndex I) :=
  if p.valid then some ⟨p.viewport,collect s [] [] p.widgets.reverse⟩ else none

theorem prepareExposures_iff (p : Panel I S K A) (s : S) :
    (p.prepareExposures s).isSome ↔ p.valid := by
  simp [prepareExposures]

theorem prepareExposures_spec {p : Panel I S K A} {s : S} {idx : ExposureIndex I}
    (ready : p.prepareExposures s = some idx) :
    idx.viewport = p.viewport ∧
      idx.queries = ((p.focusOrder s).map fun id => (id,p.exposed s id)) := by
  unfold prepareExposures at ready
  split at ready
  · rename_i valid
    cases ready
    unfold exposed
    simp only [collect_panel p s valid,valid,ite_true,true_and]
  · contradiction

/-- One result per focus candidate, including `none` for each target that
cannot fit the requested dimensions. -/
def ExposureIndex.exposed (idx : ExposureIndex I) (size : Point2) : List (I × Option Rect) :=
  idx.queries.map fun (id,find) => (id,find size)

theorem prepareExposures_exposed {p : Panel I S K A} {s : S} {idx : ExposureIndex I}
    (ready : p.prepareExposures s = some idx) (size : Point2) :
    idx.exposed size = ((p.focusOrder s).map fun id => (id,p.exposed s id size)) := by
  simp [ExposureIndex.exposed,(prepareExposures_spec ready).2]

/-- Check another size on the same screen. Zero dimensions reject the query. -/
def ExposureIndex.pointerGaps (idx : ExposureIndex I) (size : Point2) : Option (List I) :=
  if 0 < size.1 ∧ 0 < size.2 then
    some ((idx.queries.filter fun row => (row.2 size).isNone).map Prod.fst)
  else none

/-- Focus candidates without a contiguous pointer target, in focus order.
Reject invalid panels and zero dimensions before checking any widget. -/
def pointerGaps (p : Panel I S K A) (s : S) (size : Point2) : Option (List I) :=
  if p.valid ∧ 0 < size.1 ∧ 0 < size.2 then
    let front := p.widgets.reverse
    some ((p.focusOrder s).filter fun id => (seek s id size p.viewport [] front).isNone)
  else none

theorem pointerGaps_iff (p : Panel I S K A) (s : S) (size : Point2) {gaps : List I}
    (report : p.pointerGaps s size = some gaps) (id : I) :
    id ∈ gaps ↔ id ∈ p.focusOrder s ∧
      ∀ r, ¬ p.viewport.Patch size (fun pt => decide (p.hit s pt = some id)) r := by
  unfold pointerGaps at report
  split at report
  · rename_i ok
    cases report
    rw [List.mem_filter]
    have spec := p.exposed_iff s id size
    simp only [exposed,ok.1,ite_true,true_and] at spec
    simp [← Option.not_isSome_iff_eq_none,spec]
  · contradiction

/-- Validate the layout once and prepare a scan that stops at the first gap
in focus order. The inner option is empty on screens that pass. -/
def pointerGapTest (p : Panel I S K A) (size : Point2) : Option (S → Option I) :=
  if p.valid ∧ 0 < size.1 ∧ 0 < size.2 then
    let front := p.widgets.reverse
    some fun s => (p.focusOrder s).find? fun id =>
      (seek s id size p.viewport [] front).isNone
  else none

theorem pointerGapTest_none_iff (p : Panel I S K A) (size : Point2) :
    p.pointerGapTest size = none ↔ ¬ (p.valid ∧ 0 < size.1 ∧ 0 < size.2) := by
  simp [pointerGapTest]

theorem pointerGapTest_spec (p : Panel I S K A) (size : Point2) {test : S → Option I}
    (ready : p.pointerGapTest size = some test) (s : S) :
    ∃ gaps, p.pointerGaps s size = some gaps ∧ test s = gaps.head? := by
  unfold pointerGapTest at ready
  split at ready
  · rename_i valid
    cases ready
    simp [pointerGaps,valid,List.head?_filter]
  · contradiction

theorem pointerGapTest_iff (p : Panel I S K A) (size : Point2) {test : S → Option I}
    (ready : p.pointerGapTest size = some test) (s : S) :
    (test s).isSome ↔ ∃ id ∈ p.focusOrder s,
      ∀ r, ¬ p.viewport.Patch size (fun pt => decide (p.hit s pt = some id)) r := by
  obtain ⟨gaps,report,first⟩ := p.pointerGapTest_spec size ready s
  rw [first]
  simp only [← p.pointerGaps_iff s size report]
  cases gaps <;> simp

theorem prepareExposures_pointerGaps (p : Panel I S K A) (s : S) (size : Point2) :
    (p.prepareExposures s).bind (·.pointerGaps size) = p.pointerGaps s size := by
  by_cases valid : p.valid
  · simp [prepareExposures,valid,ExposureIndex.pointerGaps,pointerGaps,collect_panel p s valid,
      List.filter_map,Function.comp_def]
  · simp [prepareExposures,valid,pointerGaps]

private def allGaps (p : Panel I S K A) (s : S) (size : Point2) :=
  if 0 < size.1 ∧ 0 < size.2 then
    (p.prepareExposures s).bind (·.pointerGaps size)
  else none

@[csimp] private theorem pointerGaps_fast : @pointerGaps = @allGaps := by
  funext I S K A inst p s size
  unfold allGaps
  rw [prepareExposures_pointerGaps]
  split
  · rfl
  · rename_i bad
    simp [pointerGaps,bad]

private def firstGap (p : Panel I S K A) (size : Point2) : Option (S → Option I) :=
  if p.valid ∧ 0 < size.1 ∧ 0 < size.2 then
    let front := p.widgets.reverse
    some fun s =>
      ((collect s [] [] front).find? fun row => (row.2 size).isNone).map Prod.fst
  else none

@[csimp] private theorem pointerGapTest_fast : @pointerGapTest = @firstGap := by
  funext I S K A inst p size
  unfold pointerGapTest firstGap
  split
  · rename_i ok
    simp [collect_panel p _ ok.1,List.find?_map,Function.comp_def]
  · rfl

end Gamelib.Panel
