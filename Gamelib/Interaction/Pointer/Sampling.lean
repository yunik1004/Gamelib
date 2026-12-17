import Gamelib.Interaction.Binding
import Std.Data.HashSet
import Gamelib.Interaction.Access.Search
import Gamelib.Space.Clearance.Region
import Gamelib.Interaction.Pointer.Cover

/-! Sample viewport pixels or region boundaries and retain distinct pointer responses. -/

namespace Gamelib.Panel

variable {I S K A E : Type} (p : Panel I S K A)

private abbrev Click (K : Type) := Input Unit K Point2

-- An unbound widget can still intercept input. Keep it distinct from a miss.
private def response (i : Click K) (w : Widget I S K A) : Option (Option A) :=
  if w.frame.contains i.value then some (w.handle i.control i.value) else none

private def profile (i : Click K) := p.widgets.map (response i)

private theorem sameResponse {i j : Click K} (inside : p.viewport.contains i.value)
    (inside' : p.viewport.contains j.value) (same : p.profile i = p.profile j) (s : S) :
    p.top s i.value = p.top s j.value ∧ p.binding.resolve s i = p.binding.resolve s j := by
  have eq := List.map_inj_left.mp same
  have top : p.top s i.value = p.top s j.value := by
    simp only [Panel.top,inside,inside',ite_true,List.findRev?_eq_find?_reverse]
    have agree : ∀ w ∈ p.widgets.reverse,
        (w.visible s && w.frame.contains i.value) = (w.visible s && w.frame.contains j.value) := by
      intro w mem
      have e := eq w (by simpa using mem)
      unfold response at e
      split at e <;> split at e <;> simp_all
    generalize p.widgets.reverse = ws at agree ⊢
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.find?_cons,agree w (by simp),ih (fun x m => agree x (by simp [m]))]
  refine ⟨top,?_⟩
  simp only [binding,top]
  cases h : p.top s j.value with
  | none => rfl
  | some w =>
    simp only [Panel.top,inside',ite_true,List.findRev?_eq_find?_reverse] at h
    have mem := List.mem_of_find?_eq_some h
    have both := List.find?_some h
    have hit := (Bool.and_eq_true_iff.mp both).2
    have e := eq w (by simpa using mem)
    simp only [response,hit,ite_true] at e
    split at e
    · simp [Option.some.inj e]
    · contradiction

private def raw (controls : List K) : List (Click K) :=
  controls.flatMap fun k => (List.range p.viewport.height).flatMap fun y =>
    (List.range p.viewport.width).map fun x => ⟨(),k,p.viewport.offset (x,y)⟩

private theorem raw_mem (controls : List K) (i : Click K) :
    i ∈ p.raw controls ↔ i.control ∈ controls ∧ p.viewport.contains i.value := by
  obtain ⟨⟨⟩,k,x,y⟩ := i
  simp only [raw,List.mem_flatMap,List.mem_map,List.mem_range,Rect.offset,
    Input.mk.injEq,Prod.mk.injEq,Rect.contains,decide_eq_true_eq,true_and]
  constructor
  · rintro ⟨_,mem,dy,hy,dx,hx,rfl,eq⟩
    exact ⟨mem,by omega⟩
  · rintro ⟨mem,inside⟩
    exact ⟨k,mem,y-p.viewport.y,by omega,x-p.viewport.x,by omega,rfl,by omega⟩

variable [DecidableEq A] [Hashable A]

private abbrev Samples (K A : Type) [DecidableEq A] [Hashable A] :=
  Std.HashSet (List (Option (Option A))) × List (Click K)

private def collect (acc : Samples K A) (i : Click K) : Samples K A :=
  let key := p.profile i
  if key ∈ acc.1 then acc else (acc.1.insert key,i :: acc.2)

/-- Scan the viewport once per control, keeping the first input for each distinct
pattern of widget coverage and handler results. Visibility and enabled flags may
change during play. The retained inputs cover every state. -/
def pointerInputs (controls : List K) : List (Input Unit K Point2) :=
  let xs := List.range p.viewport.width
  let ys := List.range p.viewport.height
  let result := controls.foldl (fun acc k =>
    ys.foldl (fun row y => xs.foldl (fun col x =>
      p.collect col ⟨(),k,p.viewport.offset (x,y)⟩) row) acc) ((∅,[]) : Samples K A)
  result.2.reverse

private theorem pointerInputs_eq (controls : List K) :
    p.pointerInputs controls = ((p.raw controls).foldl p.collect (∅,[])).2.reverse := by
  simp only [pointerInputs,raw,List.foldl_flatMap,List.foldl_map]

private def scanRange {α : Type} (n : Nat) (step : α → Nat → α) (init : α) :=
  n.fold (fun i _ acc => step acc i) init

private theorem scanRange_eq {α : Type} (n : Nat) (step : α → Nat → α) (init : α) :
    scanRange n step init = (List.range n).foldl step init := by
  unfold scanRange
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.fold_succ,List.range_succ,ih]

private def scanViewport (controls : List K) : List (Input Unit K Point2) :=
  if p.viewport.width = 0 then [] else
  let result := controls.foldl (fun acc k =>
    scanRange p.viewport.height (fun row y => scanRange p.viewport.width (fun col x =>
      p.collect col ⟨(),k,p.viewport.offset (x,y)⟩) row) acc) ((∅,[]) : Samples K A)
  result.2.reverse

@[csimp] private theorem pointerInputs_fast : @pointerInputs = @scanViewport := by
  funext I S K A p eq hash controls
  unfold scanViewport
  split
  · rename_i empty
    rw [pointerInputs_eq]
    have noRows {α : Type} (xs : List α) :
        (xs.flatMap fun _ => ([] : List (Click K))) = [] := by
      induction xs <;> simp_all
    simp [raw,empty,noRows]
  · simp only [pointerInputs,scanRange_eq]

private theorem collect_spec (xs : List (Click K)) (acc : Samples K A) :
    let result := (xs.foldl p.collect acc).2
    result ⊆ xs ++ acc.2 ∧ acc.2 ⊆ result ∧
    ∀ i ∈ xs, p.profile i ∉ acc.1 → ∃ j ∈ result, p.profile j = p.profile i := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases old : p.profile x ∈ acc.1
    · rw [show p.collect acc x = acc by simp [collect,old]]
      obtain ⟨sub,keep,cover⟩ := ih acc
      refine ⟨fun i m => List.mem_cons_of_mem _ (sub m),keep,?_⟩
      intro i m fresh
      rcases List.mem_cons.mp m with rfl | mem
      · contradiction
      · exact cover i mem fresh
    · rw [show p.collect acc x = (acc.1.insert (p.profile x),x::acc.2) by simp [collect,old]]
      obtain ⟨sub,keep,cover⟩ := ih (acc.1.insert (p.profile x),x::acc.2)
      refine ⟨?_,fun i m => keep (List.mem_cons_of_mem _ m),?_⟩
      · intro i m
        have h := sub m
        simp at h ⊢
        grind
      intro i m fresh
      by_cases same : p.profile x = p.profile i
      · exact ⟨x,keep (by simp),same⟩
      · exact cover i ((List.mem_cons.mp m).resolve_left (by grind)) (by simp [same,fresh])

theorem pointerInputs_mem (controls : List K) {i : Input Unit K Point2}
    (mem : i ∈ p.pointerInputs controls) :
    i.control ∈ controls ∧ p.viewport.contains i.value := by
  rw [pointerInputs_eq,List.mem_reverse] at mem
  apply (p.raw_mem controls i).mp
  simpa using (p.collect_spec (p.raw controls) (∅,[])).1 mem

theorem pointerInputs_hitCover (controls : List K) :
    p.HitCover controls (p.pointerInputs controls) := by
  refine ⟨fun _ => p.pointerInputs_mem controls,?_⟩
  intro i allowed inside
  obtain ⟨j,mem,eq⟩ := (p.collect_spec (p.raw controls) (∅,[])).2.2 i
    ((p.raw_mem ..).mpr ⟨allowed,inside⟩) (by simp)
  have m : j ∈ p.pointerInputs controls := by rwa [pointerInputs_eq,List.mem_reverse]
  refine ⟨j,m,fun s => ?_⟩
  obtain ⟨top,binding⟩ := p.sameResponse (p.pointerInputs_mem controls m).2 inside eq s
  exact ⟨by simp only [hit,top],binding⟩

variable (game : System S A E) (controls : List K)

theorem pointerInputs_cover (controls : List K) (i : Input Unit K Point2)
    (allowed : i.control ∈ controls) (inside : p.viewport.contains i.value) :
    ∃ j ∈ p.pointerInputs controls, ∀ s, p.binding.resolve s j = p.binding.resolve s i :=
  (p.pointerInputs_hitCover controls).pointerCover.2 i allowed inside

theorem pointerInputs_complete : p.PointerCover controls (p.pointerInputs controls) :=
  ⟨fun _ => p.pointerInputs_mem controls,p.pointerInputs_cover controls⟩

/-- Replace a pointer trace by a trace of the same length, preserving rejection,
the final state and all emitted events from every starting state. -/
theorem pointerInputs_replay (path : List (Input Unit K Point2))
    (allowed : ∀ i ∈ path, i.control ∈ controls ∧ p.viewport.contains i.value) :
    ∃ other, (∀ j ∈ other, j ∈ p.pointerInputs controls) ∧ other.length = path.length ∧
      ∀ s, (p.binding.controller game id).runFrom s other =
        (p.binding.controller game id).runFrom s path := by
  exact (p.pointerInputs_complete controls).replay game path allowed

variable [DecidableEq I] [DecidableEq S] [Hashable S] [DecidableEq K]
  (probes : S → List (ActionProbe I K A S E))

/-- Search every viewport coordinate for each control. The path ends before the probe. -/
def findPointerIssue (limit : Nat) :=
  p.findActionIssue game probes (p.pointerInputs controls) limit

section
variable {p controls}

omit [Hashable A] in
theorem PointerCover.sound {inputs : List (Input Unit K Point2)}
    (cover : p.PointerCover controls inputs) (limit : Nat) :
    RouteResult.Spec (fun path =>
      (∀ i ∈ path, i.control ∈ controls ∧ p.viewport.contains i.value) ∧
      ∃ out, (p.binding.controller game id).replay path = some out ∧
        ∃ test ∈ probes out.state, ¬ p.ActionWorks game out.state test)
      limit (p.findActionIssue game probes inputs limit) := by
  apply RouteResult.Spec.transfer (cover.route_sound game limit
    (fun s => (p.firstActionIssue game s probes).isSome))
  intro path
  simp [Option.isSome_iff_ne_none,firstActionIssue_none_iff]

end

theorem findPointerIssue_sound (limit : Nat) :
    RouteResult.Spec (fun path =>
      (∀ i ∈ path, i.control ∈ controls ∧ p.viewport.contains i.value) ∧
      ∃ out, (p.binding.controller game id).replay path = some out ∧
        ∃ test ∈ probes out.state, ¬ p.ActionWorks game out.state test)
      limit (p.findPointerIssue game controls probes limit) := by
  exact (p.pointerInputs_complete controls).sound game probes limit

end Gamelib.Panel

namespace Gamelib

/-- Regions use absolute coordinates. The first containing region decides the
action, even if it returns none. The fallback handles the rest of the frame. -/
structure RegionWidget (I S K A : Type) where
  id : I
  frame : Rect
  visible : S → Bool := fun _ => true
  enabled : S → Bool := fun _ => true
  regions : List (Rect × (K → Option A)) := []
  fallback : K → Option A := fun _ => none

structure RegionPanel (I S K A : Type) where
  viewport : Rect
  widgets : List (RegionWidget I S K A)

variable {I S K A E : Type}

def RegionWidget.toWidget (w : RegionWidget I S K A) : Widget I S K A where
  id := w.id
  frame := w.frame
  visible := w.visible
  enabled := w.enabled
  handle k pt :=
    match w.regions.find? (fun r => r.1.contains pt) with
    | some r => r.2 k
    | none => w.fallback k

namespace RegionPanel

variable (layout : RegionPanel I S K A)

def panel : Panel I S K A := ⟨layout.viewport,layout.widgets.map RegionWidget.toWidget⟩

private def edges :=
  layout.widgets.flatMap fun w => w.frame :: w.regions.map Prod.fst

private theorem profile_eq {pt q : Point2} (key : K)
    (same : ∀ r ∈ layout.edges, r.contains q = r.contains pt) :
    layout.panel.profile ⟨(),key,q⟩ = layout.panel.profile ⟨(),key,pt⟩ := by
  apply List.map_inj_left.mpr
  intro w mem
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp mem
  have frame := same v.frame (List.mem_flatMap.mpr ⟨v,m,by simp⟩)
  have agree : ∀ r ∈ v.regions, r.1.contains q = r.1.contains pt := fun r h =>
    same r.1 (List.mem_flatMap.mpr ⟨v,m,List.mem_cons_of_mem _ (List.mem_map_of_mem h)⟩)
  have eq : v.regions.find? (fun r => r.1.contains q) =
      v.regions.find? (fun r => r.1.contains pt) := by
    generalize v.regions = rs at agree ⊢
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.find?_cons,agree r (by simp),ih (fun x h => agree x (by simp [h]))]
  simp only [Panel.response,RegionWidget.toWidget,frame,eq]
  cases v.regions.find? (fun r => r.1.contains pt) <;> rfl

section
variable [DecidableEq I] [DecidableEq A] (s : S) (id : I) (key : K) (expected : A) (size : Point2)

/-- The viewport, widget frames and handler regions partition pointer responses. -/
def inputRegions : List Rect := layout.viewport :: layout.edges

theorem diagnose_stable :
    Rect.RegionTest layout.inputRegions (fun pt =>
      (layout.panel.diagnose s ⟨id,key,pt,expected⟩).isNone) := by
  intro a b same
  have view := same layout.viewport (by simp [inputRegions])
  have profile := layout.profile_eq key (pt := b) (q := a)
    (fun r mem => same r (List.mem_cons_of_mem _ mem))
  apply Bool.eq_iff_iff.mpr
  simp only [Option.isNone_iff_eq_none,Panel.diagnose_iff]
  cases ha : layout.viewport.contains a with
  | false =>
    have hb := view.symm.trans ha
    simp [Panel.top,panel,ha,hb]
  | true =>
    obtain ⟨top,eq⟩ := layout.panel.sameResponse
      (i := ⟨(),key,a⟩) (j := ⟨(),key,b⟩) ha (view.symm.trans ha) profile s
    rw [top,eq]

end

variable [DecidableEq A] [Hashable A] (game : System S A E) (controls : List K)

private def candidates : List (Input Unit K Point2) :=
  let pts := layout.viewport.samplePoints layout.edges
  controls.flatMap fun k => pts.map fun pt => ⟨(),k,pt⟩

/-- Sample only at frame and region boundaries. The number of samples is
independent of screen resolution for a fixed number of rectangles. -/
def pointerInputs : List (Input Unit K Point2) :=
  ((layout.candidates controls).foldl layout.panel.collect (∅,[])).2.reverse

private def scanLayout : List (Input Unit K Point2) :=
  if controls.isEmpty then [] else
  let axes := layout.viewport.sampleAxes layout.edges
  let panel := layout.panel
  let result := controls.foldl (fun acc k =>
    axes.foldl (fun row pt => panel.collect row ⟨(),k,pt⟩) acc) ((∅,[]) : Panel.Samples K A)
  result.2.reverse

@[csimp] private theorem pointerInputs_fast : @pointerInputs = @scanLayout := by
  funext I S K A layout eq hash controls
  cases controls with
  | nil => rfl
  | cons k ks =>
    simp only [pointerInputs,candidates,scanLayout,List.isEmpty_cons,Bool.false_eq_true,
      ↓reduceIte,Rect.foldl_sampleAxes,List.foldl_flatMap,List.foldl_map]

theorem pointerInputs_hitCover : layout.panel.HitCover controls (layout.pointerInputs controls) := by
  have spec := layout.panel.collect_spec (layout.candidates controls) (∅,[])
  have subset : layout.pointerInputs controls ⊆ layout.candidates controls := by
    intro i h
    simp only [pointerInputs,List.mem_reverse] at h
    simpa using spec.1 h
  have valid : ∀ i ∈ layout.pointerInputs controls,
      i.control ∈ controls ∧ layout.viewport.contains i.value := by
    intro i h
    obtain ⟨k,mem,points⟩ := List.mem_flatMap.mp (subset h)
    obtain ⟨pt,hit,rfl⟩ := List.mem_map.mp points
    exact ⟨mem,Rect.samplePoints_inside hit⟩
  refine ⟨valid,?_⟩
  rintro ⟨⟨⟩,k,pt⟩ allowed inside
  obtain ⟨q,mem,_,_,same⟩ := layout.viewport.samplePoints_cover layout.edges inside
  have candidate : (⟨(),k,q⟩ : Input Unit K Point2) ∈ layout.candidates controls :=
    List.mem_flatMap.mpr ⟨k,allowed,List.mem_map.mpr ⟨q,mem,rfl⟩⟩
  obtain ⟨j,hit,eq⟩ := spec.2.2 _ candidate (by simp)
  have kept : j ∈ layout.pointerInputs controls := List.mem_reverse.mpr hit
  refine ⟨j,kept,fun s => ?_⟩
  obtain ⟨top,binding⟩ := layout.panel.sameResponse (valid j kept).2 inside
    (eq.trans (layout.profile_eq k same)) s
  exact ⟨by simp only [Panel.hit,top],binding⟩

theorem pointerInputs_complete : layout.panel.PointerCover controls (layout.pointerInputs controls) :=
  (layout.pointerInputs_hitCover controls).pointerCover

end RegionPanel
end Gamelib
