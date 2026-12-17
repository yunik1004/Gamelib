import Gamelib.Interaction.Access.LargestExposure
import Gamelib.Interaction.Binding
import Gamelib.Interaction.Pointer.Sampling
import Gamelib.Verification.StateSet

/-! Find exposed hit areas on a screen or across reachable screens. -/

namespace Gamelib

variable {I S K A E : Type}

namespace RegionPanel

variable (layout : RegionPanel I S K A)

section
variable [DecidableEq I] [DecidableEq A] (s : S) (id : I) (key : K) (expected : A) (size : Point2)

private def hits (pt : Point2) :=
  (layout.panel.diagnose s ⟨id,key,pt,expected⟩).isNone

private theorem hits_stable :
    Rect.RegionTest layout.inputRegions (layout.hits s id key expected) :=
  layout.diagnose_stable s id key expected

/-- Representative points inside a proposed target, including portions outside
the viewport. Samples follow increasing y, then increasing x. -/
def areaSamples (area : Rect) : List Point2 :=
  area.samplePoints layout.inputRegions

omit [DecidableEq I] [DecidableEq A] in
theorem areaSamples_inside {area : Rect} {pt : Point2} (mem : pt ∈ layout.areaSamples area) :
    area.contains pt := Rect.samplePoints_inside mem

theorem areaSamples_cover (area : Rect) {pt : Point2} (inside : area.contains pt) :
    ∃ q ∈ layout.areaSamples area, q.1 ≤ pt.1 ∧ q.2 ≤ pt.2 ∧
      ((layout.panel.diagnose s ⟨id,key,q,expected⟩).isNone =
        (layout.panel.diagnose s ⟨id,key,pt,expected⟩).isNone) := by
  obtain ⟨q,mem,x,y,same⟩ := area.samplePoints_cover layout.inputRegions inside
  exact ⟨q,mem,x,y,layout.hits_stable s id key expected q pt same⟩

/-- Search for an action area using only frame and region boundaries. -/
def actionArea : Option Rect := do
  let frame ← layout.panel.activeFrame s id
  frame.findRegionPatch layout.inputRegions size (layout.hits s id key expected)

theorem actionArea_spec :
    match layout.actionArea s id key expected size with
    | some area => layout.panel.ActionArea s id key expected size area
    | none => ∀ area, ¬ layout.panel.ActionArea s id key expected size area :=
  layout.panel.actionOnFrame_spec s id key expected size _ (fun frame =>
    frame.findRegionPatch_spec _ size _ (layout.hits_stable s id key expected))

theorem actionArea_iff :
    (layout.actionArea s id key expected size).isSome ↔
      ∃ area, layout.panel.ActionArea s id key expected size area := by
  have spec := layout.actionArea_spec s id key expected size
  cases h : layout.actionArea s id key expected size <;> rw [h] at spec
  · exact iff_of_false (by simp) (fun ⟨a,ok⟩ => spec a ok)
  · exact iff_of_true rfl ⟨_,spec⟩

/-- Largest multiple of the base dimensions, reusing sampled responses across scales. -/
def largestActionArea : Option (Nat × Rect) :=
  (layout.panel.activeFrame s id).bind fun frame =>
    frame.largestRegionPatch layout.inputRegions size (layout.hits s id key expected)

theorem largestActionArea_spec :
    Rect.LargestSpec size (layout.panel.ActionArea s id key expected)
      (layout.largestActionArea s id key expected size) :=
  layout.panel.largestOnFrame_spec s id key expected size _ (fun frame =>
    frame.largestRegionPatch_spec _ size _ (layout.hits_stable s id key expected))

theorem largestActionArea_le_largestExposed :
    ((layout.largestActionArea s id key expected size).map Prod.fst).getD 0 ≤
      ((layout.panel.largestExposed s id size).map Prod.fst).getD 0 :=
  (layout.largestActionArea_spec s id key expected size).scale_le
    (layout.panel.largestExposed_spec s id size) (fun _ _ ok => ok.exposed_patch)

/-- Check a probe against the game step and a boundary-based area search. -/
def actionWorks (game : System S A E) (q : ActionProbe I K A S E) : Bool :=
  (layout.actionArea s q.widget q.control q.expected q.size).isSome &&
    (game.step s q.expected).any q.accepts

theorem actionWorks_iff (game : System S A E) (q : ActionProbe I K A S E) :
    layout.actionWorks s game q ↔ layout.panel.ActionWorks game s q := by
  unfold actionWorks Panel.ActionWorks
  rw [Bool.and_eq_true,actionArea_iff]
  cases game.step s q.expected <;> simp

end

variable [DecidableEq A] [Hashable A] (game : System S A E) (controls : List K)

variable [DecidableEq I] [DecidableEq S] [Hashable S] [DecidableEq K]
  (probes : S → List (ActionProbe I K A S E))

/-- Find a shortest pointer replay to any focus candidate without enough
exposed area. Invalid layouts and zero dimensions return no search result. -/
def findPointerGap (size : Point2) (limit : Nat) :
    Option (RouteResult (Input Unit K Point2)) := do
  let test ← layout.panel.pointerGapTest size
  return (layout.panel.binding.controller game id).findRoute
    (layout.pointerInputs controls) limit fun s => (test s).isSome

theorem findPointerGap_sound (size : Point2) (limit : Nat) :
    match layout.findPointerGap game controls size limit with
    | none => ¬ (layout.panel.valid ∧ 0 < size.1 ∧ 0 < size.2)
    | some result =>
      layout.panel.valid ∧ 0 < size.1 ∧ 0 < size.2 ∧
      RouteResult.Spec (fun path =>
        (∀ i ∈ path, i.control ∈ controls ∧ layout.viewport.contains i.value) ∧
        ∃ out, (layout.panel.binding.controller game id).replay path = some out ∧
          ∃ widget ∈ layout.panel.focusOrder out.state, ∀ r,
            ¬ layout.viewport.Patch size
              (fun pt => decide (layout.panel.hit out.state pt = some widget)) r)
        limit result := by
  unfold findPointerGap
  cases ready : layout.panel.pointerGapTest size with
  | none => exact (layout.panel.pointerGapTest_none_iff size).mp ready
  | some test =>
    have valid : layout.panel.valid ∧ 0 < size.1 ∧ 0 < size.2 := by
      apply Decidable.byContradiction
      intro invalid
      have := (layout.panel.pointerGapTest_none_iff size).mpr invalid
      simp [ready] at this
    refine ⟨valid.1,valid.2.1,valid.2.2,?_⟩
    apply RouteResult.Spec.transfer ((layout.pointerInputs_complete controls).route_sound
      game limit (fun s => (test s).isSome))
    intro path
    simp only [layout.panel.pointerGapTest_iff size ready]
    rfl

/-- Find a shortest failing replay across all viewport positions. -/
def findPointerIssue (limit : Nat) :=
  (layout.panel.binding.controller game id).findRoute (layout.pointerInputs controls) limit
    (fun s => !(probes s).all (layout.actionWorks s game))

theorem findPointerIssue_sound (limit : Nat) :
    RouteResult.Spec (fun path =>
      (∀ i ∈ path, i.control ∈ controls ∧ layout.viewport.contains i.value) ∧
      ∃ out, (layout.panel.binding.controller game id).replay path = some out ∧
        ∃ test ∈ probes out.state, ¬ layout.panel.ActionWorks game out.state test)
      limit (layout.findPointerIssue game controls probes limit) := by
  have goal : (fun s => !(probes s).all (layout.actionWorks s game)) =
      (fun s => (layout.panel.firstActionIssue game s probes).isSome) := by
    funext s
    apply Bool.eq_iff_iff.mpr
    simp [Option.isSome_iff_ne_none,Panel.firstActionIssue_none_iff,actionWorks_iff,
      ← Bool.not_eq_true]
  unfold findPointerIssue
  rw [goal]
  exact (layout.pointerInputs_complete controls).sound game probes limit

end RegionPanel

/-- One required pointer response in a particular screen state. -/
structure PointerTarget (I S K A : Type) where
  layout : RegionPanel I S K A
  state : S
  widget : I
  control : K
  expected : A

namespace PointerTarget

variable {I S K A : Type} [DecidableEq I] [DecidableEq A]
    (first : PointerTarget I S K A) (others : List (PointerTarget I S K A))
    (bounds : Rect) (size : Point2)

private def regions (t : PointerTarget I S K A) := t.layout.inputRegions

private def accepts (t : PointerTarget I S K A) : Point2 → Bool :=
  if t.layout.panel.valid then t.layout.hits t.state t.widget t.control t.expected
  else fun _ => false

private def sharedTest : Point2 → Bool :=
  let tests := (first :: others).map accepts
  fun p => tests.all (· p)

private theorem sharedTest_iff (pt : Point2) :
    first.sharedTest others pt ↔ ∀ t ∈ first :: others, t.layout.panel.valid ∧
      (t.layout.panel.top t.state pt).map Widget.id = some t.widget ∧
      t.layout.panel.binding.resolve t.state ⟨(),t.control,pt⟩ = some t.expected := by
  simp only [sharedTest,List.all_map,List.all_eq_true,Function.comp_apply]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro _
  cases h : t.layout.panel.valid <;> simp [accepts,h,RegionPanel.hits,Panel.diagnose_iff]

private theorem shared_stable :
    Rect.RegionTest ((first :: others).flatMap regions) (first.sharedTest others) := by
  intro p q same
  apply Bool.eq_iff_iff.mpr
  simp only [sharedTest,List.all_map,List.all_eq_true,Function.comp_apply]
  have eq : ∀ t ∈ first :: others, t.accepts p = t.accepts q := by
    intro t mem
    unfold accepts
    split
    · exact t.layout.hits_stable t.state t.widget t.control t.expected p q
        fun r hr => same r (List.mem_flatMap.mpr ⟨t,mem,hr⟩)
    · rfl
  exact forall_congr' fun t => forall_congr' fun ht => by rw [eq t ht]

/-- Every pixel must reach each target's widget and dispatch its requested action. -/
def SharedArea (area : Rect) : Prop :=
  area.width = size.1 ∧ area.height = size.2 ∧ bounds.fits area ∧
    ∀ pt, area.contains pt → ∀ t ∈ first :: others, t.layout.panel.valid ∧
      (t.layout.panel.top t.state pt).map Widget.id = some t.widget ∧
      t.layout.panel.binding.resolve t.state ⟨(),t.control,pt⟩ = some t.expected

private theorem shared_eq :
    (fun s => bounds.Patch s (first.sharedTest others)) = first.SharedArea others bounds := by
  funext s area
  simp only [Rect.Patch,SharedArea,sharedTest_iff]

/-- Find one fixed input rectangle that works across all supplied layouts and states. -/
def sharedArea : Option Rect :=
  bounds.findRegionPatch ((first :: others).flatMap regions) size (first.sharedTest others)

theorem sharedArea_spec :
    match first.sharedArea others bounds size with
    | some area => first.SharedArea others bounds size area
    | none => ∀ area, ¬ first.SharedArea others bounds size area := by
  rw [← first.shared_eq others bounds]
  exact bounds.findRegionPatch_spec _ size _ (first.shared_stable others)

/-- Maximize a shared target in positive integer multiples of the given size. -/
def largestSharedArea : Option (Nat × Rect) :=
  bounds.largestRegionPatch ((first :: others).flatMap regions) size (first.sharedTest others)

theorem largestSharedArea_spec :
    Rect.LargestSpec size (first.SharedArea others bounds)
      (first.largestSharedArea others bounds size) := by
  rw [← first.shared_eq others bounds]
  exact bounds.largestRegionPatch_spec _ size _ (first.shared_stable others)

end PointerTarget

namespace RegionPanel

variable {I S K A E : Type} (layout : RegionPanel I S K A) (game : System S A E)
    (controls : List K)

/-- Reach a screen using any in-viewport coordinates, including the empty replay. -/
def PointerReached (bound : Option Nat) (s : S) : Prop :=
  ∃ path : List (Input Unit K Point2),
    (∀ i ∈ path, i.control ∈ controls ∧ layout.viewport.contains i.value) ∧
    (∀ n, bound = some n → path.length ≤ n) ∧
    (layout.panel.binding.controller game id).endpoint game.initial path = some s

variable [DecidableEq A] [Hashable A]

theorem pointerReached_iff (bound : Option Nat) (s : S) :
    layout.PointerReached game controls bound s ↔
      (layout.panel.binding.controller game id).ReachedBy (layout.pointerInputs controls) bound s := by
  have cover := layout.pointerInputs_complete controls
  constructor
  · rintro ⟨path,allowed,short,run⟩
    obtain ⟨other,mem,len,same⟩ := cover.replay game path allowed
    refine ⟨other,mem,fun n h => len ▸ short n h,?_⟩
    change (layout.panel.binding.controller game id).endpoint game.initial other = _
    rwa [System.endpoint_eq,same,← System.endpoint_eq]
  · rintro ⟨path,mem,short,run⟩
    exact ⟨path,fun i h => cover.1 i (mem i h),short,run⟩

variable [DecidableEq I] (widget : I) (key : K) (expected : A)

omit [Hashable A] in
/-- One rectangle dispatches the requested action after every allowed successful replay. -/
def ReachableArea (bound : Option Nat) (size : Point2) (area : Rect) : Prop :=
  area.width = size.1 ∧ area.height = size.2 ∧ layout.viewport.fits area ∧
    ∀ pt, area.contains pt → ∀ s, layout.PointerReached game controls bound s →
      layout.panel.valid ∧ (layout.panel.top s pt).map Widget.id = some widget ∧
      layout.panel.binding.resolve s ⟨(),key,pt⟩ = some expected

private def allHits (states : List S) : Point2 → Bool :=
  if layout.panel.valid then fun p => states.all fun s => layout.hits s widget key expected p
  else fun _ => false

omit [Hashable A] in
private theorem allHits_stable (states : List S) :
    Rect.RegionTest layout.inputRegions (layout.allHits widget key expected states) := by
  intro p q same
  unfold allHits
  split
  · exact congrArg (List.all states) (funext fun s => layout.hits_stable s widget key expected p q same)
  · rfl

variable [DecidableEq S] [Hashable S] (size : Point2) (limit : Nat)

/-- Find the largest fixed target usable after pointer play. Controls restrict the
replays. The target key itself need not be one of those controls. -/
def largestReachableArea : StateReport (Option (Nat × Rect)) :=
  let controller := layout.panel.binding.controller game id
  (controller.checkedStates (layout.pointerInputs controls) limit).map fun states =>
    layout.viewport.largestRegionPatch layout.inputRegions size
      (layout.allHits widget key expected states)

theorem largestReachableArea_spec :
    StateReport.Spec limit (fun bound =>
      Rect.LargestSpec size (layout.ReachableArea game controls widget key expected bound))
      (layout.largestReachableArea game controls widget key expected size limit) := by
  unfold largestReachableArea
  apply StateReport.Spec.map ((layout.panel.binding.controller game id).checkedStates_sound
    (layout.pointerInputs controls) limit)
  intro bound states cert
  have mem : ∀ s, s ∈ states ↔ layout.PointerReached game controls bound s :=
    fun s => (cert s).trans (layout.pointerReached_iff game controls bound s).symm
  have start : layout.PointerReached game controls bound game.initial :=
    ⟨[],by simp,by simp,rfl⟩
  have eq : layout.ReachableArea game controls widget key expected bound =
      (fun dims => layout.viewport.Patch dims (layout.allHits widget key expected states)) := by
    funext dims area
    cases h : layout.panel.valid with
    | true =>
      simp [ReachableArea,Rect.Patch,allHits,h,hits,Panel.diagnose_iff,mem]
    | false =>
      have impossible : ¬ (∀ s, ¬layout.PointerReached game controls bound s) := fun h => h _ start
      simp [ReachableArea,Rect.Patch,allHits,h,impossible]
  rw [eq]
  exact layout.viewport.largestRegionPatch_spec _ size _ (layout.allHits_stable widget key expected states)

end RegionPanel
end Gamelib
