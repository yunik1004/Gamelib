import Gamelib.Interaction.DragDrop
import Gamelib.Space.Clearance.Region

namespace Gamelib.DragDrop

variable {I S K B A E : Type}

/-- A policy whose drop action depends only on state and the two widget IDs. -/
def Policy.byTarget (grab : S → I → Bool) (drop : S → I → I → Option A) : Policy I S A :=
  ⟨grab,fun s i j _ => drop s i j⟩

/-- Extra boundaries where a drop handler can change its answer. -/
structure Cuts (policy : Policy I S A) where
  regions : List Rect
  stable : ∀ s i j p q, (∀ r ∈ regions, r.contains p = r.contains q) →
    policy.drop s i j p = policy.drop s i j q

def Cuts.byTarget (grab : S → I → Bool) (drop : S → I → I → Option A) :
    Cuts (Policy.byTarget grab drop) := ⟨[],fun _ _ _ _ _ _ => rfl⟩

inductive AreaFailure where
  | rejected
  | noGrab
  | noDrop
  deriving Repr, DecidableEq

structure Areas where
  grab : Rect
  drop : Rect
  deriving Repr, DecidableEq

variable (panel : Panel I S K B) (policy : Policy I S A) (game : System S A E)
  (s : S) (source : I) (action : A) (grabSize dropSize : Point2)

private def frames := panel.viewport :: panel.widgets.map Widget.frame

private theorem hit_same (p q : Point2)
    (same : ∀ r ∈ frames panel, r.contains p = r.contains q) :
    hit panel s p = hit panel s q := by
  have view := same panel.viewport (by simp [frames])
  have eq : panel.top s p = panel.top s q := by
    simp only [Panel.top,view,List.findRev?_eq_find?_reverse]
    split <;> try rfl
    have agree : ∀ w ∈ panel.widgets.reverse, w.frame.contains p = w.frame.contains q :=
      fun w mem => same w.frame (by simp [frames]; exact .inr ⟨w,by simpa using mem,rfl⟩)
    generalize panel.widgets.reverse = ws at agree ⊢
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.find?_cons,agree w (by simp),ih (fun x m => agree x (by simp [m]))]
  simp only [hit,Panel.hit,eq]

variable [DecidableEq I] [DecidableEq A]

def CanGrab (area : Rect) : Prop :=
  panel.viewport.Patch grabSize (fun pt =>
    decide (hit panel s pt = some source) && policy.draggable s source) area

def CanDrop (area : Rect) : Prop :=
  panel.viewport.Patch dropSize (fun pt =>
    decide (resolve panel policy s source pt = some action)) area

private def grabArea :=
  panel.viewport.findRegionPatch (frames panel) grabSize fun pt =>
    decide (hit panel s pt = some source) && policy.draggable s source

private def dropArea (cuts : Option (Cuts policy)) :=
  let test := fun pt => decide (resolve panel policy s source pt = some action)
  match cuts with
  | none => panel.viewport.findPatch dropSize test
  | some c => panel.viewport.findRegionPatch (frames panel ++ c.regions) dropSize test

private theorem dropArea_spec (cuts : Option (Cuts policy)) :
    match dropArea panel policy s source action dropSize cuts with
    | some area => CanDrop panel policy s source action dropSize area
    | none => ∀ area, ¬ CanDrop panel policy s source action dropSize area := by
  let test := fun pt => decide (resolve panel policy s source pt = some action)
  cases cuts with
  | none => exact panel.viewport.findPatch_spec dropSize test
  | some c =>
    apply panel.viewport.findRegionPatch_spec (frames panel ++ c.regions) dropSize test
    intro p q same
    have eq := hit_same panel s p q (fun r mem => same r (List.mem_append_left _ mem))
    have handler (j) := c.stable s source j p q (fun r mem => same r (List.mem_append_right _ mem))
    apply Bool.eq_iff_iff.mpr
    simp only [test,decide_eq_true_eq]
    simp only [resolve,eq,handler]

/-- Find independent press and release rectangles. An arbitrary handler needs
a pixel scan for release unless the caller supplies certified boundaries. -/
def findAreas (cuts : Option (Cuts policy) := none) : Except AreaFailure Areas :=
  if (game.step s action).isNone then .error .rejected else
  match grabArea panel policy s source grabSize with
  | none => .error .noGrab
  | some grab =>
    match dropArea panel policy s source action dropSize cuts with
    | none => .error .noDrop
    | some drop => .ok ⟨grab,drop⟩

theorem findAreas_spec (cuts : Option (Cuts policy) := none) :
    let grab := CanGrab panel policy s source grabSize
    let drop := CanDrop panel policy s source action dropSize
    match findAreas panel policy game s source action grabSize dropSize cuts with
    | .error .rejected => game.step s action = none
    | .error .noGrab => (game.step s action).isSome ∧ ∀ r, ¬ grab r
    | .error .noDrop => (game.step s action).isSome ∧ (∃ r, grab r) ∧ ∀ r, ¬ drop r
    | .ok areas => (game.step s action).isSome ∧ grab areas.grab ∧ drop areas.drop := by
  let test := fun pt => decide (hit panel s pt = some source) && policy.draggable s source
  have stable : Rect.RegionTest (frames panel) test := by
    intro p q same
    simp [test,hit_same panel s p q same]
  have first := panel.viewport.findRegionPatch_spec _ grabSize test stable
  have last := dropArea_spec panel policy s source action dropSize cuts
  unfold findAreas
  dsimp only
  by_cases ok : (game.step s action).isNone
  · rw [ite_eq_left ok]
    exact Option.isNone_iff_eq_none.mp ok
  · rw [ite_eq_right ok]
    have live : (game.step s action).isSome := by cases h : game.step s action <;> simp_all
    cases g : grabArea panel policy s source grabSize with
    | none =>
      change panel.viewport.findRegionPatch _ _ test = none at g
      rw [g] at first
      exact ⟨live,first⟩
    | some r =>
      change panel.viewport.findRegionPatch _ _ test = some r at g
      rw [g] at first
      cases d : dropArea panel policy s source action dropSize cuts with
      | none => rw [d] at last; exact ⟨live,⟨r,first⟩,last⟩
      | some t => rw [d] at last; exact ⟨live,first,last⟩

/-- Any pair of points in the returned rectangles commits the requested action. -/
theorem findAreas_actions (cuts : Option (Cuts policy)) {areas : Areas}
    (found : findAreas panel policy game s source action grabSize dropSize cuts = .ok areas)
    {p q : Point2} (press : areas.grab.contains p) (release : areas.drop.contains q)
    {P : Type} [DecidableEq P] (owner : P) :
    actions panel policy game s none [(owner,.press p),(owner,.release q)] = [action] := by
  have spec := findAreas_spec panel policy game s source action grabSize dropSize cuts
  rw [found] at spec
  obtain ⟨live,g,d⟩ := spec
  have start := g.2.2.2 p press
  simp only [Bool.and_eq_true,decide_eq_true_eq] at start
  have finish := of_decide_eq_true (d.2.2.2 q release)
  obtain ⟨out,ok⟩ := Option.isSome_iff_exists.mp live
  simp [actions,step,start.1,start.2,finish,ok,Outcome.actions]

end Gamelib.DragDrop
