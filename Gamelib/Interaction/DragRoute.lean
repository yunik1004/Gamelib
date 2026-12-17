import Gamelib.Verification.Reachability.Search
import Gamelib.Interaction.DragArea

namespace Gamelib.DragDrop

/-- One action and the minimum usable rectangles required to perform it. -/
structure Request (I A : Type) where
  source : I
  action : A
  grabSize : Point2 := (1,1)
  dropSize : Point2 := (1,1)
  deriving Repr, DecidableEq

variable {I S K B A E : Type} [DecidableEq I] [DecidableEq A]
  (panel : Panel I S K B) (policy : Policy I S A) (game : System S A E)
  (cuts : Option (Cuts policy))

def check (s : S) (r : Request I A) :=
  findAreas panel policy game s r.source r.action r.grabSize r.dropSize cuts

/-- Each successful drag emits its two pointer inputs. Replay those inputs
through the controller to obtain the original game signals. -/
def gestures : System S (Request I A) (Unit × Phase) where
  initial := game.initial
  step s r := do
    let areas ← (check panel policy game cuts s r).toOption
    let out ← game.step s r.action
    return ⟨out.state,[((),.press areas.grab.center),((),.release areas.drop.center)]⟩

private theorem center_inside {view r : Rect} (fits : view.fits r) : r.contains r.center := by
  simp [Rect.contains,Rect.center,Rect.offset,Rect.fits] at *
  omega

private theorem pair (s : S) (r : Request I A) (areas : Areas) (out : Change S E)
    (found : check panel policy game cuts s r = .ok areas)
    (ok : game.step s r.action = some out) :
    (controller panel policy game).runFrom (s,none)
        [((),.press areas.grab.center),((),.release areas.drop.center)] =
      some ⟨(out.state,none),out.signals⟩ := by
  have spec := findAreas_spec panel policy game s r.source r.action r.grabSize r.dropSize cuts
  unfold check at found
  rw [found] at spec
  obtain ⟨_,g,d⟩ := spec
  have start := g.2.2.2 _ (center_inside g.2.2.1)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at start
  have finish := of_decide_eq_true (d.2.2.2 _ (center_inside d.2.2.1))
  simp [controller,System.runFrom,step,start.1,start.2,finish,ok]

/-- The generated recording ends with no capture and reproduces the same
game state and events as direct execution of the requested actions. -/
theorem gestures_replay (s : S) (path : List (Request I A)) {recording}
    (run : (gestures panel policy game cuts).runFrom s path = some recording) :
    recording.signals.length = 2 * path.length ∧
    ∃ events, game.runFrom s (path.map Request.action) = some ⟨recording.state,events⟩ ∧
      (controller panel policy game).runFrom (s,none) recording.signals =
        some ⟨(recording.state,none),events⟩ := by
  induction path generalizing s recording with
  | nil =>
    simp [System.runFrom] at run
    subst recording
    exact ⟨rfl,[],rfl,rfl⟩
  | cons r rest ih =>
    rw [System.runFrom] at run
    cases found : check panel policy game cuts s r with
    | error => simp [gestures,Except.toOption,found] at run
    | ok areas =>
      cases ok : game.step s r.action with
      | none => simp [gestures,Except.toOption,found,ok] at run
      | some out =>
        cases tail : (gestures panel policy game cuts).runFrom out.state rest with
        | none => simp [gestures,Except.toOption] at tail; simp [gestures,Except.toOption,found,ok,tail] at run
        | some result =>
          obtain ⟨len,events,direct,replay⟩ := ih _ tail
          simp [gestures,Except.toOption] at tail
          simp [gestures,Except.toOption,found,ok,tail] at run
          subst recording
          refine ⟨by simp [len]; omega,out.signals ++ events,?_,?_⟩
          · simp [System.runFrom,ok,direct]
          · have both := pair panel policy game cuts s r areas out found ok
            change (controller panel policy game).runFrom (s,none)
              ([((),Phase.press areas.grab.center),((),Phase.release areas.drop.center)]
                ++ result.signals) = _
            rw [System.run_append,both]
            simp [replay]

/-- A requirement can vary by state. Return none on screens where it does not apply. -/
def issue (required : S → Option (Request I A)) (s : S) : Option AreaFailure := do
  let r ← required s
  match check panel policy game cuts s r with
  | .ok _ => none
  | .error why => some why

def Feasible (s : S) (r : Request I A) : Prop :=
  (game.step s r.action).isSome ∧
  (∃ area, CanGrab panel policy s r.source r.grabSize area) ∧
  (∃ area, CanDrop panel policy s r.source r.action r.dropSize area)

theorem issue_iff (required : S → Option (Request I A)) (s : S) :
    (issue panel policy game cuts required s).isSome ↔
      ∃ r, required s = some r ∧ ¬ Feasible panel policy game s r := by
  cases h : required s with
  | none => simp [issue,h]
  | some r =>
    have spec := findAreas_spec panel policy game s r.source r.action r.grabSize r.dropSize cuts
    simp only [issue,h,Option.bind_eq_bind,Option.bind,Option.some.injEq]
    unfold check Feasible
    cases result : findAreas panel policy game s r.source r.action r.grabSize r.dropSize cuts with
    | ok areas =>
      rw [result] at spec
      apply iff_of_false (by simp)
      rintro ⟨_,rfl,bad⟩
      exact bad ⟨spec.1,⟨_,spec.2.1⟩,⟨_,spec.2.2⟩⟩
    | error why =>
      rw [result] at spec
      refine iff_of_true rfl ⟨r,rfl,?_⟩
      rintro ⟨live,⟨g,hg⟩,⟨d,hd⟩⟩
      cases why with
      | rejected => simp [show game.step s r.action = none from spec] at live
      | noGrab => exact spec.2 g hg
      | noDrop => exact spec.2.2 d hd

/-- A path through feasible gestures ending at a failed requirement. -/
def FailsFrom (required : S → Option (Request I A)) : S → List (Request I A) → Prop
  | s, [] => ∃ r, required s = some r ∧ ¬ Feasible panel policy game s r
  | s, r :: rest => Feasible panel policy game s r ∧
      ∃ out, game.step s r.action = some out ∧ FailsFrom required out.state rest

private theorem fails_iff (required : S → Option (Request I A)) (s : S)
    (path : List (Request I A)) :
    (∃ out, (gestures panel policy game cuts).runFrom s path = some out ∧
      (issue panel policy game cuts required out.state).isSome) ↔
    FailsFrom panel policy game required s path := by
  induction path generalizing s with
  | nil => simpa [System.runFrom,FailsFrom] using issue_iff panel policy game cuts required s
  | cons r rest ih =>
    have feasible := issue_iff panel policy game cuts (fun _ => some r) s
    simp [issue] at feasible
    rw [FailsFrom,System.runFrom]
    cases found : check panel policy game cuts s r with
    | error why =>
      simp [found] at feasible
      simp [feasible,gestures,found,Except.toOption]
    | ok areas =>
      simp [found] at feasible
      obtain ⟨next,ok⟩ := Option.isSome_iff_exists.mp feasible.1
      have first : (gestures panel policy game cuts).step s r =
          some ⟨next.state,[((),.press areas.grab.center),((),.release areas.drop.center)]⟩ := by
        simp [gestures,found,Except.toOption,ok]
      simp [first,feasible,ok,← ih next.state]
      cases (gestures panel policy game cuts).runFrom next.state rest <;> simp

variable [DecidableEq S] [Hashable S] (choices : List (Request I A))
  (required : S → Option (Request I A)) (limit : Nat)

/-- Search by completed drags. The failing request is excluded from the path. -/
def findIssue :=
  (gestures panel policy game cuts).findRoute choices limit
    (fun s => (issue panel policy game cuts required s).isSome)

theorem findIssue_sound :
    RouteResult.Spec (fun path => (∀ r ∈ path, r ∈ choices) ∧
      FailsFrom panel policy game required game.initial path) limit
      (findIssue panel policy game cuts choices required limit) := by
  unfold findIssue
  apply RouteResult.Spec.transfer (System.findRoute_sound _ rfl)
  intro path
  exact and_congr_right fun _ => fails_iff panel policy game cuts required game.initial path

end Gamelib.DragDrop
