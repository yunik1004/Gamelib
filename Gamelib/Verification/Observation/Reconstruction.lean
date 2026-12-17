import Gamelib.Verification.Reachability.Alternatives
import Gamelib.Verification.Observation.Recording
import Gamelib.Verification.SignalRoute

/-! Recover input sequences and distinguish unique recordings from ambiguous ones. -/

namespace Gamelib.Observation

variable {S A E V W : Type} (view : Observation S E V W) (game : System S A E)
variable [BEq S] [Hashable S] [DecidableEq A] [DecidableEq V] [DecidableEq W]

/-- Reconstruct inputs from an observed recording. The source and target
games may use different action types. Each accepted input consumes one frame. -/
def reproduce (actions : List A) (target : V × List (V × List W)) : RouteResult A :=
  if view.state game.initial = target.1 then
    match (view.frames game).signalRoute target.2 actions target.2.length (fun _ => true) with
    | .cutoff => .unreachable
    | result => result
  else .unreachable

theorem reproduce_spec [LawfulBEq S] (actions : List A) (target : V × List (V × List W)) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧ view.capture game path = some target)
      target.2.length (view.reproduce game actions target) := by
  unfold reproduce
  split
  · rename_i same
    have cert := (view.frames game).signalRoute_spec target.2 actions target.2.length (fun _ => true)
    have matched := cert.transfer (q := fun path =>
        (∀ a ∈ path, a ∈ actions) ∧ view.capture game path = some target) (by
      intro path
      unfold capture
      cases h : (view.frames game).replay path <;> simp [same,Prod.ext_iff])
    cases h : (view.frames game).signalRoute target.2 actions target.2.length (fun _ => true) <;>
      rw [h] at matched
    case cutoff =>
      intro path hit
      exact (Nat.ne_of_lt (matched path hit)) (view.capture_length game hit.2)
    all_goals exact matched
  · rename_i diff
    rintro path ⟨_,run⟩
    obtain ⟨out,_,eq⟩ := Option.map_eq_some_iff.mp run
    exact diff (congrArg Prod.fst eq)

theorem reproduce_found [LawfulBEq S] {actions path : List A} {target : V × List (V × List W)}
    (found : view.reproduce game actions target = .found path) :
    (∀ a ∈ path, a ∈ actions) ∧ path.length = target.2.length ∧
    (game.replay path).isSome ∧ view.record game path = target := by
  have spec := view.reproduce_spec game actions target
  rw [found] at spec
  obtain ⟨⟨allowed,ok⟩,_,_⟩ := spec
  have len := view.capture_length game ok
  rw [capture_eq] at ok
  obtain ⟨out,run,same⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨allowed,len.symm,by simp [run],same⟩

inductive Reconstruction (A : Type) where
  | impossible
  | unique (path : List A)
  | ambiguous (first second : List A)
  | invalidCertificate
  deriving DecidableEq, Repr

private def alternative (actions : List A) (target : V × List (V × List W)) (path : List A) :=
  ((view.frames game).markPath path).signalRoute target.2 actions target.2.length
    (fun x => x.2 != some path.length)

/-- Classify the input lists that reproduce the entire recording.
Two different inputs can produce the same frame and reach the same state. -/
def classifyRecording (actions : List A) (target : V × List (V × List W)) : Reconstruction A :=
  match view.reproduce game actions target with
  | .unreachable => .impossible
  | .found first =>
    match view.alternative game actions target first with
    | .found second => .ambiguous first second
    | .unreachable | .cutoff => .unique first
    | .invalidCertificate => .invalidCertificate
  | _ => .invalidCertificate

omit [BEq S] [Hashable S] [DecidableEq A] [DecidableEq V] [DecidableEq W] in
def Reproduces (actions : List A) (target : V × List (V × List W)) (path : List A) : Prop :=
  (∀ a ∈ path, a ∈ actions) ∧ view.capture game path = some target

def ReconstructionSpec (actions : List A) (target : V × List (V × List W)) : Reconstruction A → Prop
  | .impossible => ∀ path, ¬ view.Reproduces game actions target path
  | .unique path => view.Reproduces game actions target path ∧
      ∀ other, view.Reproduces game actions target other → other = path
  | .ambiguous first second => view.Reproduces game actions target first ∧
      view.Reproduces game actions target second ∧ second ≠ first
  | .invalidCertificate => True

variable [LawfulBEq S]

private theorem alternative_spec (actions : List A) (target : V × List (V × List W))
    (first : List A) (hit : view.Reproduces game actions target first) :
    RouteResult.Spec (fun path => view.Reproduces game actions target path ∧ path ≠ first)
      target.2.length (view.alternative game actions target first) := by
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit.2
  have initial : view.state game.initial = target.1 := congrArg Prod.fst eq
  apply (((view.frames game).markPath first).signalRoute_spec target.2 actions target.2.length
    (fun x => x.2 != some first.length)).transfer
  intro path
  obtain ⟨pos,same,run⟩ := (view.frames game).markPath_replay first path
  unfold Reproduces capture
  rw [run]
  cases (view.frames game).replay path <;> simp [initial,same,Prod.ext_iff,and_assoc]

theorem classifyRecording_spec (actions : List A) (target : V × List (V × List W)) :
    view.ReconstructionSpec game actions target (view.classifyRecording game actions target) := by
  unfold classifyRecording
  have cert := view.reproduce_spec game actions target
  cases h : view.reproduce game actions target <;> rw [h] at cert
  case unreachable => exact cert
  case invalidCertificate => trivial
  case cutoff => trivial
  case found first =>
    simp only
    have alt := view.alternative_spec game actions target first cert.1
    cases other : view.alternative game actions target first <;> rw [other] at alt
    case found => exact ⟨cert.1,alt.1⟩
    case unreachable =>
      exact ⟨cert.1,fun xs ok => by
        apply Classical.byContradiction
        intro diff
        exact alt xs ⟨ok,diff⟩⟩
    case cutoff =>
      refine ⟨cert.1,?_⟩
      intro xs ok
      apply Classical.byContradiction
      intro diff
      exact (Nat.ne_of_lt (alt xs ⟨ok,diff⟩)) (view.capture_length game ok.2)
    case invalidCertificate => trivial

end Gamelib.Observation
