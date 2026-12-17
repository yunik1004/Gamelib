import Gamelib.Simulation.Dynamics.Basic

/-! Project game states and signal lists into frames and record accepted steps. -/

namespace Gamelib

/-- Project the state and ordered signals of a game into a shared observation format. -/
structure Observation (S E V W : Type) where
  state : S → V
  event : E → List W

namespace Observation
variable {S T A E F V W : Type} (left : Observation S E V W) (right : Observation T F V W)
  (first : System S A E) (second : System T A F)

def read (out : Change S E) : V × List W :=
  (left.state out.state,out.signals.flatMap left.event)

/-- Record one entry per accepted input, stopping at the first rejection. -/
def steps (s : S) : List A → List (V × List W)
  | [] => []
  | a :: rest =>
    match first.step s a with
    | none => []
    | some out => left.read out :: steps out.state rest

private def collectSteps (s : S) (rev : List (V × List W)) : List A → List (V × List W)
  | [] => rev.reverse
  | a :: rest =>
    match first.step s a with
    | none => rev.reverse
    | some out => collectSteps out.state (left.read out :: rev) rest

private theorem collectSteps_eq (s : S) (rev : List (V × List W)) (path : List A) :
    left.collectSteps first s rev path = rev.reverse ++ left.steps first s path := by
  induction path generalizing s rev with
  | nil => simp [collectSteps, steps]
  | cons a rest ih =>
    cases h : first.step s a <;> simp [collectSteps, steps, h, ih]

private def stepsTR (s : S) (path : List A) := left.collectSteps first s [] path

@[csimp] private theorem steps_eq : @steps = @stepsTR := by
  funext S A E V W view game s path
  exact (collectSteps_eq view game s [] path).symm

def record (path : List A) :=
  (left.state first.initial,left.steps first first.initial path)

theorem steps_take (s : S) (path : List A) (n : Nat) :
    left.steps first s (path.take n) = (left.steps first s path).take n := by
  induction path generalizing s n with
  | nil => simp [steps]
  | cons a rest ih =>
    cases n with
    | zero => simp [steps]
    | succ n => cases h : first.step s a <;> simp [steps,h,ih]

section Reconstruction
variable (view : Observation S E V W) (game : System S A E)

/-- Emit one state and signal list per accepted input, including silent steps. -/
def frames : System S A (V × List W) where
  initial := game.initial
  step s a := (game.step s a).map fun c => ⟨c.state,[view.read c]⟩

theorem frames_runFrom (s : S) (xs : List A) :
    (view.frames game).runFrom s xs =
      (game.runFrom s xs).map fun c => ⟨c.state,view.steps game s xs⟩ := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [System.runFrom,System.runFrom,steps]
    have step : (view.frames game).step s a =
        (game.step s a).map (fun c => ⟨c.state,[view.read c]⟩) := rfl
    rw [step]
    cases h : game.step s a with
    | none => simp
    | some c =>
      cases tail : game.runFrom c.state xs <;> simp [ih,tail]

/-- Reject the entire recording when an input fails. Use record to inspect
the accepted prefix of a failing path. -/
def capture (xs : List A) : Option (V × List (V × List W)) :=
  ((view.frames game).replay xs).map fun c => (view.state game.initial,c.signals)

theorem capture_eq (xs : List A) :
    view.capture game xs = (game.replay xs).map (fun _ => view.record game xs) := by
  unfold capture System.replay
  rw [frames_runFrom]
  simp [frames,record,Function.comp_def]

theorem capture_length {xs : List A} {target : V × List (V × List W)}
    (ok : view.capture game xs = some target) : target.2.length = xs.length := by
  rw [capture_eq] at ok
  obtain ⟨c,run,rfl⟩ := Option.map_eq_some_iff.mp ok
  have len (s : S) (path : List A) (out : Change S E) (hit : game.runFrom s path = some out) :
      (view.steps game s path).length = path.length := by
    induction path generalizing s out with
    | nil => rfl
    | cons a rest ih =>
      obtain ⟨next,last,step,tail,rfl⟩ := game.runFrom_cons_iff.mp hit
      simp [steps,step,ih _ last tail]
  exact len game.initial xs c run

end Reconstruction
end Observation
end Gamelib
