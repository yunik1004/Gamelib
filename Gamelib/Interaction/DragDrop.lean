import Gamelib.Simulation.Dynamics.Basic
import Gamelib.Interaction.Interface

namespace Gamelib.DragDrop

inductive Phase where
  | press (point : Point2)
  | move (point : Point2)
  | release (point : Point2)
  | cancel
  deriving Repr, DecidableEq

structure Capture (P I : Type) where
  owner : P
  source : I
  origin : Point2
  current : Point2
  deriving Repr, DecidableEq

/-- The caller chooses draggable widgets and maps releases to game actions. -/
structure Policy (I S A : Type) where
  draggable : S → I → Bool
  drop : S → I → I → Point2 → Option A

inductive Outcome (A : Type) where
  | ignored
  | grabbed
  | moved
  | cancelled
  | invalid
  | rejected (action : A)
  | committed (action : A)
  deriving Repr, DecidableEq

structure Result (P I S A E : Type) where
  state : S
  held : Option (Capture P I)
  outcome : Outcome A
  signals : List E
  deriving Repr

variable {P I S K B A E : Type}

/-- Signed preview position preserves the grab offset beyond the top and left edges. -/
def Capture.preview (c : Capture P I) (anchor : Point2) : Int × Int :=
  ((anchor.1 : Int) + c.current.1 - c.origin.1,
   (anchor.2 : Int) + c.current.2 - c.origin.2)

variable (panel : Panel I S K B) (policy : Policy I S A) (game : System S A E)

/-- Hit-test the front widget before checking whether it accepts input. -/
def hit (s : S) (point : Point2) : Option I := panel.hit s point

variable [DecidableEq I] [DecidableEq P]

/-- Revalidate the source in the current screen and resolve the release point.
The preview belongs outside the panel's hit-test layers. -/
def resolve (s : S) (source : I) (point : Point2) : Option A := do
  guard ((panel.focusOrder s).contains source && policy.draggable s source)
  let target ← hit panel s point
  policy.drop s source target point

def step (s : S) (held : Option (Capture P I)) (pointer : P) (phase : Phase) :
    Result P I S A E :=
  let ignore : Result P I S A E := ⟨s,held,.ignored,[]⟩
  match held with
  | none =>
    match phase with
    | .press point =>
      match hit panel s point with
      | some source => if policy.draggable s source then
          ⟨s,some ⟨pointer,source,point,point⟩,.grabbed,[]⟩ else ignore
      | none => ignore
    | _ => ignore
  | some c =>
    if pointer ≠ c.owner then ignore else
    match phase with
    | .press _ => ignore
    | .move point => ⟨s,some { c with current := point },.moved,[]⟩
    | .cancel => ⟨s,none,.cancelled,[]⟩
    | .release point =>
      match resolve panel policy s c.source point with
      | none => ⟨s,none,.invalid,[]⟩
      | some a =>
        match game.step s a with
        | none => ⟨s,none,.rejected a,[]⟩
        | some out => ⟨out.state,none,.committed a,out.signals⟩

theorem other_pointer (s : S) (c : Capture P I) (pointer : P) (phase : Phase)
    (other : pointer ≠ c.owner) :
    step panel policy game s (some c) pointer phase = ⟨s,some c,.ignored,[]⟩ := by
  simp [step,other]

theorem release_clears (s : S) (c : Capture P I) (point : Point2) :
    (step panel policy game s (some c) c.owner (.release point)).held = none := by
  simp [step]
  split <;> first | rfl | split <;> rfl

/-- An owner release commits exactly when the UI and the game both accept it. -/
theorem commit_iff (s : S) (c : Capture P I) (point : Point2) (a : A) :
    (step panel policy game s (some c) c.owner (.release point)).outcome = .committed a ↔
      resolve panel policy s c.source point = some a ∧ (game.step s a).isSome := by
  simp [step]
  cases resolve panel policy s c.source point with
  | none => simp
  | some action =>
    by_cases eq : action = a
    · subst action
      cases h : game.step s a <;> simp [h]
    · cases h : game.step s action <;> simp [h,eq]

/-- Every game change comes from an accepted release by the owner. -/
theorem step_spec (s : S) (held : Option (Capture P I)) (pointer : P) (phase : Phase) :
    let r := step panel policy game s held pointer phase
    match r.outcome with
    | .committed a => ∃ c point, held = some c ∧ pointer = c.owner ∧ phase = .release point ∧
        resolve panel policy s c.source point = some a ∧
        game.step s a = some ⟨r.state,r.signals⟩ ∧ r.held = none
    | _ => r.state = s ∧ r.signals = [] := by
  cases held with
  | none =>
    cases phase <;> simp [step]
    rename_i point
    cases hit panel s point with
    | none => exact ⟨rfl,rfl⟩
    | some source => by_cases h : policy.draggable s source <;> simp [h]
  | some c =>
    by_cases eq : pointer = c.owner
    · subst pointer
      cases phase <;> simp [step]
      rename_i point
      cases h : resolve panel policy s c.source point with
      | none => exact ⟨rfl,rfl⟩
      | some a => cases g : game.step s a <;> simp [g]
    · rw [other_pointer panel policy game s c pointer phase eq]
      exact ⟨rfl,rfl⟩

/-- Ignored and rejected gestures leave the replay running. -/
def controller : System (S × Option (Capture P I)) (P × Phase) E where
  initial := (game.initial,none)
  step state input :=
    let r := step panel policy game state.1 state.2 input.1 input.2
    some ⟨(r.state,r.held),r.signals⟩

def Outcome.actions : Outcome A → List A
  | .committed a => [a]
  | _ => []

/-- Extract just the accepted game actions in input order. -/
def actions (s : S) (held : Option (Capture P I)) : List (P × Phase) → List A
  | [] => []
  | (pointer,phase) :: rest =>
    let r := step panel policy game s held pointer phase
    r.outcome.actions ++ actions r.state r.held rest

private theorem one (s : S) (held : Option (Capture P I)) (pointer : P) (phase : Phase) :
    let r := step panel policy game s held pointer phase
    game.runFrom s r.outcome.actions = some ⟨r.state,r.signals⟩ := by
  have spec := step_spec panel policy game s held pointer phase
  generalize step panel policy game s held pointer phase = r at spec ⊢
  dsimp only at spec ⊢
  cases h : r.outcome <;> rw [h] at spec <;>
    try exact congrArg some (congr (congrArg Change.mk spec.1.symm) spec.2.symm)
  obtain ⟨_,_,_,_,_,_,ok,_⟩ := spec
  simp [Outcome.actions,System.runFrom,ok]

/-- Direct replay of accepted drops reproduces both state and ordered signals. -/
theorem actions_spec (s : S) (held : Option (Capture P I)) (inputs : List (P × Phase)) :
    game.runFrom s (actions panel policy game s held inputs) =
      ((controller panel policy game).runFrom (s,held) inputs).map
        (fun c => ⟨c.state.1,c.signals⟩) := by
  induction inputs generalizing s held with
  | nil => rfl
  | cons input rest ih =>
    obtain ⟨pointer,phase⟩ := input
    let r := step panel policy game s held pointer phase
    rw [actions,System.run_append]
    have ok := one panel policy game s held pointer phase
    dsimp only at ok
    rw [ok,System.runFrom]
    simp only [controller,Option.bind_eq_bind,Option.bind]
    simp only [controller] at ih
    rw [ih]
    generalize System.runFrom _ _ rest = tail
    cases tail <;> rfl

end Gamelib.DragDrop
