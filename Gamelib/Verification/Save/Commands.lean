import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Save.Basic

/-! Interleave gameplay and reloads and prove which state properties survive restoration. -/

namespace Gamelib.SaveCodec
variable {S D A E : Type} (codec : SaveCodec S D) (game : System S A E)
  (canSave : S → Bool)

/-- Interleave gameplay inputs with attempts to save and immediately reload. -/
inductive Command (Action : Type) where
  | input (action : Action)
  | reload
  deriving Repr, DecidableEq

/-- Run gameplay as usual. A reload succeeds only when the state allows saving
and the decoder accepts the encoded state. A successful reload emits no signals. -/
def withReload : System S (Command A) E where
  initial := game.initial
  step s cmd :=
    match cmd with
    | .input a => game.step s a
    | .reload =>
      if canSave s then (codec.decode (codec.encode s)).map fun t => ⟨t,[]⟩
      else none

/-- Preserve a property through any sequence of accepted inputs and reloads.
A restore may change the state if the result still satisfies the property.
Disabled saves and failed decodes have no successor state. -/
theorem withReload_invariant (p : S → Prop) (base : p game.initial)
    (preserve : ∀ s a c, p s → game.step s a = some c → p c.state)
    (restore : ∀ s t, p s → canSave s → codec.decode (codec.encode s) = some t → p t)
    {s : S} (reach : (codec.withReload game canSave).Reachable s) : p s := by
  refine (codec.withReload game canSave).invariant p base ?_ reach
  intro t cmd c ok step
  cases cmd with
  | input a => exact preserve t a c ok step
  | reload =>
    cases allowed : canSave t with
    | false => simp [withReload,allowed] at step
    | true =>
      simp only [withReload,allowed,↓reduceIte,Option.map_eq_some_iff] at step
      obtain ⟨u,decoded,rfl⟩ := step
      exact restore t u ok allowed decoded

/-- A permitted save leaves the reference run untouched. -/
def reference : System S (Command A) E :=
  (SaveCodec.mk id some).withReload game canSave

/-- Permitted reloads in the reference game preserve the set of reachable states. -/
theorem reference_reachable_iff (s : S) :
    (reference game canSave).Reachable s ↔ game.Reachable s := by
  constructor
  · intro reach
    exact (SaveCodec.mk id some).withReload_invariant game canSave game.Reachable .start
      (fun _ _ _ seen step => .next seen step) (by simp; exact fun _ seen _ => seen) reach
  · intro reach
    induction reach with
    | start => exact .start
    | @next t a out _ step ih => exact .next (a := Command.input a) ih step

theorem lossless_steps (ok : codec.Lossless game canSave) {s : S} (reach : game.Reachable s)
    (commands : List (Command A)) :
    (codec.withReload game canSave).runFrom s commands =
      (reference game canSave).runFrom s commands := by
  induction commands generalizing s with
  | nil => rfl
  | cons cmd rest ih =>
    rw [System.runFrom,System.runFrom]
    cases cmd with
    | input a =>
      cases step : game.step s a with
      | none => simp [reference,withReload,step]
      | some out =>
        have same := ih (s := out.state) (.next reach step)
        simp [reference,withReload,step] at same ⊢
        rw [same]
    | reload =>
      cases save : canSave s with
      | false => simp [reference,withReload,save]
      | true =>
        have same := ih reach
        simp [reference,withReload,save,ok s reach save] at same ⊢
        rw [same]

end Gamelib.SaveCodec
