import Gamelib.Simulation.Prediction

/-! Retain the checkpoint state and provisional forecast without keeping confirmed history. -/

namespace Gamelib.System.Prediction

variable {S A E : Type}

/-- A forecast starting at absolute tick `first`. The proof covers the provisional run
from `base`. It does not certify how an externally supplied checkpoint was reached. -/
structure Live (game : System S A E) where
  first : Nat
  base : S
  provisional : List A
  forecast : Change S E
  simulated : game.runFrom base provisional = some forecast

variable {game : System S A E}

/-- Forget confirmed inputs and signals after the caller has consumed them. -/
def compact (p : Prediction game) : Live game :=
  ⟨p.confirmed.size,p.checkpoint.state,p.provisional,p.forecast,p.simulated⟩

/-- View pending inputs as a local prediction with tick zero at the checkpoint. -/
def Live.asPrediction (l : Live game) : Prediction {game with initial := l.base} where
  confirmed := #[]
  checkpoint := ⟨l.base,[]⟩
  trusted := rfl
  provisional := l.provisional
  forecast := l.forecast
  simulated := (game.runFrom_initial l.base l.base l.provisional).trans l.simulated

/-- Begin at a supplied checkpoint. The first input runs at tick `first`.
This validates the new segment alone. The caller supplies the checkpoint state. -/
def Live.start (game : System S A E) (first : Nat) (base : S) (inputs : List A) :
    Except (Failure A) (Live game) :=
  match h : simulateFrom game base first inputs with
  | .error e => .error e
  | .ok out => .ok ⟨first,base,inputs,out,simulateFrom_ok game h⟩

theorem Live.start_ok {first : Nat} {base : S} {inputs : List A} {l : Live game}
    (ok : Live.start game first base inputs = .ok l) :
    l.first = first ∧ l.base = base ∧ l.provisional = inputs ∧
    game.runFrom base inputs = some l.forecast := by
  unfold Live.start at ok
  split at ok
  · contradiction
  · rename_i h
    cases ok
    exact ⟨rfl,rfl,rfl,simulateFrom_ok game h⟩

theorem Live.start_error {first : Nat} {base : S} {inputs : List A} {e : Failure A}
    (bad : Live.start game first base inputs = .error e) :
    ∃ before a after s, inputs = before ++ a :: after ∧ game.endpoint base before = some s ∧
      game.step s a = none ∧ e = .rejected (first + before.length) a := by
  unfold Live.start at bad
  split at bad
  · cases bad
    exact simulateFrom_error game (by assumption)
  · contradiction

/-- Restoring a saved checkpoint and its pending inputs reconstructs the forecast exactly. -/
@[simp] theorem Live.start_self (l : Live game) :
    Live.start game l.first l.base l.provisional = .ok l := by
  have h := (simulateFrom_eq game l.base l.first l.provisional).trans l.simulated
  unfold start
  split <;> rename_i result <;> rw [result] at h
  · contradiction
  · have same := Option.some.inj h
    subst_vars
    rfl

end Gamelib.System.Prediction
