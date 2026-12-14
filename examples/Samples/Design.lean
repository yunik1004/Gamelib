import Gamelib
import Samples.Presentation

open Gamelib (Change Check)
namespace Samples

inductive Pace where
  | continuous | turns | simultaneous | asynchronous | idle | hybrid
  deriving Repr

inductive Result (Player : Type) where
  | playing | draw | winners (players : List Player) | loss | ending (name : String)
  deriving Repr

structure Response (Signal : Type) where
  accepts : Signal → Bool
  delayMs : Nat
  cue : Signal → Cue

/-- Content holds genre data. Actions can encode time, simultaneous commands or external outcomes. -/
structure GameDesign (Content State Action Signal Player : Type) where
  title : String
  intent : String
  pace : Pace
  content : Content
  start : Content → State
  step : Content → State → Action → Option (Change State Signal)
  result : Content → State → Result Player := fun _ _ => .playing
  requirements : List (Check Content) := []
  invariants : List (Check State) := []
  responses : List (Response Signal) := []
  feedbackRequired : Signal → Bool := fun _ => false
  budget : Budget := ⟨128, 100, 15⟩

namespace GameDesign
variable {C S A E P : Type} (g : GameDesign C S A E P)

def cues (settings : Settings) (event : E) : List (Nat × Cue) :=
  g.responses.filterMap fun r =>
    if r.accepts event && settings.allows (r.cue event)
    then some (r.delayMs, r.cue event) else none

def inspect {α : Type} (checks : List (Check α)) (value : α) : List String :=
  checks.filterMap fun c => if c.test value then none else some c.message

def errors := inspect g.requirements g.content ++ inspect g.invariants (g.start g.content)
def Valid : Prop := g.errors = []

def validateEvent (settings : Settings) (e : E) : List String :=
  let outputs := g.cues settings e
  if g.feedbackRequired e && outputs.isEmpty then ["필수 피드백 누락"]
  else if outputs.any (fun (d,c) => d > g.budget.maxDelayMs || !c.valid g.budget)
    then ["연출 예산 초과 또는 리소스 오류"]
  else []

/-- Report the first rejected action using a one-based index. Reject actions after the session ends. -/
def replay (actions : List A) (settings : Settings := {}) :
    Except (Nat × List String) (Change S E) := do
  unless g.errors.isEmpty do throw (0, g.errors)
  let mut s := g.start g.content
  let mut events := []
  for a in actions, i in [1:actions.length+1] do
    match g.result g.content s with
    | .playing => pure ()
    | _ => throw (i, ["종료 후 입력"])
    let some next := g.step g.content s a | throw (i, ["허용되지 않은 입력"])
    let problems := inspect g.invariants next.state ++
      next.signals.flatMap (g.validateEvent settings)
    unless problems.isEmpty do throw (i, problems)
    s := next.state
    events := next.signals.reverse ++ events
  return ⟨s, events.reverse⟩

/-- Induction covers legal play sequences of arbitrary length. -/
inductive Reachable : S → Prop where
  | initial : Reachable (g.start g.content)
  | next {s : S} {a : A} {c : Change S E} :
    Reachable s → g.result g.content s = .playing →
    g.step g.content s a = some c → Reachable c.state

theorem invariant (ok : S → Prop) (base : ok (g.start g.content))
    (preserve : ∀ s a c, ok s → g.result g.content s = .playing →
      g.step g.content s a = some c → ok c.state)
    {s : S} (h : g.Reachable s) : ok s := by
  induction h with
  | initial => exact base
  | next _ playing step ih => exact preserve _ _ _ ih playing step

end GameDesign
end Samples
