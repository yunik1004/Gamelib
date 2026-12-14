import Gamelib.Core.Foundation
namespace Gamelib

structure Change (State Event : Type) where
  state : State
  signals : List Event := []
  deriving Repr

structure Transition (State Action Event : Type) where
  enabled : State → Action → Bool
  effect : State → Action → Change State Event

structure System (State Action Event : Type) where
  initial : State
  step : State → Action → Option (Change State Event)

variable {S A E : Type}

def Transition.run (t : Transition S A E) (s : S) (a : A) :=
  if t.enabled s a then some (t.effect s a) else none

namespace System
variable (m : System S A E)

def runFrom (s : S) : List A → Option (Change S E)
  | [] => some ⟨s, []⟩
  | a :: rest => do
    let next ← m.step s a
    let tail ← runFrom next.state rest
    return ⟨tail.state, next.signals ++ tail.signals⟩

def replay := m.runFrom m.initial

inductive Reachable : S → Prop where
  | start : Reachable m.initial
  | next {s : S} {a : A} {c : Change S E} :
    Reachable s → m.step s a = some c → Reachable c.state

theorem invariant (p : S → Prop) (base : p m.initial)
    (preserve : ∀ s a c, p s → m.step s a = some c → p c.state)
    {s : S} (h : m.Reachable s) : p s := by
  induction h with
  | start => exact base
  | next _ step ih => exact preserve _ _ _ ih step

theorem run_reachable {s : S} (h : m.Reachable s) {actions : List A}
    {c : Change S E} (run : m.runFrom s actions = some c) : m.Reachable c.state := by
  induction actions generalizing s c with
  | nil => simp [runFrom] at run; subst c; exact h
  | cons a rest ih =>
    cases hs : m.step s a with
    | none => simp [runFrom, hs] at run
    | some next =>
      cases ht : m.runFrom next.state rest with
      | none => simp [runFrom, hs, ht] at run
      | some tail =>
        simp [runFrom, hs, ht] at run
        subst c
        exact ih (c := tail) (.next h hs) ht

end System
end Gamelib
