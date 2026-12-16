import Gamelib.Simulation.Checkpoint
import Gamelib.Verification.Branch

namespace GamelibTest.Checkpoint
open Gamelib

inductive Input where
  | move (n : Nat)
  | gate
  | retry
  deriving Repr, DecidableEq

private abbrev State := Nat × Nat × Nat

-- The gate advances the position before capture. A retry consumes a life and three ticks.
private def stage : Gamelib.System State Input Input where
  initial := (0,0,2)
  step
    | (p,t,l), .move n => some ⟨(p+n,t+n,l),[.move n]⟩
    | (p,t,l), .gate => some ⟨(p+1,t+1,l),[.gate]⟩
    | (_,_,0), .retry => none
    | (p,t,l+1), .retry => some ⟨(p,t+3,l),[.retry]⟩

private def mode (_ : State) (a : Input) (_ : Change State Input) : Gamelib.Checkpoint.Mode :=
  match a with
  | .move _ => .keep
  | .gate => .save
  | .retry => .retry

private def cp : Gamelib.Checkpoint State Nat := .first
private def game := cp.system stage mode

#guard game.initial == ((0,0,2),0)
#guard (game.replay [.move 2,.retry]).map Change.state == some ((0,5,1),0)
#guard (game.replay [.move 2,.gate,.move 3,.gate,.move 2,.retry,.retry]).map Change.state ==
  some ((7,15,0),7)
#guard (game.replay [.retry,.retry,.retry]).isNone
#guard (game.replay [.move 2,.gate,.move 1,.retry]).map Change.signals ==
  some [.move 2,.gate,.move 1,.retry]
#guard (game.runFrom ((40,10,2),5) [.retry]).map Change.state == some ((5,13,1),5)

private def charge (t : Nat) : Input → Nat
  | .move n => t + n
  | .gate => t + 1
  | .retry => t + 3

example {x : State × Nat} {xs : List Input} {out : Change (State × Nat) Input}
    (h : game.runFrom x xs = some out) :
    out.state.1.2.1 = xs.foldl charge x.1.2.1 := by
  apply cp.run_record stage mode (fun s => s.2.1) charge (by intros; rfl) _ h
  rintro ⟨p,t,l⟩ a c step
  cases a <;> cases l <;> simp [stage] at step <;> subst c <;> rfl

-- Copying the whole state back would refund the life on the first retry.
private def refund : Gamelib.Checkpoint State State := ⟨id,fun _ saved => saved⟩
private def lostCost {D : Type} (s : State × D) (a : Input) (out : Change (State × D) Input) :=
  if a == .retry && out.state.1.2.2 >= s.1.2.2 then ["refund"] else []

#guard (refund.system stage mode).findStepIssues lostCost [.gate,.retry] 1 == .found [.retry]
#guard game.findStepIssues lostCost [.retry] 2 == .unreachable
end GamelibTest.Checkpoint
