import Gamelib.Simulation.Checkpoint
import Gamelib.Verification.Branch
import Gamelib.Verification.Checkpoint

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

private def retained (s : State) := s.2

#guard cp.diagnose retained stage mode [] == some []
#guard cp.diagnose retained stage mode [.retry,.retry] == some []
#guard cp.diagnose retained stage mode [.retry,.retry,.retry] == none
#guard cp.diagnose retained stage mode [.retry,.retry,.retry,.gate] == none
#guard cp.findFailure retained stage mode [.retry] 2 == .unreachable
#guard refund.diagnose retained stage mode [.retry] == some [.retained (3,1) (0,2)]

private def shifted : Gamelib.Checkpoint State Nat :=
  ⟨Prod.fst,fun live saved => (saved+1,live.2)⟩
#guard shifted.diagnose retained stage mode [.retry] == some [.saved 0 1]

private def broken : Gamelib.Checkpoint State Nat :=
  ⟨Prod.fst,fun live saved => if saved == 0 then (saved,live.2) else (saved+1,0,2)⟩

#guard broken.findFailure retained stage mode [.retry] 2 == .unreachable
#guard broken.findFailure retained stage mode [.gate,.retry] 1 == .cutoff
#guard broken.findFailure retained stage mode [.gate,.retry] 2 == .found [.gate,.retry]
#guard broken.diagnose retained stage mode [.gate,.retry] ==
  some [.saved 1 2,.retained (4,1) (0,2)]
#guard broken.diagnose retained stage mode [.gate,.retry,.move 0] == some []
#guard ((broken.audit retained stage mode).replay [.gate,.retry,.move 0]).map Change.signals ==
  some [.saved 1 2,.retained (4,1) (0,2)]

-- The same restore is correct for every retry-only trace and fails after a gate.
example {path : List Input} (onlyRetry : ∀ a ∈ path, a ∈ [Input.retry])
    {out : Change (State × Nat) Input}
    (run : (broken.system stage mode).replay path = some out) :
    retained out.state.1 = path.foldl (fun r _ => (r.1 + 3,r.2 - 1)) (0,2) := by
  apply broken.findFailure_record retained stage mode (limit := 2) _ onlyRetry _ _ run
  · rw [show broken.findFailure retained stage mode [.retry] 2 = .unreachable by native_decide]
    trivial
  · rintro ⟨p,t,l⟩ a c ha step
    cases List.mem_singleton.mp ha
    cases l <;> simp [stage] at step
    subst c
    rfl

#guard decide ((RouteResult.found [Input.gate,.retry]).ExcludesThrough 2 1)
#guard !decide ((RouteResult.found [Input.gate,.retry]).ExcludesThrough 2 2)
#guard decide ((RouteResult.cutoff (A := Input)).ExcludesThrough 1 1)
#guard !decide ((RouteResult.cutoff (A := Input)).ExcludesThrough 1 2)
#guard !decide ((RouteResult.invalidCertificate (A := Input)).ExcludesThrough 1 0)

end GamelibTest.Checkpoint
