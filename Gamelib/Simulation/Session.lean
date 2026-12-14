import Gamelib.Simulation.Exchange

namespace Gamelib

structure Snapshot (S : Type) where
  turn : Nat
  state : S
  deriving DecidableEq, Repr

/-- The authenticated player identity comes from the caller, separately from the submission. -/
structure Session (P S A : Type) where
  players : List P
  authorized : S → P → A → Bool
  resolve : S → List (P × A) → Option S

namespace Session
variable {P S A : Type} [DecidableEq P] (session : Session P S A)

def orders (base : Snapshot S) (packets : List (P × Submission P A)) :
    Option (List (P × A)) := do
  guard (packets.all fun (p,c) => p == c.sender)
  let ordered ← collectRound session.players base.turn (packets.map Prod.snd)
  guard (ordered.all fun (p,a) => session.authorized base.state p a)
  return ordered

def advance (base : Snapshot S) (packets : List (P × Submission P A)) :
    Option (Snapshot S) := do
  let ordered ← session.orders base packets
  let next ← session.resolve base.state ordered
  return ⟨base.turn+1,next⟩

theorem advance_eq (base : Snapshot S) (xs ys : List (P × Submission P A))
    (same : session.orders base xs = session.orders base ys) :
    session.advance base xs = session.advance base ys := by
  unfold advance
  rw [same]

def replay (base : Snapshot S) (rounds : List (List (P × Submission P A))) :=
  rounds.foldlM session.advance base

/-- Rebuild from an authoritative checkpoint. Reject stale, incomplete or divergent histories. -/
def reconnect [DecidableEq S] (player : P) (base current : Snapshot S)
    (rounds : List (List (P × Submission P A))) : Option (Snapshot S) :=
  if session.players.contains player && session.replay base rounds == some current
  then some current else none

theorem reconnect_iff [DecidableEq S] (p : P) (base current restored : Snapshot S)
    (rounds : List (List (P × Submission P A))) :
    session.reconnect p base current rounds = some restored ↔
      p ∈ session.players ∧ session.replay base rounds = some current ∧ current = restored := by
  simp [reconnect,and_assoc]

end Session
end Gamelib
