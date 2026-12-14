import Gamelib.Core.Resources
namespace Gamelib

/-- Costs must be affordable before outputs are credited. -/
structure Exchange (Kind : Type) where
  costs : List (Kind × Nat)
  outputs : List (Kind × Nat)

namespace Exchange
variable {K : Type} [DecidableEq K]

def amount (entries : List (K × Nat)) (k : K) : Nat :=
  ((entries.filter (fun e => e.1 == k)).map Prod.snd).sum

def settle (e : Exchange K) (s : Stock K) : Option (Stock K) :=
  if e.costs.all (fun x => amount e.costs x.1 ≤ s x.1)
  then some (fun k => s k - amount e.costs k + amount e.outputs k)
  else none

theorem balance (e : Exchange K) (s out : Stock K) (h : e.settle s = some out) (k : K) :
    out k + amount e.costs k = s k + amount e.outputs k := by
  unfold settle at h
  split at h
  · rename_i affordable
    have enough : amount e.costs k ≤ s k := by
      by_cases present : ∃ x ∈ e.costs, x.1 = k
      · obtain ⟨x,hx,rfl⟩ := present
        exact of_decide_eq_true (List.all_eq_true.mp affordable x hx)
      · have empty : e.costs.filter (fun x => x.1 == k) = [] := by
          simp [List.filter_eq_nil_iff] at *
          rintro _ b hb rfl
          exact present b hb
        simp [amount,empty]
    cases Option.some.inj h
    dsimp
    omega
  · contradiction
end Exchange

structure Submission (Player Choice : Type) where
  sender : Player
  round : Nat
  choice : Choice

/-- Accept exactly one current submission per participant in roster order. -/
def collectRound {P C : Type} [DecidableEq P] (players : List P) (turn : Nat)
    (received : List (Submission P C)) : Option (List (P × C)) := do
  guard (!players.isEmpty && players.Nodup && received.length == players.length)
  players.mapM fun p => do
    let cmd ← received.find? fun r => r.sender == p && r.round == turn
    return (p,cmd.choice)

end Gamelib
