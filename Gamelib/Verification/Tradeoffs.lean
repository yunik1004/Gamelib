import Gamelib.Verification.Tradeoffs.Certificate
import Gamelib.Verification.Tradeoffs.Plans
import Gamelib.Verification.Tradeoffs.Spec
import Std.Data.HashMap
import Std.Data.TreeMap

/-! Search for replayable routes that minimize two costs. -/

namespace Gamelib.System
variable {S A E : Type} (m : System S A E)
    (cost spend : S → A → Change S E → Nat) (actions : List A) (choices : S → List A) (goal : S → Bool)

variable [DecidableEq S] [Hashable S]

-- Ordered by increasing usage, surviving prices strictly decrease. A single
-- predecessor suffices to test dominance. Each deleted entry was inserted once.
private abbrev Pending := Std.TreeMap Nat Nat

private def dominatesAt (rows : Pending) (x : Tradeoff A) :=
  (rows.getEntryLE? x.usage).any fun (_,p) => p ≤ x.price

private def insertNew (rows : Pending) (x : Tradeoff A) : Pending := Id.run do
  let mut kept := rows
  for _ in [:rows.size] do
    let some (u,y) := kept.getEntryGE? x.usage | break
    if y < x.price then break
    kept := kept.erase u
  return kept.insert x.usage x.price

-- Queue entries share reversed path tails. Discard entries superseded before expansion.
private def exploreLabels (limit : Nat) :
    Option (Std.HashMap S (List (Nat × Nat)) × List (Tradeoff A)) := Id.run do
  let initial : Tradeoff A := ⟨0,0,[]⟩
  if goal m.initial then
    return some ((∅ : Std.HashMap S (List (Nat × Nat))).insert m.initial [(0,0)],[initial])
  let mut labels : Std.HashMap S Pending := ∅
  labels := labels.insert m.initial (insertNew ∅ initial)
  let mut finished : Pending := ∅
  let mut queue := #[(m.initial,initial)]
  let mut head := 0
  let mut plans : Array (Tradeoff A) := #[]
  for expanded in [:limit+1] do
    -- Skip stale labels without charging an expansion. A finished plan
    -- also covers every extension of a label it dominates.
    let mut next := none
    for i in [head:queue.size] do
      let some (s,x) := queue[i]? | break
      if dominatesAt finished x then continue
      unless (labels.getD s ∅).get? x.usage == some x.price do
        continue
      next := some (s,x)
      head := i+1
      break
    let some (s,x) := next | break
    if expanded == limit then return none
    for a in choices s do
      let some c := m.step s a | continue
      let candidate : Tradeoff A :=
        ⟨x.price + cost s a c, x.usage + spend s a c, a :: x.path⟩
      let old := labels.getD c.state ∅
      if dominatesAt old candidate then continue
      labels := labels.insert c.state (insertNew old candidate)
      if goal c.state then
        unless dominatesAt finished candidate do finished := insertNew finished candidate
        plans := plans.push {candidate with path := candidate.path.reverse}
      else
        queue := queue.push (c.state,candidate)
  return some (labels.map (fun _ rows => rows.toList.map Prod.swap),plans.toList)

variable [DecidableEq A]

/-- Return one replay per incomparable pair. The limit counts non-goal
state and cost pairs expanded, including any later superseded. -/
def tradeoffsBy (limit : Nat) : Tradeoffs A :=
  match m.exploreLabels cost spend choices goal limit with
  | none => .cutoff
  | some (labels,candidates) =>
    m.certifyTradeoffsBy cost spend choices goal labels candidates

theorem tradeoffsBy_sound {limit : Nat} {plans : List (Tradeoff A)}
    (hit : m.tradeoffsBy cost spend choices goal limit = .complete plans) :
    m.FrontierBySpec cost spend choices goal plans := by
  unfold tradeoffsBy at hit
  split at hit
  · contradiction
  · exact m.certifyTradeoffsBy_sound cost spend choices goal hit

/-- Use the same action list at every state. -/
def tradeoffs (limit : Nat) : Tradeoffs A :=
  m.tradeoffsBy cost spend (fun _ => actions) goal limit

theorem tradeoffs_sound {limit : Nat} {plans : List (Tradeoff A)}
    (hit : m.tradeoffs cost spend actions goal limit = .complete plans) :
    m.FrontierSpec cost spend actions goal plans :=
  (m.frontierBySpec_fixed cost spend actions goal plans).mp
    (m.tradeoffsBy_sound cost spend (fun _ => actions) goal hit)

end Gamelib.System
