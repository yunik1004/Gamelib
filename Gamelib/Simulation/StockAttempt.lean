import Gamelib.Core.Probability.Bind
import Gamelib.Core.Probability.Compact
import Gamelib.Core.FirstHit.Schedule
import Gamelib.Simulation.Exchange.Basic

namespace Gamelib.FirstHit

/-- Pay all costs before the draw. A miss credits a fixed bundle before the
next attempt. A hit ends the schedule. -/
structure StockAttempt (K A : Type) where
  costs : List (K × Nat)
  onMiss : List (K × Nat) := []
  table : Distribution A

variable {K A : Type} [DecidableEq K] (hit : A → Bool) (steps : List (StockAttempt K A))

def StockAttempt.exchange (step : StockAttempt K A) : Exchange K :=
  ⟨step.costs,step.onMiss⟩

/-- Number of attempts available if every earlier attempt misses. -/
def affordableWithStock (initial : Stock K) :=
  Exchange.affordablePrefix initial (steps.map StockAttempt.exchange)

/-- Minimum opening stock needed to pay the first n attempts, including the
last attempt's costs and only the preceding refunds. -/
def requiredThrough (n : Nat) :=
  Exchange.required ((steps.take n).map StockAttempt.exchange)

theorem affordableWithStock_iff (initial : Stock K) (n : Nat) :
    n ≤ affordableWithStock steps initial ↔
      n ≤ steps.length ∧ sufficient initial (requiredThrough steps n) := by
  simp only [affordableWithStock,Exchange.affordablePrefix_iff,List.length_map,
    requiredThrough,List.map_take]

/-- This schedule stops at the first success or the first unaffordable attempt. -/
def stockDraw (initial : Stock K) : Distribution (Option Nat) :=
  draw hit ((steps.take (affordableWithStock steps initial)).map StockAttempt.table)

def probabilityWithStock (initial : Stock K) : Rat :=
  let n := affordableWithStock steps initial
  probabilityBy hit ((steps.take n).map StockAttempt.table) n

theorem stockDraw_probability (initial : Stock K) :
    (stockDraw hit steps initial).probability Option.isSome =
      probabilityWithStock hit steps initial := by
  apply draw_probability
  simp only [List.length_map,List.length_take]
  exact Nat.min_le_left _ _

theorem probabilityWithStock_eq (initial : Stock K) :
    probabilityWithStock hit steps initial =
      probabilityBy hit (steps.map StockAttempt.table) (affordableWithStock steps initial) := by
  simp only [probabilityWithStock,probabilityBy,List.map_take,List.take_take,Nat.min_self]

theorem probabilityWithStock_mono {small large : Stock K} (more : sufficient large small) :
    probabilityWithStock hit steps small ≤ probabilityWithStock hit steps large := by
  rw [probabilityWithStock_eq,probabilityWithStock_eq]
  apply probabilityBy_mono
  obtain ⟨len,pays⟩ := (affordableWithStock_iff steps small _).mp (Nat.le_refl _)
  exact (affordableWithStock_iff steps large _).mpr
    ⟨len,fun k => Nat.le_trans (pays k) (more k)⟩

/-- Least initial amount of every resource for the target probability.
None means that even unlimited stock cannot meet the target. -/
def minimumStock (target : Rat) : Option (Stock K) :=
  (firstAtLeast hit (steps.map StockAttempt.table) target).map (requiredThrough steps)

theorem minimumStock_iff (target : Rat) (initial : Stock K) :
    (∃ need, minimumStock hit steps target = some need ∧ sufficient initial need) ↔
      target ≤ probabilityWithStock hit steps initial := by
  rw [minimumStock,probabilityWithStock_eq,← firstAtLeast_iff]
  have spec := firstAtLeast_spec hit (steps.map StockAttempt.table) target
  cases h : firstAtLeast hit (steps.map StockAttempt.table) target with
  | none => simp
  | some n =>
    rw [h] at spec
    have len : n ≤ steps.length := by simpa using spec.1
    simp [affordableWithStock_iff,len]

theorem minimumStock_spec (target : Rat) :
    match minimumStock hit steps target with
    | none => ∀ initial, ¬ target ≤ probabilityWithStock hit steps initial
    | some need => target ≤ probabilityWithStock hit steps need ∧
        ∀ initial, target ≤ probabilityWithStock hit steps initial → sufficient initial need := by
  have eq := minimumStock_iff hit steps target
  cases h : minimumStock hit steps target with
  | none => simpa [h] using eq
  | some need =>
    simp [h] at eq
    exact ⟨(eq need).mp (fun _ => Nat.le_refl _),fun s => (eq s).mpr⟩

/-- Smallest up-front grant, taking the player's current stock into account. -/
def minimumGrant (initial : Stock K) (target : Rat) : Option (Stock K) :=
  (minimumStock hit steps target).map fun need k => need k - initial k

theorem minimumGrant_iff (initial : Stock K) (target : Rat) (extra : Stock K) :
    (∃ grant, minimumGrant hit steps initial target = some grant ∧ sufficient extra grant) ↔
      target ≤ probabilityWithStock hit steps (fun k => initial k + extra k) := by
  rw [minimumGrant,← minimumStock_iff]
  cases minimumStock hit steps target with
  | none => simp
  | some need =>
    simp [sufficient]
    apply forall_congr'
    intro k
    omega

/-- Each weighted outcome specifies its own payout, including on a hit. -/
structure PayoutAttempt (K A : Type) where
  costs : List (K × Nat)
  table : Distribution (A × List (K × Nat))

def StockAttempt.withPayouts (step : StockAttempt K A) (hit : A → Bool) : PayoutAttempt K A :=
  ⟨step.costs,step.table.map fun a => (a,if hit a then [] else step.onMiss)⟩

inductive StockStatus (A : Type) where
  | hit (reward : A)
  | shortfall
  | missed
  deriving DecidableEq, Repr

structure StockResult (K A : Type) where
  status : StockStatus A
  attempts : Nat
  remaining : Stock K

/-- A successful payment credits the selected payout before checking for a hit. -/
def StockResult.advance (r : StockResult K A) (hit : A → Bool) (costs : List (K × Nat))
    (outcome : A × List (K × Nat)) : StockResult K A :=
  match r.status with
  | .missed =>
    match (Exchange.mk costs outcome.2).settle r.remaining with
    | none => { r with status := .shortfall }
    | some s => ⟨if hit outcome.1 then .hit outcome.1 else .missed,r.attempts + 1,s⟩
  | _ => r

theorem StockResult.advance_shortfall (r : StockResult K A) (costs : List (K × Nat))
    (outcome : A × List (K × Nat)) (live : r.status = .missed)
    (short : ∃ k, r.remaining k < Exchange.amount costs k) :
    r.advance hit costs outcome = { r with status := .shortfall } := by
  have unpaid : ¬ (costs.all fun x => Exchange.amount costs x.1 ≤ r.remaining x.1) = true := by
    rw [(Exchange.mk costs outcome.2).affordable_iff]
    obtain ⟨k,h⟩ := short
    exact fun pays => Nat.not_le_of_gt h (pays k)
  simp [advance,live,Exchange.settle,unpaid]

theorem StockResult.advance_balance (r : StockResult K A) (costs : List (K × Nat))
    (outcome : A × List (K × Nat)) (live : r.status = .missed)
    (pays : ∀ k, Exchange.amount costs k ≤ r.remaining k) (k : K) :
    (r.advance hit costs outcome).remaining k + Exchange.amount costs k =
      r.remaining k + Exchange.amount outcome.2 k := by
  have paid := ((Exchange.mk costs outcome.2).affordable_iff r.remaining).mpr pays
  simp only at paid
  simp [advance,live,Exchange.settle,paid]
  specialize pays k
  omega

private def resources (steps : List (PayoutAttempt K A)) :=
  (steps.flatMap fun step => step.costs.map Prod.fst ++
    step.table.entries.flatMap fun x => x.1.2.map Prod.fst).eraseDups

/-- Stop on a hit or an unpaid cost. Merge equal statuses, attempt counts and
balances after each draw. Resources outside the schedule retain their initial amounts. -/
def stockOutcomes [DecidableEq A] (steps : List (PayoutAttempt K A)) (initial : Stock K) :
    Distribution (StockResult K A) :=
  let keys := resources steps
  let encode (r : StockResult K A) := (r.status,r.attempts,keys.map fun k => (k,r.remaining k))
  let decode (x : StockStatus A × Nat × List (K × Nat)) : StockResult K A :=
    ⟨x.1,x.2.1,fun k => (x.2.2.lookup k).getD (initial k)⟩
  let start := Distribution.certain (encode ⟨.missed,0,initial⟩)
  let final := steps.foldl (fun states step =>
    (states.productWith step.table fun x outcome =>
      encode ((decode x).advance hit step.costs outcome)).compact) start
  final.map decode

/-- Indices and tickets start at zero. The upper bound is exclusive. -/
inductive ReplayError where
  | missing (index : Nat)
  | invalid (index ticket bound : Nat)
  | extra (index ticket : Nat)
  deriving DecidableEq, Repr

structure StockReplay (K A : Type) extends StockResult K A where
  drawn : List (A × List (K × Nat))

private def finish (s : Stock K) (status : StockStatus A) (n : Nat)
    (rev : List (A × List (K × Nat))) : List Nat → Except ReplayError (StockReplay K A)
  | [] => .ok ⟨⟨status,n,s⟩,rev.reverse⟩
  | t::_ => .error (.extra n t)

private def replayFrom (s : Stock K) (n : Nat) (rev : List (A × List (K × Nat)))
    (tickets : List Nat) : List (PayoutAttempt K A) → Except ReplayError (StockReplay K A)
  | [] => finish s .missed n rev tickets
  | step::rest =>
    if paid : Exchange.canPay step.costs s then
      match tickets with
      | [] => .error (.missing n)
      | t::ts =>
        let bound := Distribution.totalWeight step.table.entries
        if h : t < bound then
          let draw := step.table.draw ⟨t,h⟩
          match he : (Exchange.mk step.costs draw.2).settleCached s with
          | none => by simp [Exchange.settleCached_eq,Exchange.settle,← Exchange.canPay_eq,paid] at he
          | some next =>
            if hit draw.1 then finish next (.hit draw.1) (n+1) (draw::rev) ts
            else replayFrom next (n+1) (draw::rev) ts rest
        else .error (.invalid n t bound)
    else finish s .shortfall n rev tickets

open Exchange.Internal in
private def replayBalances (base : Stock K) (saved : List (K × Nat)) (n : Nat)
    (rev : List (A × List (K × Nat))) (tickets : List Nat) :
    List (PayoutAttempt K A) → Except ReplayError (StockReplay K A)
  | [] => finish (read base saved) .missed n rev tickets
  | step::rest =>
    if Exchange.canPay step.costs (read base saved) then
      match tickets with
      | [] => .error (.missing n)
      | t::ts =>
        let bound := Distribution.totalWeight step.table.entries
        if h : t < bound then
          let draw := step.table.draw ⟨t,h⟩
          let next := applyPaid base saved ⟨step.costs,draw.2⟩
          if hit draw.1 then finish (read base next) (.hit draw.1) (n+1) (draw::rev) ts
          else replayBalances base next (n+1) (draw::rev) ts rest
        else .error (.invalid n t bound)
    else finish (read base saved) .shortfall n rev tickets
termination_by structural remaining => remaining

private theorem replayBalances_eq (base : Stock K) (saved : List (K × Nat)) (n : Nat)
    (rev : List (A × List (K × Nat))) (tickets : List Nat) (steps : List (PayoutAttempt K A)) :
    replayBalances hit base saved n rev tickets steps =
      replayFrom hit (Exchange.Internal.read base saved) n rev tickets steps := by
  induction steps generalizing saved n rev tickets with
  | nil => rw [replayBalances.eq_1,replayFrom.eq_1]
  | cons step rest ih =>
    cases tickets with
    | nil => simp [replayBalances,replayFrom]
    | cons t ts =>
      rw [replayBalances,replayFrom]
      split
      · rename_i paid
        dsimp only
        split
        · rename_i valid
          let draw := step.table.draw ⟨t,valid⟩
          have eq := Exchange.Internal.applyPaid_eq base saved ⟨step.costs,draw.2⟩ paid
          symm
          split <;> rename_i he <;> rw [eq] at he
          · contradiction
          · cases he
            simp only [ih]
            rfl
        · rfl
      · rfl

private def replayFlat (s : Stock K) := replayBalances (A := A) hit s []

@[csimp] private theorem replayFrom_eq : @replayFrom = @replayFlat := by
  funext K A inst hit s n rev tickets steps
  exact (replayBalances_eq hit s [] n rev tickets steps).symm

/-- Validate an exact recording against the original tables. A shortfall
consumes no ticket. No tickets may follow a hit or a shortfall. -/
def replayStock (steps : List (PayoutAttempt K A)) (initial : Stock K) (tickets : List Nat) :=
  replayFrom hit initial 0 [] tickets steps

private def ledger (step : PayoutAttempt K A) (draw : A × List (K × Nat)) : Exchange K :=
  ⟨step.costs,draw.2⟩

private theorem replayFrom_spec (steps : List (PayoutAttempt K A)) (s : Stock K)
    (n : Nat) (rev : List (A × List (K × Nat))) (tickets : List Nat) (r : StockReplay K A)
    (ok : replayFrom hit s n rev tickets steps = .ok r) :
    ∃ draws, r.drawn = rev.reverse ++ draws ∧ r.attempts = n + tickets.length ∧
      draws.length = tickets.length ∧ tickets.length ≤ steps.length ∧
      Exchange.run s (steps.zipWith ledger draws) = some r.remaining := by
  induction steps generalizing s n rev tickets with
  | nil =>
    cases tickets <;> simp [replayFrom,finish] at ok
    subst r
    exact ⟨[],by simp [Exchange.run]⟩
  | cons step steps ih =>
    rw [replayFrom] at ok
    split at ok
    · rename_i paid
      cases tickets with
      | nil => contradiction
      | cons t ts =>
        simp only at ok
        split at ok
        · rename_i valid
          let draw := step.table.draw ⟨t,valid⟩
          split at ok
          · rename_i he
            simp [Exchange.settleCached_eq,Exchange.settle,← Exchange.canPay_eq,paid] at he
          rename_i next he
          have settled : (ledger step draw).settle s = some next :=
            (Exchange.settleCached_eq _ _).symm.trans he
          split at ok
          · cases ts <;> simp [finish] at ok
            subst r
            exact ⟨[draw],by simp [Exchange.run,settled,draw]⟩
          · obtain ⟨ds,order,count,len,bound,run⟩ := ih next (n+1) (draw::rev) ts ok
            refine ⟨draw::ds,?_,?_,by simp [len],by simp [bound],?_⟩
            · simpa using order
            · simp only [List.length_cons]; omega
            · simp [Exchange.run,settled,run]
        · contradiction
    · cases tickets <;> simp [finish] at ok
      subst r
      exact ⟨[],by simp [Exchange.run]⟩

/-- Each accepted ticket pays for one draw. Reapplying those costs and
payouts as exchanges reconstructs the final inventory exactly. -/
theorem replayStock_spec (steps : List (PayoutAttempt K A)) (initial : Stock K)
    (tickets : List Nat) (r : StockReplay K A)
    (ok : replayStock hit steps initial tickets = .ok r) :
    r.attempts = tickets.length ∧ r.drawn.length = tickets.length ∧
    tickets.length ≤ steps.length ∧
    Exchange.run initial (steps.zipWith (fun step draw => ⟨step.costs,draw.2⟩) r.drawn) =
      some r.remaining := by
  obtain ⟨ds,order,count,len,bound,run⟩ := replayFrom_spec hit steps initial 0 [] tickets r ok
  simp only [List.reverse_nil,List.nil_append] at order
  rw [order]
  exact ⟨by simpa using count,len,bound,run⟩

end Gamelib.FirstHit
