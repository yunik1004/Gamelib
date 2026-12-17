import Gamelib.Verification.Balance

namespace GamelibTest.Balance
open Gamelib
private def market (price : Int) : Gamelib.System Bool Bool Int :=
  ⟨false,fun owned buy => if buy == owned then none
    else some ⟨buy,[if buy then -4 else price]⟩⟩

#guard ((market 5).profitable [false,true] 1 4).isNone
#guard ((market 5).profitable [false,true] 2 3).isNone
#guard ((market 4).profitable [false,true] 4 4).isNone
#guard ((market 5).profitable [false,true] 2 4).map Trace.actions == some [true,false]
example (n : Nat) : Budget.solvent 4 (System.repeatInputs [-4,5] n) :=
  Budget.solvent_repeat 4 _ (by rw [Budget.solvent_iff]; decide) (by decide) n

private def payoff (a b : Bool) : Int := if b then 2 else if a then 1 else 0
#guard dominates payoff [false,true] true false
#guard !dominates payoff [true] true false
#guard !dominates payoff [] true false
#guard !dominates payoff [false,true] false true
private def curve : Growth Nat := ⟨[1,2],4,2⟩
#guard curve.firstJump 2 0 == none
#guard curve.firstJump 2 (10^40) == some 3
#guard curve.firstJump 2 2 == none
#guard curve.firstJump 2 3 == some 3
#guard (Growth.mk [3] 2 1 : Growth Nat).firstJump 5 1 == some 1

private def unlockShop : Gamelib.System Nat Nat Int :=
  ⟨0,fun s a => match s,a with
    | 0,0 => some ⟨1,[-2]⟩
    | 1,1 => some ⟨2,[-4]⟩
    | 2,2 => some ⟨1,[5]⟩
    | _,_ => none⟩

#guard (unlockShop.profitable [0,1,2] 5 6).isNone
#guard (unlockShop.opportunity [0,1,2] 1 2 5).isNone
#guard (unlockShop.opportunity [0,1,2] 1 2 6).map
  (fun (setup,loop) => (setup.actions,loop.actions)) == some ([0],[1,2])

-- Distinct histories reach the same state. Keep the result for the first
-- accepted history, even when an earlier choice leads to a longer solution.
private def evaluate (t : Trace Nat Nat Int) : Option (List Int) :=
  if t.outcome.state == 1 then some t.outcome.signals else none

private def entrances : Gamelib.System Nat Nat Int :=
  ⟨0,fun s a => match s,a with
    | 0,0 => some ⟨2,[]⟩
    | 0,1 | 2,1 => some ⟨1,[-3]⟩
    | 0,2 => some ⟨1,[-2]⟩
    | 1,3 => some ⟨1,[-2,3]⟩
    | 1,4 => some ⟨1,[1]⟩
    | _,_ => none⟩

#guard (entrances.findTraceResult [0,1,2,3] 0 evaluate).isNone
#guard (entrances.findTraceResult [0,1,2,3] 2 evaluate).map
  (fun (t,result) => (t.actions,result)) == some ([1],[-3])
#guard (entrances.findTraceResult [2,1] 1 evaluate).map Prod.snd == some [-2]
#guard (entrances.findTraceResult [] (10^80) evaluate).isNone
#guard (entrances.findTraceResult [] 0 (fun t => some t.outcome.state)).map Prod.snd == some 0
#guard (entrances.opportunity [0,1,2,3,4] 2 1 4).map
  (fun (setup,loop) => (setup.actions,loop.actions)) == some ([1],[4])
#guard (entrances.opportunity [0,1,2,3,4] 2 1 5).map
  (fun (setup,loop) => (setup.actions,loop.actions)) == some ([1],[3])
#guard (entrances.opportunity [0,1,2,3] 2 1 4).map
  (fun (setup,loop) => (setup.actions,loop.actions)) == some ([2],[3])

private def batch : Gamelib.System Unit Unit Int :=
  ⟨(),fun _ _ => some ⟨(),List.replicate 100000 0 ++ [-1,2]⟩⟩

#guard (batch.opportunity [()] 0 1 0).isNone
#guard (batch.opportunity [()] 0 1 1).map
  (fun (setup,loop) => (setup.actions,loop.actions)) == some ([],[()])

end GamelibTest.Balance
