import Gamelib.Logic.RankRewards
import Gamelib.Simulation.Claims

open Gamelib Leaderboard
namespace RankRewardsTest

def scores : List (String × Nat) :=
  [("Zoe",12),("Sam",8),("Ada",10),("Pat",10),("Sam",10),("Kim",8)]
def board := higher.index scores
def prizes : List (Band Nat) :=
  [⟨"first",1,some 2,100⟩,⟨"second",2,some 3,50⟩,
   ⟨"third",3,some 4,20⟩,⟨"participation",1,none,5⟩]

#guard prizes.map board.rewardCount == [1,3,0,5]
#guard board.rewardBudget prizes id == 275
#guard grants board.board.toList prizes ==
  [("Zoe",100),("Zoe",5),("Ada",50),("Ada",5),("Pat",50),("Pat",5),
   ("Sam",50),("Sam",5),("Kim",5)]
#guard board.rewardBudget (prizes ++ prizes) id == 550
#guard board.rewardBudget ([] : List (Band Nat)) id == 0
#guard (higher.index ([] : List (Nat × Nat))).rewardBudget prizes id == 0
#guard (board.update [("Kim",10)]).rewardBudget prizes id == 325

#guard board.rewardBudget (List.replicate 100000 ⟨"bonus",2,some 3,5⟩) id == 1500000

def rules : List (Band (Nat × Nat)) :=
  (List.range 6).flatMap fun lo =>
    (none :: (List.range 6).map some).map fun stop =>
      ⟨"range",lo,stop,(lo+1,stop.getD 9)⟩

def checkBoard (d : Direction) (xs : List (Nat × Nat)) : Bool :=
  let idx := d.index xs
  let rows := d.rows xs
  let expected := rows.flatMap fun r => rules.filterMap fun b =>
    if r.rank < b.first || b.stop.any (fun stop => stop ≤ r.rank) then none
    else some (r.player,b.output)
  grants rows rules == expected &&
    (List.range 4).all (fun i => idx.rewards rules i ==
      ((expected.filter (fun g => g.1 == i)).map Prod.snd)) &&
    idx.rewardBudget rules Prod.fst == (expected.map fun g => g.2.1).sum &&
    idx.rewardBudget rules Prod.snd == (expected.map fun g => g.2.2).sum &&
    rules.all fun b => idx.rewardCount b == (rows.filter fun r => b.accepts r.rank).length

def logs : Nat → List (List (Nat × Nat))
  | 0 => [[]]
  | n+1 => (logs n).flatMap fun xs => (List.range 3).flatMap fun i =>
    (List.range 3).map fun v => (i,v) :: xs

#guard (logs 3).all fun xs => checkBoard higher xs && checkBoard lower xs

#guard board.rewards prizes "Sam" == [50,5]
#guard board.rewards (prizes ++ prizes) "Sam" == [50,5,50,5]
#guard board.rewards prizes "Guest" == []
#guard board.rewards (prizes.take 3) "Kim" == []

def wallet : Gamelib.System Nat Nat Nat :=
  ⟨10,fun balance spend => some ⟨balance - spend,[]⟩⟩

def credit (_ : Nat) (balance coins : Nat) : Option (Change Nat Nat) :=
  if balance + coins ≤ 60 then some ⟨balance + coins,[coins]⟩ else none

def rewards (season : Nat) :=
  if season = 7 then board.rewards prizes "Sam" else []

def claims := Claims.bundles wallet rewards credit

#guard match (claims.system []).replay [.inr 7] with
  | some c => c.state == (10,[]) && c.signals == [.denied 7 .blocked]
  | none => false

#guard match (claims.system []).replay [.inr 7,.inl 5,.inr 7,.inr 7,.inr 8] with
  | some c => c.state == (60,[7]) && c.signals ==
      [.denied 7 .blocked,.source 50,.source 5,.granted 7,.denied 7 .paid,.denied 8 .locked]
  | none => false

#guard ((claims.system [7]).replay [.inr 7]).map Change.signals == some [.denied 7 .paid]

end RankRewardsTest
