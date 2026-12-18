import Gamelib.AI.TeamLearning

namespace GamelibTest.TeamLearning
open Gamelib Gamelib.TeamLearning

private def prior : Distribution Bool := ⟨[(true,1),(false,1)],by decide⟩
private def sensor (left : Bool) : Distribution Nat :=
  ⟨[(if left then 1 else 0,3),(if left then 0 else 1,1)],by cases left <;> decide⟩

private def first := posterior prior sensor 1
#guard first.any fun updated => updated.probability id == 3/4
#guard (first.bind fun d => posterior d sensor 1).any fun d => d.probability id == 9/10
#guard (first.bind fun d => posterior d sensor 0).any fun d => d.probability id == 1/2
#guard (posterior prior sensor 2).isNone

private def plans := [(true,true),(false,true),(true,false)]
private def legal (_ : Bool) (a : Bool × Bool) := a.1 != a.2
private def reward (left : Bool) (a : Bool × Bool) : Rat :=
  if a.1 == a.2 then 100 else if a.1 == left then 2 else -1

#guard bestPlan? prior plans legal reward == some (false,true)
#guard bestPlan? prior plans.reverse legal reward == some (true,false)
#guard (first.bind fun d => bestPlan? d plans legal reward) == some (true,false)
#guard (bestPlan? prior [(true,true)] legal reward).isNone
#guard (bestPlan? prior [] legal reward).isNone
#guard !safe prior (fun s _ => s) ()
#guard safe (⟨[(true,1),(false,0)],by decide⟩) (fun s _ => s) ()

private def fresh : Bandit (Bool × Bool) := {}
private def menu := plans.filter (safe prior legal)
private def played := fresh.record (false,true) 2
private def learned := played.train [((true,false),1/2),((false,true),-2)]

#guard fresh.mean? (false,true) == none
#guard fresh.choose? [] == none
#guard fresh.choose? menu == some (false,true)
#guard played.choose? menu == some (true,false)
#guard learned.stats (false,true) == (2,0)
#guard learned.mean? (false,true) == some 0
#guard learned.choose? menu == some (true,false)
#guard (learned.record (true,false) (-1/2)).choose? menu == some (false,true)
#guard (fresh.train [((false,true),-2),((true,false),-1)]).choose? menu == some (true,false)
#guard (fresh.train (List.replicate 100000 ((true,false),1/3))).stats (true,false) ==
  (100000,100000/3)

end GamelibTest.TeamLearning
