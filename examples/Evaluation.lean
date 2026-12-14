import Gamelib
import Genres
import Footprints
open Gamelib
namespace Evaluation

namespace Link
inductive Tier where
  | minor | normal | large | lethal
  deriving DecidableEq
def fraction : Tier → Rat
  | .minor => 1/8 | .normal => 1/4 | .large => 1/2 | .lethal => 3/4
def amount (t : Tier) (maxHP : Nat) := Rounding.up.scale (fraction t) maxHP
def roster (party enemies items resonance : Nat) :=
  party ≤ 4 ∧ enemies ≤ 3 ∧ items ≤ 6 ∧ resonance ≤ 3
#guard ([Tier.minor,.normal,.large,.lethal].map (amount · 101)) == [13,26,51,76]
#guard amount .minor 8 == 1 && amount .minor 0 == 0
example : roster 4 3 6 3 := by unfold roster; decide
example : ¬roster 5 3 6 3 := by unfold roster; decide
end Link

namespace Racing
inductive Second
inductive CellPerSecond
abbrev Speed := Quantity CellPerSecond Rat
abbrev Accel := Rate CellPerSecond Second
def sample : Quantity Second Rat := ⟨166667/10000000⟩
def velocity (v : Speed) (w s : Bool) (dt := sample) : Speed :=
  let toward := fun (target : Rat) (rate : Accel) =>
    Quantity.mk (UnitTag := CellPerSecond) (approach v.value target (rate.apply dt).value)
  if s && v.value > 0 then toward 0 ⟨12⟩
  else if s && !w then toward (-3) ⟨4⟩
  else if w && !s then toward 12 ⟨8⟩
  else toward 0 ⟨2⟩
def boost : Rate CellPerSecond CellPerSecond := ⟨3/2⟩
#guard (velocity ⟨0⟩ true false ⟨3/2⟩).value == 12
#guard (velocity ⟨12⟩ true true ⟨1⟩).value == 0
#guard (velocity ⟨0⟩ true true).value == 0
#guard (velocity ⟨0⟩ false true ⟨1⟩).value == -3
#guard (velocity ⟨-1⟩ false false ⟨1⟩).value == 0
#guard (velocity ⟨0⟩ true false).value == 8 * sample.value
#guard (boost.apply ⟨12⟩).value == 18
end Racing

namespace School
def scale : Scale := { low := 1, high := 5 }
def shift : Scale := { low := -1, high := 1 }
inductive Event where
  | promiseKept | publicHelp | promiseBroken | baselessBlame | directLoss
def delta : Event → Int
  | .promiseKept | .publicHelp => 1
  | .promiseBroken | .baselessBlame | .directLoss => -1
def trust (initial : Int) (events : List Event) :=
  scale.adjust initial (shift.clamp (events.map delta).sum)
theorem bounded (s : Int) (es : List Event) : 1 ≤ trust s es ∧ trust s es ≤ 5 :=
  scale.inRange _
def week : Cycle := { first := 0, period := 13 }
def weekSlots := 5*2 + 3
def freeBlocks := weekSlots - 2
def chapter : Cycle := { first := 0, period := 4*weekSlots }
#guard trust 2 [.promiseKept,.publicHelp] == 3
#guard trust 2 [.promiseBroken,.publicHelp] == 2
#guard trust 1 [.directLoss,.baselessBlame] == 1
#guard trust 5 [.promiseKept] == 5
#guard weekSlots == 13 && freeBlocks == 11 && week.due 36 == chapter.due 9
#guard chapter.count 51 == 1 && chapter.count 52 == 2
end School

namespace Aquarium
inductive Phase where
  | unseen | active | resolving | complete
  deriving DecidableEq
inductive Input where
  | inspect | solve | interrupt | commit
  deriving DecidableEq
def puzzle : Transitions Phase Input := [
  ⟨.unseen,.inspect,.active⟩,⟨.active,.solve,.resolving⟩,
  ⟨.resolving,.interrupt,.active⟩,⟨.resolving,.commit,.complete⟩]
inductive Fact where
  | keychain | map | tank | eastWall
  deriving DecidableEq
def lobby : Gate Fact := { required := [.keychain,.map,.tank,.eastWall] }
def act (p : Phase) (a : Input) (known : List Fact) : Option Phase :=
  if a == .solve && !lobby.opened known then none else puzzle.step p a
theorem noRepeat (a : Input) (facts : List Fact) : act .complete a facts = none := by
  unfold act
  split
  · rfl
  · cases a <;> rfl
#guard puzzle.deterministic
#guard puzzle.network.distance .unseen .complete 3 == some 3
#guard (puzzle.network.distance .unseen .complete 2).isNone
#guard act .active .solve [.keychain,.map,.tank,.eastWall] == some .resolving
#guard act .active .solve [.map,.tank,.eastWall] == none
#guard act .resolving .interrupt [] == some .active
end Aquarium

namespace Slime
def cycle : Cycle := { first := 4500, period := 4500 }
def baseTax : Nat → Nat
  | 0 => 0
  | 1 => 100
  | 2 => 200
  | n+3 => 450 * 2^n
def lost (units : Nat) := (Rounding.down.scale (1/3) units).toNat
def community (due stock : Nat) := min stock (lost due)
def pay (due stock reserve : Nat) :=
  let contribution := community due stock
  let payment : Exchange Unit := ⟨[((),due-contribution)],[]⟩
  (stock - contribution, (payment.settle (fun _ => reserve)).map (· ()))
#guard cycle.count 4499 == 0 && cycle.count 4500 == 1 && cycle.count 9000 == 2
#guard ((List.range 9).map fun n => baseTax (n+1)) == [100,200,450,900,1800,3600,7200,14400,28800]
#guard lost 8 == 2
#guard pay 100 60 67 == (27,some 0)
#guard pay 100 60 66 == (27,none)
#guard pay 100 20 90 == (0,some 10)
def paths : Network Nat := ⟨fun | 0 => [1] | 1 => [0,2] | 2 => [1] | _ => []⟩
#guard (perceive paths 2 [⟨"A",0,1⟩,⟨"B",3,9⟩]).isNone
#guard (perceive paths 2 [⟨"Z",1,1⟩,⟨"A",0,3⟩]).map (·.id) == some "Z"
#guard (perceive paths 2 [⟨"Z",1,1⟩,⟨"A",1,1⟩]).map (·.id) == some "A"
end Slime

namespace Rhythm
inductive Beat
inductive Millisecond
def timing (bpm : Nat) (_ : bpm > 0) : Rate Millisecond Beat := ⟨60000 / (bpm : Rat)⟩
def halfWindow (bpm : Nat) (h : bpm > 0) := ((timing bpm h).apply ⟨1/4⟩).value
#guard halfWindow 120 (by decide) == 125
#guard halfWindow 90 (by decide) == 500/3
#guard (prioritize id [⟨300,2⟩,⟨100,3⟩,⟨300,1⟩]).map (·.event) == [3,1,2]
end Rhythm

namespace Sport
def catchTime : Window := { start := 100, stop := 241 }
#guard catchTime.active 240 && !catchTime.active 241
#guard !catchTime.overlap {start := 241,stop := 250}
end Sport

namespace Freight
open Genres.Freight
#guard assign 1 20 [route,{ route with id := "A", arrival := 21 }] == some "B"
end Freight

namespace Strategy
#guard continuousHold 4 299 4 1 == 300
#guard continuousHold 4 299 3 1 == 0
end Strategy

namespace WindowGame
open Footprints
#guard (game.monitor controls reference).isOk
#guard (game.monitor controls ending).isOk
end WindowGame

end Evaluation

namespace Evaluation
namespace Sport
structure Score where
  survivors : Nat
  catches : Nat
  hits : Nat
  possession : Bool
def winner (home away : Score) :=
  byKeys [ascending Score.survivors, ascending Score.catches, ascending Score.hits,
    ascending Score.possession] home away == .gt
#guard winner ⟨2,0,0,false⟩ ⟨1,3,2,true⟩
#guard winner ⟨2,1,0,false⟩ ⟨2,0,2,true⟩
#guard winner ⟨2,1,1,false⟩ ⟨2,1,0,true⟩
#guard !winner ⟨2,1,0,false⟩ ⟨2,1,0,true⟩
end Sport

namespace Freight
inductive Cause where
  | facility | vehicle | road
  deriving DecidableEq
def priority : Cause → Nat
  | .facility => 0 | .vehicle => 1 | .road => 2
def bottleneck (failures : Timeline Nat Cause) :=
  (prioritize priority failures).head?.map Timed.event
#guard bottleneck [⟨2,.vehicle⟩,⟨2,.facility⟩,⟨3,.road⟩] == some .facility
#guard bottleneck [⟨1,.road⟩,⟨2,.facility⟩] == some .road
end Freight

namespace Rhythm
inductive Signal where
  | finish | judge
  deriving DecidableEq
def ordered (xs : Timeline Nat Signal) :=
  prioritize (fun | .judge => 0 | .finish => 1) xs
#guard (ordered [⟨500,.finish⟩,⟨500,.judge⟩]).map (·.event) == [.judge,.finish]
end Rhythm

namespace Strategy
structure Situation where
  abandoned : Bool
  finalOpen : Bool
  conquest : Bool
  ownCore : Nat
  enemyCore : Nat
  flagWinner : Option Bool
  timedOut : Bool

inductive Reason where
  | abandon | both | lost | enemy | flags (won : Bool) | timeout | ongoing
  deriving DecidableEq
def result : Decision Situation Reason := [
  onValue "J_ABANDON" (·.abandoned) .abandon,
  onValue "J_SIMULTANEOUS_CORE" (fun x => x.finalOpen && x.ownCore == 0 && x.enemyCore == 0) .both,
  onValue "J_PLAYER_CORE" (fun x => x.finalOpen && x.ownCore == 0) .lost,
  onValue "J_AI_CORE" (fun x => x.finalOpen && x.conquest && x.enemyCore == 0) .enemy,
  ⟨"J_FLAG_ONE",fun x => x.finalOpen && !x.conquest && x.flagWinner.isSome,
    fun x => .flags (x.flagWinner.getD false)⟩,
  onValue "J_TIME" (·.timedOut) .timeout,
  onValue "J_CONTINUE" (fun _ => true) .ongoing]
def frame : Situation := ⟨false,true,false,0,0,some true,true⟩
#guard result.run frame == some .both
#guard result.run {frame with abandoned := true} == some .abandon
#guard result.run {frame with ownCore := 1} == some (.flags true)
#guard result.run {frame with ownCore := 1, conquest := true} == some .enemy
#guard result.run {frame with finalOpen := false, timedOut := false} == some .ongoing
end Strategy

namespace WindowGame
open Footprints
def targetMinimum : Point2 := (48,48)
#guard (toolbar.smallTargets tutorial targetMinimum).isEmpty
#guard (toolbar.smallTargets afterFirst targetMinimum).isEmpty
#guard (toolbar.smallTargets { afterFirst with page := some 0 } targetMinimum).isEmpty
end WindowGame

-- Synthetic boundary cases for reusable library functions.
namespace Library
def rewards : Distribution Nat := ⟨[(0,1),(10,3),(99,0)],by decide⟩
#guard rewards.expectation (fun n => n) == 15/2
#guard rewards.probability (· > 0) == 3/4
def recipe : Exchange Nat := ⟨[(1,2),(1,2)],[(1,9)]⟩
#guard (recipe.settle (fun _ => 3)).isNone
#guard (recipe.settle (fun _ => 4)).map (· 1) == some 9
#guard collectRound [1,2] 3 [⟨2,3,8⟩,⟨1,3,9⟩] == some [(1,9),(2,8)]
#guard (collectRound [1,2] 3 [⟨2,3,8⟩,⟨2,3,9⟩]).isNone
#guard (collectRound [1,2] 3 [⟨2,2,8⟩,⟨1,3,9⟩]).isNone
#guard (collectRound [1,2] 3 [⟨2,3,8⟩,⟨9,3,9⟩]).isNone
#guard Memory.recall ⟨"sound",10⟩ 9 == some "sound"
#guard Memory.recall ⟨"sound",10⟩ 10 == none
#guard conflictsWith ⟨1, "A", {start := 1, stop := 3}⟩ ⟨1,"B",{start := 2, stop := 5}⟩
def art : Asset Nat RGB := ⟨1,"base",⟨0,1,2⟩⟩
#guard (art.variant 2 (fun c => {c with red := 3})).content == ⟨3,1,2⟩
#guard art.content.red == 0
end Library
end Evaluation

namespace Evaluation
namespace Rhythm
def captionSeconds (letters : Nat) := min (5 : Rat) (3/2 + (letters : Rat) / 25)
def pass (hits total : Nat) := total > 0 && hits ≤ total && 4*hits ≥ 3*total
#guard captionSeconds 0 == 3/2 && captionSeconds 10 == 19/10 && captionSeconds 88 == 5
#guard pass 3 4 && !pass 2 4 && !pass 0 0
end Rhythm

namespace Strategy
structure Standing where
  flags : Nat
  ownRatio : Rat
  opponentRatio : Rat
  flagSeconds : Nat
local instance : Ord Rat := ⟨fun a b => if a < b then .lt else if a = b then .eq else .gt⟩
def tiebreak (conquest : Bool) (home away : Standing) : Bool :=
  let primary := if conquest then (fun s : Standing => -s.opponentRatio)
                 else (fun s : Standing => (s.flags : Rat))
  byKeys [ascending primary,ascending Standing.ownRatio,ascending Standing.flagSeconds] home away == .gt
def snapshot : Standing := ⟨2,1/2,1/4,30⟩
#guard !tiebreak true snapshot snapshot
#guard tiebreak true snapshot { snapshot with opponentRatio := 1/2 }
#guard tiebreak false snapshot { snapshot with flags := 1, ownRatio := 1 }
#guard !tiebreak false snapshot { snapshot with flagSeconds := 31 }
end Strategy

namespace Racing
def recovery (prior elapsed : Rat) :=
  let goal := min 12 prior
  let start := prior / 2
  start + (goal - start) * min 1 (max 0 elapsed / (3/2))
#guard recovery 12 0 == 6 && recovery 12 (3/4) == 9 && recovery 12 2 == 12
#guard recovery 18 (3/2) == 12
end Racing
end Evaluation

namespace Evaluation

def WindowGame.restore {Save : Type} (valid : Save → Bool) (primary backup : Save) :=
  recoverValid valid primary backup
#guard WindowGame.restore (· > 0) 0 2 == some 2
#guard WindowGame.restore (· > 0) 1 2 == some 1
#guard WindowGame.restore (· > 0) 0 0 == none

/-- Each row holds one participant's first 30 elapsed times in milliseconds. -/
def Link.acceptRound (rows : List (List Nat)) : Bool :=
  rows.length == 24 &&
  rows.all (fun r => r.length == 30 && (r.filter (· ≤ 20000)).length ≥ 27) &&
  (nearestRank 90 rows.flatten).any (· ≤ 20000)
#guard Link.acceptRound (List.replicate 24 (List.replicate 27 20000 ++ List.replicate 3 20001))
#guard !Link.acceptRound (List.replicate 30 20001 :: List.replicate 23 (List.replicate 30 1))
#guard nearestRank 90 [] == none && nearestRank 90 (List.range 10) == some 8

/-- Forward and outward directions are supplied as unit vectors. -/
def Racing.drift (forward outward : Rat × Rat) (speed : Rat) : Rat × Rat :=
  let lateral := max speed (-speed) * (38/100)
  (forward.1 * speed + outward.1 * lateral, forward.2 * speed + outward.2 * lateral)
#guard Racing.drift (1,0) (0,1) (-10) == (-10,19/5)
#guard Racing.drift (0,1) (-1,0) 10 == (-19/5,10)

namespace Rhythm
inductive Practice where
  | play (phrase attempt : Nat)
  | previousResult
  deriving DecidableEq
def practiceStep (phrase attempt : Nat) (success hasNext : Bool) : Practice :=
  if !success && attempt < 3 then .play phrase (attempt+1)
  else if hasNext then .play (phrase+1) 1 else .previousResult
#guard practiceStep 1 2 false true == .play 1 3
#guard practiceStep 1 3 false true == .play 2 1
#guard practiceStep 1 1 true true == .play 2 1
#guard practiceStep 2 3 false false == .previousResult
end Rhythm

def Strategy.flagSeconds (team : Nat) (xs : List (Nat × List (Option Nat))) :=
  countTime (xs.map fun (duration, owners) => (duration, owners.count (some team)))
#guard Strategy.flagSeconds 1 [(3,[some 1,none,some 1]),(4,[some 2,some 1])] == 10

namespace Freight
inductive Category where
  | vehicle | facility | route
  deriving DecidableEq
def allocate := issueSerial (α := Category)
#guard
  let (_,s) := allocate (fun _ => 0) .facility
  let (v,t) := allocate s .vehicle
  v == 1 && (allocate t .facility).1 == 2
end Freight

def School.witness (direct onScreen portrait : Bool) :=
  !direct && (onScreen || portrait)
#guard !School.witness true true true && School.witness false false true
#guard !School.witness false false false && School.witness false true false

def Sport.chargeEvents (prev now : Nat) :=
  (Crossing.exceed.fires 180 prev now, Crossing.reach.fires 1250 prev now)
#guard Sport.chargeEvents 179 180 == (false,false)
#guard Sport.chargeEvents 180 181 == (true,false)
#guard Sport.chargeEvents 1249 1250 == (false,true)
#guard Sport.chargeEvents 1250 1251 == (false,false)
#guard Sport.chargeEvents 100 1300 == (true,true)

namespace Aquarium
def checkpoint (phase : Phase) (anchor : String) (saved : List String) :=
  match act phase .commit [] with
  | some .complete => (Phase.complete, saved.insert anchor)
  | _ => (phase,saved)
#guard checkpoint .active "a" [] == (.active,[])
#guard checkpoint .resolving "a" [] == (.complete,["a"])
#guard checkpoint .complete "a" ["a"] == (.complete,["a"])
end Aquarium

def Slime.fixedLoss {Loss : Type} (snapshot : Option Loss) (loss : Loss) :=
  latch snapshot loss
#guard Slime.fixedLoss (some (Slime.fixedLoss none 25)) 80 == 25

end Evaluation
