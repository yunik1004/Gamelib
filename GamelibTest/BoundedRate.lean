import Gamelib.Time.BoundedRate
import Gamelib.Time.TimedModifier.Compilation

namespace GamelibTest.BoundedRate
open Gamelib Gamelib.TimedEffect

private def stamina : Tuning := ⟨"stamina","points",0,8,10⟩
private def initial := stamina.initialLevel (by decide)

private def shifts : List (TimedEffect Unit (List Modifier)) :=
  [⟨(),{ start := 0, stop := 5 },[.set 3]⟩,
   ⟨(),{ start := 5, stop := 10 },[.set (-4)]⟩]
private def plan := compile (fun _ => .stack) shifts

#guard (balance plan (1/3) initial 0 0).val == 8
#guard (balance plan (1/3) initial 0 5).val == 10
#guard (balance plan (1/3) initial 0 6).val == 6
#guard (balance plan (1/3) initial 0 10).val == 0
#guard (balance plan (1/3) initial 0 11).val == 1/3
#guard (balance plan (1/3) initial 0 (10^20)).val == 10
#guard (balance plan 0 initial 5 1).val == 4
#guard !(Tuning.mk "bad" "points" 0 11 10).valid

#guard timeToLevel? plan (1/3) initial 0 (.atLeast 10) == some 1
#guard timeToLevel? plan (1/3) initial 0 (.atMost 0) == some 8
#guard timeToLevel? plan (1/3) initial 0 (.atMost 6) == some 6
#guard timeToLevel? plan (1/3) initial 5 (.atMost 0) == some 2
#guard timeToLevel? plan (1/3) initial 5 (.atLeast 10) == some 35
#guard timeToLevel? plan 0 initial 5 (.atLeast 10) == none
#guard timeToLevel? plan 1 initial 0 (.atLeast 11) == none
#guard timeToLevel? plan (-1) initial 0 (.atMost (-1)) == none
#guard timeToLevel? plan (-1) initial 0 (.atMost 8) == some 0
#guard timeToLevel? plan (1 / 10^18) initial 10 (.atLeast 10) == some (2 * 10^18)

private def fixed : Tuning := ⟨"fixed","points",1/2,1/2,1/2⟩
#guard (balance plan (-7) (fixed.initialLevel (by decide +kernel)) 2 100).val == 1/2

private def row : Tuning := ⟨"charge","points",-3/2,1/4,5/2⟩

-- Compare all subintervals of each five-tick calendar against explicit clipping.
private def compare (i : Nat) : Bool :=
  let rates : List Rat := (List.range 5).map fun t =>
    match (i / 3^t) % 3 with
    | 0 => -3/2
    | 1 => 0
    | _ => 5/3
  let tasks : List (Booking Bool Rat) := rates.zipIdx.map fun (r,t) =>
    ⟨true,r,⟨t,t+1,by omega⟩⟩
  let calendar := ⟨false,100,{start := 0, stop := 5}⟩ :: tasks.reverse
  let charge := row.initialLevel (by decide +kernel)
  (List.range 6).all fun start =>
    let ds := List.range (6-start)
    let ref := fun d => ((rates.drop start).take d).foldl
        (fun v r => max (-3/2) (min (5/2) (v+r))) (1/4 : Rat)
    let qs : List Tuning.Threshold := [.atLeast (5/2),.atMost (-3/2),.atLeast 1,.atMost 0]
    (ds.all fun d => (charge.evolve true calendar List.sum start d).val == ref d) &&
      (qs.all fun q =>
        charge.firstLevel? true calendar List.sum start q == ds.find? (fun d => q.met (ref d)))

#guard (List.range 243).all compare

end GamelibTest.BoundedRate
