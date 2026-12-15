import Gamelib.Verification.SignalRoute

namespace GamelibTest.SignalRoute
open Gamelib

private def machine : System Nat Nat Nat where
  initial := 0
  step s a := match s,a with
    | 0,0 => some ⟨1,[]⟩
    | 1,1 => some ⟨2,[4,5]⟩
    | 1,2 => some ⟨2,[4]⟩
    | 2,3 => some ⟨2,[5]⟩
    | 2,4 => some ⟨3,[]⟩
    | 3,5 => some ⟨0,[]⟩
    | _,_ => none

private def inputs := List.range 6
private def done (s : Nat) := s == 3

#guard machine.signalRoute [4,5] inputs 3 done == .found [0,1,4]
#guard machine.signalRoute [4,5] inputs 2 done == .cutoff
#guard machine.signalRoute [4,5] [0,2,3,4] 4 done == .found [0,2,3,4]
#guard machine.signalRoute [4,5,5] inputs 4 done == .found [0,1,3,4]
#guard machine.signalRoute [5,4] inputs 8 done == .unreachable
#guard machine.signalRoute [4] [0,1,4] 8 done == .unreachable
#guard machine.signalRoute [4,5,4,5] inputs 7 done == .found [0,1,4,5,0,1,4]
#guard machine.signalRoute [] inputs 0 (· == 0) == .found []
#guard machine.signalRoute [] inputs 1 (· == 1) == .found [0]
#guard machine.signalRoute [] inputs 8 done == .unreachable

#guard machine.diagnoseSignals [4,5] inputs 3 done == .matched [0,1,4]
#guard machine.diagnoseSignals [4,5] inputs 2 done == .cutoff 2 [0,1]
#guard machine.diagnoseSignals [4,5] inputs 0 done == .cutoff 0 []
#guard machine.diagnoseSignals [4,5,9] inputs 10 done == .blocked 2 [0,1]
#guard machine.diagnoseSignals [4,5] inputs 10 (· == 7) == .wrongState [0,1]
#guard machine.diagnoseSignals [] inputs 10 done == .wrongState []
#guard machine.diagnoseSignals [4] [0,1,4] 10 done == .blocked 0 []
#guard machine.diagnoseSignals [4,5,4] inputs 10 done == .matched [0,1,4,5,0,2,4]
#guard machine.signalPrefix [4,5,5,5] inputs 2 == .throughLimit 2 [0,1]
#guard machine.signalPrefix [4,9] inputs 10 == .exact 1 [0,2]

-- Compare cursor search with all traces through four inputs.
private def compare : Bool := Id.run do
  let mut paths := [[]]
  let mut allPaths := paths
  for _ in [:4] do
    paths := paths.flatMap fun xs => inputs.map fun a => xs ++ [a]
    allPaths := allPaths ++ paths
  let outcomes := allPaths.filterMap fun xs =>
    (machine.replay xs).map fun out => (xs,out.state,out.signals)
  for goal in [:4] do
    for events in [[],[4],[5],[4,5],[5,4],[4,5,5],[4,4],[4,5,5,5]] do
      let candidates := outcomes.filter fun row => row.2.2.isPrefixOf events
      let count := candidates.foldl (fun n row => max n row.2.2.length) 0
      let some best := candidates.find? (fun row => row.2.2.length == count) | return false
      let hit := outcomes.find? fun row => row.2 == (goal,events)
      -- A new reachable state or prefix one step beyond the limit
      -- distinguishes incomplete exploration from a closed search.
      let openFrontier := candidates.any fun row => inputs.any fun a =>
        match machine.step row.2.1 a with
        | none => false
        | some c =>
          let emitted := row.2.2 ++ c.signals
          emitted.isPrefixOf events && !candidates.any (fun r => r.2 == (c.state,emitted))
      match machine.diagnoseSignals events inputs 4 (· == goal),hit with
      | .matched xs,some (ys,_,_) => if xs != ys then return false
      | .cutoff n xs,none =>
        if !openFrontier || n != count || xs.length != best.1.length then return false
        if !(outcomes.any fun row => row.1 == xs && row.2.2 == events.take n) then return false
      | .blocked n xs,none =>
        if openFrontier || n ≥ events.length || n != count || xs.length != best.1.length then
          return false
        if !(outcomes.any fun row => row.1 == xs && row.2.2 == events.take n) then return false
      | .wrongState xs,none =>
        if openFrontier || count != events.length || xs.length != best.1.length then return false
        if !(outcomes.any fun row => row.1 == xs && row.2.2 == events) then return false
      | _,_ => return false
      match machine.signalRoute events inputs 4 (· == goal),hit with
      | .found xs,some (ys,_,_) => if xs != ys then return false
      | .cutoff,none => if !openFrontier then return false
      | .unreachable,none => if openFrontier then return false
      | _,_ => return false
  return true

#guard compare

private def effects (n : Nat) : List String :=
  if n == 4 then [] else ["tone","echo"]
private def audio := machine.mapSignals effects

#guard (audio.replay [0,1,3]).map Change.signals == some ["tone","echo","tone","echo"]
#guard (audio.replay [0,2]).map (fun out => (out.state,out.signals)) == some (2,[])
#guard (audio.replay [0,2,0]).isNone
#guard audio.signalRoute [] inputs 3 done == .found [0,2,4]
#guard audio.signalRoute ["tone","echo"] inputs 4 done == .found [0,1,4]
#guard audio.diagnoseSignals ["tone"] inputs 8 done == .blocked 0 []
#guard ((audio.mapSignals fun e => [e.length]).replay [0,1]).map Change.signals == some [4,4]

end GamelibTest.SignalRoute
