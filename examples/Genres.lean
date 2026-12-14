import Gamelib
open Gamelib

namespace Genres.Rhythm
-- One signal at beat one, 120 BPM. Input times are relative to audio onset.
inductive Grade where
  | hit | early | late | miss
  deriving DecidableEq, Repr

structure Signal where
  rest : Bool
  released : Bool
  firstDownMs : Option Nat

def grading : Decision Signal Grade := [
  onValue "held" (fun s => !s.released) .miss,
  onValue "SIG_REST_HIT" (fun s => s.rest && s.firstDownMs.all (· > 625)) .hit,
  onValue "SIG_REST_MISS" (fun s => s.rest) .miss,
  onValue "SIG_ACTION_EARLY" (fun s => s.firstDownMs.any (· < 375)) .early,
  onValue "SIG_ACTION_LATE" (fun s => s.firstDownMs.any (· > 625)) .late,
  onValue "SIG_ACTION_HIT" (fun s => s.firstDownMs.isSome) .hit,
  onValue "SIG_ACTION_MISS" (fun s => s.firstDownMs.isNone) .miss]

#guard grading.run ⟨false,true,some 374⟩ == some .early
#guard grading.run ⟨false,true,some 375⟩ == some .hit
#guard grading.run ⟨false,true,some 625⟩ == some .hit
#guard grading.run ⟨false,true,some 626⟩ == some .late
#guard grading.run ⟨true,true,some 625⟩ == some .miss
#guard grading.run ⟨true,true,none⟩ == some .hit
#guard grading.run ⟨false,false,some 500⟩ == some .miss
end Genres.Rhythm

namespace Genres.Sport
-- A single player facing one incoming throw. The host supplies contact geometry.
structure Contact where
  armedAt : Nat
  contactAt : Nat
  inRangeAtPress : Bool
  inCatchArc : Bool
  grounded : Bool

def catchRules : Inspection Contact := [
  ⟨"mj_catch_early", fun c => c.inRangeAtPress⟩,
  ⟨"mj_catch_arc", fun c => c.inCatchArc && !c.grounded⟩,
  ⟨"mp_catch_arm_time", fun c => c.armedAt ≤ c.contactAt && c.contactAt ≤ c.armedAt + 140⟩]

structure Team where
  possession : Bool := false
  catches : Nat := 0
  queue : List Nat := []
  returning : Option (Nat × Nat) := none

inductive Event where
  | caught | revive (player : Nat)
  deriving DecidableEq, Repr

def catchFlow : Workflow Team Contact Event := [
  Route.batch "mj_catch" (fun t _ => !t.possession && t.returning.isNone) (fun _ c => [
    .require (fun _ => (catchRules.errors c).isEmpty),
    .update (fun s => { s with possession := true, catches := s.catches+1 }),
    .emit .caught,
    .applyChange (fun s => match s.queue with
      | [] => ⟨s,[]⟩
      | p :: rest => ⟨{ s with queue := rest, returning := some (p,c.contactAt+780) },[.revive p]⟩)])]

def team : Team := { queue := [7,2] }
def edge : Contact := ⟨100,240,true,true,false⟩
#guard (catchFlow.step team edge).any fun out =>
  out.signals == [.caught,.revive 7] && out.state.queue == [2] &&
  out.state.returning == some (7,1020) && out.state.possession
#guard (catchFlow.step {} edge).any (·.signals == [.caught])
#guard (catchFlow.step team { edge with contactAt := 241 }).isNone
#guard (catchFlow.step team { edge with grounded := true }).isNone
#guard catchRules.errors { edge with inRangeAtPress := false } == ["mj_catch_early"]
end Genres.Sport

namespace Genres.Freight
structure Offer where
  id : String
  cost : Nat
  arrival : Nat
  stops : Nat
  capacity : Nat
  openRoad : Bool := true

def eligible (load deadline : Nat) : Inspection Offer := [
  ⟨"road", fun r => r.openRoad⟩,
  ⟨"capacity", fun r => r.capacity ≥ load⟩,
  ⟨"LG-DEADLINE", fun r => r.arrival ≤ deadline⟩]

def prefer : Offer → Offer → Bool :=
  preferBy [ascending Offer.cost, ascending Offer.arrival,
            ascending Offer.stops, ascending Offer.id]

def assign (load deadline : Nat) (offers : List Offer) : Option String :=
  let valid := offers.filter fun o => ((eligible load deadline).errors o).isEmpty
  (valid.mergeSort prefer).head?.map Offer.id

def route : Offer := ⟨"B",3,20,1,4,true⟩
#guard assign 4 20 [route,{route with cost := 1, arrival := 21, id := "X"}] == some "B"
#guard assign 4 20 [route,{route with id := "A"}] == some "A"
#guard assign 4 20 [route,{route with stops := 0, id := "Z"}] == some "Z"
#guard assign 4 20 [route,{route with arrival := 19, id := "Z"}] == some "Z"
#guard assign 4 20 [route,{route with cost := 1, stops := 2, id := "Z"}] == some "Z"
#guard assign 5 20 [route] == none
#guard assign 4 19 [route] == none
#guard assign 4 20 [{route with openRoad := false}] == none
end Genres.Freight

namespace Genres.Strategy
-- Minimum ownership over the interval captures interruptions between frames.
structure Tick where
  seconds : Nat
  minimum : Nat
  current : Nat
structure MatchState where
  elapsed : Nat := 0
  held : Nat := 0
  won : Bool := false
inductive Event where
  | reset | victory
  deriving DecidableEq, Repr

def flags : Workflow MatchState Tick Event := [
  Route.batch "M_FLAG_UPDATE" (fun s _ => !s.won && s.elapsed < 2100) (fun s t => [
    .require (fun _ => t.minimum ≤ t.current && s.elapsed+t.seconds ≤ 2100),
    .update (fun prev => { prev with elapsed := prev.elapsed+t.seconds }),
    .applyChange (fun next =>
      ⟨{ next with held := continuousHold 4 next.held t.minimum t.seconds },
        if t.minimum < 4 then [.reset] else []⟩),
    .applyChange (fun next => if next.elapsed ≥ 1500 && next.held ≥ 300 && t.current ≥ 4
      then ⟨{ next with won := true },[.victory]⟩ else ⟨next,[]⟩)])]

def finalFrame : MatchState := ⟨1499,299,false⟩
#guard (flags.step finalFrame ⟨1,4,4⟩).any (·.signals == [.victory])
#guard (flags.step finalFrame ⟨1,3,4⟩).any (·.signals == [.reset])
#guard (flags.step {} ⟨300,4,4⟩).any (fun c => !c.state.won)
#guard (flags.step finalFrame ⟨1,4,3⟩).isNone
#guard (flags.step { finalFrame with won := true } ⟨1,4,4⟩).isNone
end Genres.Strategy

namespace Genres.Sport
theorem catch_iff (c : Contact) :
    catchRules.errors c = [] ↔
    c.inRangeAtPress ∧ c.inCatchArc ∧ c.grounded = false ∧
      c.armedAt ≤ c.contactAt ∧ c.contactAt ≤ c.armedAt + 140 := by
  rw [Inspection.passed]
  simp [catchRules, and_assoc]
end Genres.Sport

namespace Genres.Freight
theorem eligible_iff (r : Offer) (load deadline : Nat) :
    (eligible load deadline).errors r = [] ↔
      r.openRoad ∧ load ≤ r.capacity ∧ r.arrival ≤ deadline := by
  rw [Inspection.passed]
  simp [eligible]
end Genres.Freight
