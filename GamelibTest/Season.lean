import Gamelib.Simulation.Season
import Gamelib.Logic.RankRewards

open Gamelib
namespace SeasonTest

def race : Season := ⟨⟨10,20,by decide⟩,3⟩
abbrev Entry := Timed Nat (Nat × Timed Nat Nat)
def verify (_ : Nat) (x : Timed Nat Nat) := if x.event = 0 then none else some x

def log : List Entry :=
  [⟨22,1,⟨19,100⟩⟩,⟨12,2,⟨10,12⟩⟩,⟨11,1,⟨12,20⟩⟩,⟨20,1,⟨19,18⟩⟩,
   ⟨10,3,⟨9,50⟩⟩,⟨12,2,⟨11,90⟩⟩,⟨21,3,⟨20,40⟩⟩,⟨23,4,⟨19,60⟩⟩,
   ⟨22,3,⟨19,0⟩⟩,⟨22,3,⟨19,18⟩⟩]

#guard race.accepted verify 11 log == []
#guard race.accepted verify 12 log == [(2,12)]
#guard race.accepted verify 20 log == [(2,12),(1,18)]
#guard race.settle verify 22 log == none
#guard race.settle verify 23 log == some [(2,12),(1,18),(3,18)]
#guard race.settle verify 200 (log ++ [⟨23,5,⟨19,888⟩⟩]) == race.settle verify 23 log
#guard ({race with grace := 0}).settle verify 20 log == some [(2,12)]
#guard race.settle verify 23 [] == some []
#guard (race.settle verify 23 log).map (fun scores =>
  (Leaderboard.higher.index scores).rewardBudget [⟨"winner",1,some 2,10⟩] id) == some 20

-- Scan ticks in order and use original log order within each tick.
def reference (s : Season) (now : Nat) (xs : List Entry) :=
  (List.range (now+1)).foldl (fun acc tick =>
    xs.foldl (fun out e =>
      let (k,v) := e.event
      if e.atTime == tick && tick < s.play.stop + s.grace &&
        s.play.start ≤ v.atTime && v.atTime < s.play.stop && v.atTime ≤ tick &&
        v.event != 0 && !(out.any (fun p => p.1 == k)) then
        out ++ [(k,v.event)]
      else out) acc) ([] : List (Nat × Nat))

def entries : List Entry :=
  [⟨0,0,⟨0,1⟩⟩,⟨1,0,⟨1,2⟩⟩,⟨2,1,⟨1,3⟩⟩,⟨2,1,⟨2,4⟩⟩,⟨2,0,⟨2,0⟩⟩,
   ⟨1,0,⟨2,6⟩⟩,⟨3,0,⟨2,7⟩⟩,⟨3,1,⟨3,8⟩⟩,⟨4,1,⟨2,9⟩⟩]

def check (xs : List Entry) : Nat → Bool
  | 0 => [0,1,2].all fun grace =>
    let s : Season := ⟨⟨1,3,by decide⟩,grace⟩
    (List.range 6).all fun now => s.accepted verify now xs == reference s now xs
  | n+1 => entries.all fun x => check (x :: xs) n

#guard check [] 3

def opened := race.beginLedger verify
def first := opened.ingest 12 [(2,⟨10,12⟩),(1,⟨13,20⟩)]
def sameTick := first.1.ingest 12 [(1,⟨11,20⟩),(2,⟨11,90⟩)]
def closed := sameTick.1.ingest 23 [(3,⟨19,80⟩)]

#guard (opened.advance 14).clock == 14
#guard ((opened.advance 14).ingest 13 [(3,⟨12,9⟩)]).2 matches .error .backdated
#guard (sameTick.1.advance 23).settlement == closed.1.settlement
#guard first.2.toOption == some [.accepted 2 12,.rejected 1]
#guard sameTick.2.toOption == some [.accepted 1 20,.replayed 2 12]
#guard sameTick.1.settlement == none
#guard (sameTick.1.ingest 11 [(3,⟨10,80⟩)]).2 matches .error .backdated
#guard (sameTick.1.ingest 11 []).1.clock == 12
#guard closed.2 matches .error .closed
#guard closed.1.settlement == some [(2,12),(1,20)]
#guard (closed.1.ingest 11 [(3,⟨10,80⟩)]).2 matches .error .closed
#guard (closed.1.ingest 99 []).1.clock == 23
#guard (opened.ingest 23 []).1.settlement == some []

def short : Season := ⟨⟨1,3,by decide⟩,1⟩

-- Keep a raw reference log alongside the incremental worker.
def agrees (xs : List Entry) : Bool := Id.run do
  let mut state := short.beginLedger verify
  let mut history : List Entry := []
  let mut clock := 0
  for e in xs do
    state := (state.ingest e.atTime [e.event]).1
    if clock < 4 && clock ≤ e.atTime then
      clock := e.atTime
      if clock < 4 then history := history ++ [e]
    let expected := reference short clock history
    if state.clock != clock || state.results != expected ||
        state.settlement != (if clock ≥ 4 then some expected else none) then return false
    for k in [0,1] do
      if state.book.lookup k != (expected.lookup k) then return false
  return (state.ingest 4 []).1.settlement == some (reference short 4 history)

def checkLive (xs : List Entry) : Nat → Bool
  | 0 => agrees xs
  | n+1 => entries.all fun x => checkLive (x :: xs) n

#guard checkLive [] 4

end SeasonTest
