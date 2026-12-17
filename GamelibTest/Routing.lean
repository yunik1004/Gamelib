import Gamelib.Time.Routing.Search

open Gamelib
namespace RoutingTest

abbrev Cue := Booking Unit Nat

def long : Cue := ⟨(),0,⟨0,4,by decide⟩⟩
def early : Cue := ⟨(),1,⟨0,2,by decide⟩⟩
def late : Cue := ⟨(),2,⟨2,4,by decide⟩⟩
def extra : Cue := ⟨(),3,⟨4,5,by decide⟩⟩

def allowed (b : Cue) :=
  match b.task with
  | 1 => [false]
  | 2 => [true]
  | _ => [false,false,true]

def routes (xs : List Cue) :=
  (Booking.routeChannels allowed xs).map (·.map Prod.snd)

#guard routes [] == some []
#guard routes [long,early] == some [true,false]
#guard routes [early,late] == some [false,true]
#guard routes [long,long] == some [false,true]
#guard routes [long,long,long] == none
#guard routes [long,early,late] == none
#guard routes [long,late] == some [false,true]
#guard (Booking.channelConflict allowed [extra,long,early,late]).map (·.map Booking.task) ==
  some [0,1,2]
#guard (Booking.channelConflict allowed [long,early]).isNone
#guard (Booking.channelConflict (fun _ => ([] : List Bool)) [early,extra]).map
  (·.map Booking.task) == some [3]

#guard Booking.channelOptions allowed [long,early] 0 == some [true]
#guard Booking.channelOptions allowed [long,early,late] 0 == some []
#guard Booking.channelOptions allowed [long,long] 1 == some [false,true]
#guard Booking.channelOptions allowed [long] 1 == none
#guard (Booking.routeOn allowed [long,long] 0 true).map (·.map Prod.snd) == some [true,false]
#guard (Booking.routeOn allowed [long,early] 0 false).isNone
#guard (Booking.routeOn allowed [] 0 true).isNone

private def unrestricted (_ : Cue) := [false,true]

#guard Booking.channelOptionsWith unrestricted [long,long] [(1,true)] 0 == some [false]
#guard Booking.channelOptionsWith unrestricted [long,long] [(1,true),(1,true)] 0 == some [false]
#guard Booking.channelOptionsWith unrestricted [long,long] [(0,false),(1,false)] 0 == some []
#guard Booking.channelOptionsWith unrestricted [long,long] [(2,false)] 0 == some []
#guard Booking.channelOptionsWith unrestricted [long,long] [(2,false)] 2 == none
#guard Booking.channelOptionsWith (fun _ => [true,true,false]) [early,late] [(1,true)] 0 ==
  some [true,false]

#guard match Booking.routePinned unrestricted [long,long,extra] [(2,true),(0,true),(1,true)] with
  | .conflict pins => pins == [(0,true),(1,true)]
  | _ => false
#guard match Booking.routePinned allowed [long,early,late] [(7,true)] with
  | .invalidRow p => p == (7,true)
  | _ => false
#guard match Booking.routePinned allowed [long,early,late] [(0,false)] with
  | .impossible => true
  | _ => false
#guard match Booking.routePinned allowed [long,early] [(0,true),(0,true)] with
  | .assigned ps => ps.map Prod.snd == [true,false]
  | _ => false
#guard match Booking.routePinned allowed [long] [(0,true),(0,false)] with
  | .conflict pins => pins == [(0,true),(0,false)]
  | _ => false

private def weight (p : Nat × Bool) := if p.1 == 0 then 5 else 3

-- Keep the adjacent short clips on their preferred channel by moving the long one.
private def clips := [long,early,late,extra]
private def prefs := [(0,true),(1,true),(2,true)]
#guard match Booking.routePreferred unrestricted weight clips [(3,true)] prefs with
  | .assigned ps misses total =>
    ps.map Prod.snd == [false,true,true,true] && misses == [(0,true)] && total == 5
  | _ => false
#guard (Booking.routeWithin unrestricted weight clips [(3,true)] prefs 4).isNone
#guard (Booking.routeWithin unrestricted weight clips [(3,true)] prefs 5).map Prod.snd == some 5
#guard (Booking.routeWithin unrestricted weight clips [(0,true)] prefs 6).map Prod.snd == some 6
#guard (Booking.routeWithin unrestricted weight clips [(0,true)] prefs 5).isNone
#guard (Booking.routeWithin unrestricted weight clips [] [(4,false)] 100).isNone
#guard (Booking.routeWithin unrestricted weight [] [] [] 0).map Prod.snd == some 0
#guard match Booking.routePreferred allowed weight [long,long] [(0,true)] [(1,true),(1,true)] with
  | .assigned ps misses total =>
    ps.map Prod.snd == [true,false] && misses == [(1,true),(1,true)] && total == 6
  | _ => false
#guard match Booking.routePreferred allowed weight [early] [(0,true)] [] with
  | .impossible => true
  | _ => false
#guard match Booking.routePreferred allowed weight [early] [(0,true)] [(2,false)] with
  | .invalidRow p => p == (2,false)
  | _ => false

-- Each pair of requests is feasible, but together they leave three slots
-- competing for two distinct colors.
private def colors := List.replicate 3 [0,1,2]
private def restrictColor (i : Nat) : Assignment.Restriction Nat := ⟨i,(· < 2)⟩
#guard Assignment.diagnose (· != ·) restrictColor colors [0,1,2] == .conflict [0,1,2]
#guard Assignment.solveWith (· != ·) restrictColor colors [0,2] == some [0,2,1]
#guard Assignment.diagnose (· != ·) restrictColor colors [3,4] == .invalidRow 3
#guard Assignment.diagnose (· != ·) restrictColor [] [] == .assigned []
#guard Assignment.diagnose (· != ·) restrictColor [[]] [] == .impossible

-- A directed constraint applies from earlier rows to later rows.
#guard Assignment.solve (fun i j : Nat => i < j) [[2,0],[1,2],[2]] == some [0,1,2]
#guard Assignment.solve (fun i j : Nat => i < j) [[0],[],[2]] == none
#guard Assignment.solve (fun i j : Nat => i < j) [] == some []

#guard Assignment.classifyBy (fun i j : Nat => i < j) id [] == .unique []
#guard Assignment.classifyBy (fun i j : Nat => i < j) id [[2,1],[2,3]] ==
  .multiple [2,3] [1,2]
#guard Assignment.classifyBy (fun i j : Nat => i < j) id [[1,1],[2]] == .unique [1,2]
#guard Assignment.classifyBy (fun i j : Nat => i < j) id [[3],[2]] == .impossible
#guard Assignment.classifyBy (fun _ _ : Nat => true) (· % 2) [[1,3],[2,4]] == .unique [1,2]
#guard Assignment.support (fun i j : Nat => i < j) (· % 2) [[1,3],[2,4,5]] 1 == [0,1]

private def eligible (mask : Nat) (b : Cue) :=
  [false,true].filter fun c => mask.testBit (2*b.task+c.toNat)

private def assignments (mask : Nat) (xs : List Cue) :=
  (List.range 16).filter fun bits =>
    let channel := fun b : Cue => bits.testBit b.task
    xs.all (fun b => (eligible mask b).contains (channel b)) &&
    (List.range 5).all fun t =>
      [false,true].all fun c =>
        (xs.countP fun b => channel b == c && b.slot.start ≤ t && t < b.slot.stop) ≤ 1

private def brute (mask : Nat) (xs : List Cue) := !(assignments mask xs).isEmpty

-- The four task IDs index independent bits. Compare every projected choice
-- and the number of distinct routings with the complete truth table.
private def alternatives (xs : List Cue) (mask : Nat) : Bool :=
  let solutions := (assignments mask xs).map fun bits => xs.map fun b => bits.testBit b.task
  let legal := eligible mask
  let kind := match Booking.classifyChannels legal xs with
    | .impossible => solutions.isEmpty
    | .unique ps => solutions == [ps.map Prod.snd]
    | .multiple ps qs => ps.map Prod.snd != qs.map Prod.snd &&
        solutions.contains (ps.map Prod.snd) && solutions.contains (qs.map Prod.snd)
  kind && (List.range xs.length).all fun i =>
    let possible := [false,true].filter fun c => solutions.any fun sol => sol[i]? == some c
    Booking.channelOptions legal xs i == some possible &&
      [false,true].all fun c =>
        match Booking.routeOn legal xs i c with
        | none => !possible.contains c
        | some ps => solutions.contains (ps.map Prod.snd) && (ps.map Prod.snd)[i]? == some c

private def checkPins (xs : List Cue) (mask : Nat) : Bool :=
  let solutions := (assignments mask xs).map fun bits => xs.map fun b => bits.testBit b.task
  let works := fun (pins : List (Nat × Bool)) (cs : List Bool) =>
    pins.all fun p => cs[p.1]? == some p.2
  (List.range 16).all fun bits =>
    let pins := (List.range 4).map fun i => (i,bits.testBit i)
    match Booking.routePinned (eligible mask) xs pins with
    | .impossible => solutions.isEmpty
    | .invalidRow _ => false
    | .assigned ps => solutions.contains (ps.map Prod.snd) && works pins (ps.map Prod.snd)
    | .conflict core =>
      !core.isEmpty && core.all pins.contains && !(solutions.any (works core)) &&
      core.all fun p => solutions.any (works (core.erase p))

-- Pin the last occurrence and compare every preferred channel pattern on
-- the first three against every legal routing. Vary the inclusive budget too.
private def checkCosts (xs : List Cue) (mask : Nat) : Bool :=
  let solutions := (assignments mask xs).map fun bits => xs.map fun b => bits.testBit b.task
  (List.range 16).all fun bits =>
    let fixed := [(3,bits.testBit 3)]
    let wanted := (List.range 3).map fun i => (i,bits.testBit i)
    let valid := solutions.filter fun cs => cs[3]? == some (bits.testBit 3)
    let misses := fun (cs : List Bool) => wanted.filter fun p => cs[p.1]? != some p.2
    let price := fun cs => ((misses cs).map weight).sum
    let best := fun cs n => valid.contains cs && n == price cs && valid.all fun vs => n ≤ price vs
    let budget := bits % 12
    let bounded := match Booking.routeWithin (eligible mask) weight xs fixed wanted budget with
      | none => valid.all fun cs => price cs > budget
      | some (ps,n) => n ≤ budget && best (ps.map Prod.snd) n
    bounded && match Booking.routePreferred (eligible mask) weight xs fixed wanted with
      | .invalidRow _ => false
      | .impossible => valid.isEmpty
      | .assigned ps lost n => best (ps.map Prod.snd) n && lost == misses (ps.map Prod.snd)

private def agrees (result : Except (List Cue) (List (Cue × Bool)))
    (answer : Option (List (Cue × Bool))) (conflict : Option (List Cue)) :=
  let key := fun b : Cue => (b.task,b.slot.start,b.slot.stop)
  let entry := fun e : Cue × Bool => (key e.1,e.2)
  match result with
  | .ok pairs => conflict.isNone && answer.map (List.map entry) == some (pairs.map entry)
  | .error core => answer.isNone && conflict.map (List.map key) == some (core.map key)

#guard Booking.routeChannelsOrConflict allowed [] matches .ok []
#guard Booking.routeChannelsOrConflict allowed [long,long,long] matches .error [_,_,_]
#guard Booking.routeStableOrConflict unrestricted Booking.task [long,long] matches .error [_,_]
#guard (Booking.channelChoices allowed long).map Prod.snd == [false,true]

private def check (xs : List Cue) (mask : Nat) : Bool :=
  let answer := Booking.routeChannels (eligible mask) xs
  agrees (Assignment.solveOrConflict Booking.coexist (Booking.channelChoices (eligible mask)) xs)
    answer (Booking.channelConflict (eligible mask) xs) &&
  agrees (Booking.routeChannelsOrConflict (eligible mask) xs) answer
    (Booking.channelConflict (eligible mask) xs) &&
  checkPins xs mask && checkCosts xs mask && alternatives xs mask && answer.isSome == brute mask xs &&
  match Booking.channelConflict (eligible mask) xs with
  | none => answer.isSome
  | some core =>
    answer.isNone && !brute mask core &&
    core.all fun x => brute mask (core.filter (·.task != x.task))

#guard (List.range 256).all (check [extra,long,early,late])
#guard (List.range 256).all (check [early,late,long,extra])
#guard (List.range 256).all (check [long,early,late,{extra with slot := ⟨1,3,by decide⟩}])
-- An impossible suffix should not branch on the 64 independent choices.
private def earlier : List Cue := (List.range 64).map fun i =>
  ⟨(),i+4,⟨5+i,6+i,by omega⟩⟩
#guard routes (earlier ++ [long,early,late]) == none

-- Chronological inputs can stop at touching endpoints. Unsorted inputs
-- must still inspect later occurrences with an earlier start.
private def sparse (n : Nat) :=
  let xs : List Cue := (List.range n).map fun i => ⟨(),i,⟨i,i+1,by omega⟩⟩
  let slots := List.replicate n false
  let legal := fun _ : Cue => [false,false,true]
  (Booking.auditRouting legal xs slots).ok &&
    (Booking.routeChannels legal xs).map (List.map Prod.snd) == some slots &&
    (Booking.routeChannelsOrConflict legal xs).toOption.map (List.map Prod.snd) == some slots &&
    (Booking.channelConflict legal xs).isNone

#guard sparse 50000
#guard (Booking.auditRouting unrestricted [early,extra,early] [false,false,false]).overlaps ==
  [(0,2)]
#guard (Booking.auditRouting unrestricted [early,early,late,late] [false,false,false,false]).overlaps ==
  [(0,1),(2,3)]
#guard (Booking.routeStable allowed (fun _ => ()) [early,late]).isNone
#guard routes [early,late] == some [false,true]

end RoutingTest
