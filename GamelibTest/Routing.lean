import Gamelib.Time.Routing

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

private def check (xs : List Cue) (mask : Nat) : Bool :=
  let answer := Booking.routeChannels (eligible mask) xs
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

private def prompts : List Cue :=
  [⟨(),0,Window.mk 0 1⟩,⟨(),1,Window.mk 0 2⟩,⟨(),2,Window.mk 1 3⟩,⟨(),3,Window.mk 2 3⟩]

private def prompt (b : Cue) := b.task % 3
#guard (Booking.routeChannels unrestricted prompts).isSome
#guard (Booking.routeStable unrestricted prompt prompts).isNone
#guard (Booking.stableConflict unrestricted prompt (extra :: prompts)).map List.length == some 4
#guard (Booking.minimumStable prompt prompts 2).isNone
#guard (Booking.minimumStable prompt prompts 4).map Prod.fst == some 3
#guard (Booking.minimumStable prompt [] 0).map Prod.fst == some 0
#guard (Booking.minimumStable prompt [long,long] 4).isNone
#guard (Booking.minimumStable prompt [long,extra] 1).map Prod.fst == some 1

private def stableCheck (code mask : Nat) :=
  let key := fun b : Cue => code / (3^b.task) % 3
  let solutions := (assignments mask prompts).filter fun bits =>
    prompts.all fun a => prompts.all fun b =>
      key a != key b || bits.testBit a.task == bits.testBit b.task
  match Booking.routeStable (eligible mask) key prompts with
  | none => solutions.isEmpty
  | some pairs => solutions.any fun bits =>
      pairs.map Prod.snd == prompts.map (fun b : Cue => bits.testBit b.task)

#guard (List.range 81).all fun code => (List.range 256).all (stableCheck code)

-- Enumerate a slot for each key and check occupancy tick by tick.
private def minCheck (code : Nat) :=
  let key := fun b : Cue => code / (3^b.task) % 3
  let feasible := fun n => (List.range (n^3)).any fun assignment =>
    (List.range 3).all fun t => (List.range n).all fun slot =>
      (prompts.countP fun b => b.slot.active t && assignment / (n^key b) % n == slot) ≤ 1
  (List.range 5).all fun limit =>
    (Booking.minimumStable key prompts limit).map Prod.fst == (List.range (limit+1)).find? feasible

#guard (List.range 81).all minCheck

-- Compare the entire assignment, including the solver's tie-breaking order.
private def compareSearch (code limit : Nat) :=
  let key := fun b : Cue => code / (3^b.task) % 3
  let original := Threshold.findWith?
    (fun n => Booking.routeStable (fun _ => List.range n) key prompts) limit
  let encode := fun answer : Option (Nat × List (Cue × Nat)) =>
    answer.map fun p => (p.1,p.2.map fun q : Cue × Nat => (q.1.task,q.2))
  encode (Booking.minimumStable key prompts limit) == encode original

#guard (List.range 81).all fun code => (List.range 8).all (compareSearch code)
#guard (Booking.minimumStable prompt prompts (10^30)).map Prod.fst == some 3
#guard (Booking.minimumStable prompt [long,long] (10^30)).isNone
#guard (Booking.minimumStable prompt [] (10^30)).map Prod.fst == some 0
#guard (Booking.minimumStable (fun _ : Cue => ()) earlier (10^30)).map Prod.fst == some 1
#guard (Booking.minimumStable (fun _ : Cue => ()) [early,late] (10^30)).map Prod.fst == some 1

private def mixed (mask : Nat) : List (Booking Bool Nat) :=
  (List.range 5).map fun i =>
    let t := mask / (4^i) % 4
    ⟨i%2 == 0,i,⟨t,t+1+i%3,by omega⟩⟩

#guard (List.range (4^5)).all fun mask =>
  let xs := mixed mask
  let counts := (List.range 7).map fun t => xs.countP (·.slot.active t)
  let peak := counts.max?.getD 0
  Booking.routingPeak xs == peak &&
    (Booking.minimumStable Booking.task xs 5).map Prod.fst == some peak &&
    (Booking.minimumStable Booking.task xs peak).map Prod.fst == some peak &&
    (Booking.minimumStable Booking.task xs (peak-1)).isNone

#guard Booking.routingPeak prompts == 2
#guard Booking.routingPeak ([] : List Cue) == 0
#guard (Booking.minimumStable Booking.task earlier (10^30)).map Prod.fst == some 1
private def concurrent := earlier.map fun b => {b with slot := Window.mk 0 1}
#guard (Booking.minimumStable Booking.task concurrent 63).isNone

private def summarize {I : Type} (hit : Nat × List (Booking I Nat × Nat)) :=
  (hit.1,hit.2.map Prod.snd)

private def compareShortage (mask : Nat) :=
  let xs := mixed mask
  let active := fun t => xs.zipIdx.filterMap fun (b,i) =>
    if b.slot.start ≤ t && t < b.slot.stop then some i else none
  let ticks := List.range 7
  let peak := (ticks.map fun t => (active t).length).max?.getD 0
  let first := (ticks.find? fun t => (active t).length == peak).getD 7
  summarize (Booking.routingPeakWitness xs) == (first,active first) &&
    (List.range 6).all fun limit =>
      (Booking.routingShortage? xs limit).map summarize ==
        if limit < peak then some (first,(active first).take (limit+1)) else none

#guard (List.range (4^5)).all compareShortage
#guard summarize (Booking.routingPeakWitness ([] : List Cue)) == (0,[])
#guard (Booking.routingShortage? ([] : List Cue) 0).isNone
#guard (Booking.routingShortage? prompts 2).isNone
#guard (Booking.routingShortage? [long,long,early] 1).map summarize == some (0,[0,1])

-- A shortage occurs at tick 1, but the first peak occurs much later.
private def delayed : List Cue :=
  [⟨(),3,Window.mk (10^30) (10^30+1)⟩,long,⟨(),4,Window.mk 1 (10^30+1)⟩,
   ⟨(),5,Window.mk (10^30) (10^30+2)⟩]
#guard summarize (Booking.routingPeakWitness delayed) == (10^30,[0,2,3])
#guard (Booking.routingShortage? delayed 1).map summarize == some (10^30,[0,2])
#guard (Booking.routingShortage? delayed 0).map summarize == some (10^30,[0])
#guard (Booking.routingShortage? delayed 3).isNone

-- Count occupancy directly and check each channel at every tick.
private def checkNumbered (xs : List (Booking Bool Nat)) :=
  let plan := Booking.routeNumbered xs
  let ticks := List.range 7
  let peak := (ticks.map fun t => xs.countP (·.slot.active t)).max?.getD 0
  let fields := fun b : Booking Bool Nat => (b.owner,b.task,b.slot.start,b.slot.stop)
  plan.map (fun p => fields p.1) == xs.map fields &&
    plan.all (fun p => p.2 < peak) &&
    ticks.all fun t => (List.range peak).all fun c =>
      (plan.countP fun p => p.2 == c && p.1.slot.active t) ≤ 1

private def periods := (List.range 5).flatMap fun a =>
  (List.range 6).filterMap fun b => if h : a < b then some (⟨a,b,h⟩ : Window) else none

#guard periods.all fun x => periods.all fun y => periods.all fun z =>
  checkNumbered [⟨false,1,x⟩,⟨true,1,y⟩,⟨false,1,z⟩]
#guard (List.range 1024).all fun mask => checkNumbered (mixed mask)
#guard checkNumbered []
#guard (Booking.routeNumbered [early,late,extra]).map Prod.snd == [0,0,0]
#guard ((Booking.routeNumbered [long,long,long]).map Prod.snd).eraseDups.length == 3
#guard ((Booking.routeNumbered delayed).map Prod.snd).eraseDups.length == 3
#guard (Booking.routeNumbered concurrent).length == 64

private def namedResult (pool : List String) (xs : List Cue) :=
  match Booking.routePool pool xs with
  | .ok pairs => Sum.inr (pairs.map Prod.snd)
  | .error hit => Sum.inl (summarize hit)

#guard namedResult [] [] == .inr []
#guard namedResult [] [late] == .inl (2,[0])
#guard namedResult ["left","left"] [long,early] == .inl (0,[0,1])
#guard namedResult ["right","right","left"] [early,late] == .inr ["right","right"]
#guard namedResult ["a","b","a"] [long,long,long] == .inl (0,[0,1,2])

private def checkPool (xs : List (Booking Bool Nat)) (pool : List Nat) :=
  let ts := List.range 7
  let active := fun t => xs.filter (·.slot.active t)
  let peak := ((ts.map fun t => (active t).length).max?).getD 0
  let names := pool.eraseDups
  match Booking.routePool pool xs with
  | .ok pairs =>
    let actual := pairs.map fun p : Booking Bool Nat × Nat => (p.1.task,names.idxOf p.2)
    let numbered := (Booking.routeNumbered xs).map fun p : Booking Bool Nat × Nat => (p.1.task,p.2)
    peak ≤ names.length && actual == numbered && pairs.all (fun p => pool.contains p.2) &&
      ts.all fun t => names.all fun c =>
        (pairs.countP fun p : Booking Bool Nat × Nat => p.2 == c && p.1.slot.active t) ≤ 1
  | .error (t,core) =>
    peak > names.length && some t == ts.find? (fun u => (active u).length == peak) &&
      core.map Prod.snd == ((active t).map Booking.task).take (names.length+1)

#guard (List.range 1024).all fun mask =>
  [[],[9],[9,9],[9,2,9],[7,5,5,1],[3,4,2,1],[8,7,6,5,4,3]].all (checkPool (mixed mask))

#guard (Booking.auditRouting unrestricted [] []).ok
#guard !(Booking.auditRouting unrestricted [] [false]).ok
#guard (Booking.auditRouting allowed [early,late] [false,true]).ok
#guard Booking.auditRouting allowed [long,early,late] [true,true] ==
  ⟨3,2,[1],[(0,1)],[]⟩
#guard Booking.auditRouting unrestricted [long,long,long] [false,false,false,true] ==
  ⟨3,4,[],[(0,1),(0,2),(1,2)],[]⟩
#guard Booking.auditStable unrestricted prompt prompts [false,true,false,true] ==
  ⟨4,4,[],[],[(0,3)]⟩
#guard (Booking.auditStable unrestricted (fun _ => ()) [early,late,extra]
  [false,true,false]).moved == [(0,1),(1,2)]
#guard (Booking.auditStable unrestricted (fun _ => ()) [early,late,extra]
  [false,false,false]).ok

-- The four task IDs coincide with their original indices. Check every
-- diagnostic against direct per-tick occupancy, including truncated input.
private def compareReport (mask bits n : Nat) :=
  let legal := eligible mask
  let slot := fun b : Cue => bits.testBit b.task
  let supplied := (List.range n).map bits.testBit
  let prefixRows := prompts.take n
  let invalid := (prefixRows.filter fun b => !(legal b).contains (slot b)).map Booking.task
  let pairs := prefixRows.flatMap fun a =>
    (prefixRows.filter fun b => a.task < b.task).map fun b => (a,b)
  let indices := fun p : Cue × Cue => (p.1.task,p.2.task)
  let overlap := (pairs.filter fun (a,b) => slot a == slot b &&
    (List.range 3).any fun t => a.slot.active t && b.slot.active t).map indices
  let moves := (pairs.filter fun (a,b) =>
    prompt a == prompt b && slot a != slot b).map indices
  let basic := Booking.auditRouting legal prompts supplied
  let stable := Booking.auditStable legal prompt prompts supplied
  basic == ⟨4,n,invalid,overlap,[]⟩ && stable == ⟨4,n,invalid,overlap,moves⟩ &&
    basic.ok == (n == 4 && invalid.isEmpty && overlap.isEmpty) &&
    stable.ok == (basic.ok && moves.isEmpty)

#guard (List.range 256).all fun mask => (List.range 16).all fun bits =>
  (List.range 6).all (compareReport mask bits)

private def draft := [false,true,true,true]
private def sequenceRows : List Cue :=
  [⟨(),0,Window.mk 0 1⟩,⟨(),1,Window.mk 0 2⟩,⟨(),2,Window.mk 2 3⟩,⟨(),3,Window.mk 3 4⟩]

-- The first and last rows share a key. Changing the last one is cheaper.
#guard match Booking.repairStable unrestricted prompt weight sequenceRows [] draft with
  | .assigned ps changes total =>
    ps.map Prod.snd == [false,true,true,false] && changes == [(3,true)] && total == 3
  | _ => false
#guard (Booking.repairStableWithin unrestricted prompt weight sequenceRows [] draft 2).isNone
#guard (Booking.repairStableWithin unrestricted prompt weight sequenceRows [] draft 3).map
  Prod.snd == some 3
#guard match Booking.repairStable unrestricted prompt weight sequenceRows [(3,true)] draft with
  | .assigned ps changes total =>
    ps.map Prod.snd == [true,false,true,true] && changes == [(0,false),(1,true)] && total == 8
  | _ => false
#guard match Booking.repairStable unrestricted prompt weight sequenceRows [(3,true),(0,false)] [] with
  | .impossible => true
  | _ => false
#guard match Booking.repairStable unrestricted prompt weight sequenceRows [] (draft ++ [true]) with
  | .invalidRow p => p == (4,true)
  | _ => false
#guard (Booking.repairStableWithin unrestricted prompt weight sequenceRows [(4,true)] [] 99).isNone
#guard (Booking.repairStableWithin unrestricted prompt weight sequenceRows [] [false] 0).isSome
#guard (Booking.repairStableWithin unrestricted prompt weight [] [] [] 0).isSome

private def checkRepair (mask : Nat) :=
  let legal := eligible mask
  let stable := (assignments mask sequenceRows).filter fun b => b.testBit 0 == b.testBit 3
  (List.range 32).all fun bits =>
    let fixed := [(2,bits.testBit 4)]
    let slots := (List.range 4).map bits.testBit
    let valid := (stable.filter fun b => b.testBit 2 == bits.testBit 4).map fun b =>
      (List.range 4).map b.testBit
    let changed := fun cs : List Bool => (List.range 4).filterMap fun i =>
      if cs[i]? != slots[i]? then some (i,bits.testBit i) else none
    let price := fun cs => ((changed cs).map weight).sum
    let best := fun cs n => valid.contains cs && price cs == n && valid.all fun v => n ≤ price v
    let budget := bits % 15
    let bounded := match Booking.repairStableWithin legal prompt weight sequenceRows fixed slots budget with
      | none => valid.all fun cs => budget < price cs
      | some (ps,n) => n ≤ budget && best (ps.map Prod.snd) n
    bounded && match Booking.repairStable legal prompt weight sequenceRows fixed slots with
      | .invalidRow _ => false
      | .impossible => valid.isEmpty
      | .assigned ps edits n =>
        let cs := ps.map Prod.snd
        best cs n && edits == changed cs && (Booking.auditStable legal prompt sequenceRows cs).ok

#guard (List.range 256).all checkRepair

private def locks := [(0,false),(2,true),(3,true)]

#guard match Booking.routeStablePinned unrestricted prompt sequenceRows locks with
  | .conflict core => core == [(0,false),(3,true)]
  | _ => false
#guard match Booking.routeStablePinned unrestricted prompt prompts [] with
  | .impossible => true
  | _ => false
#guard match Booking.routeStablePinned unrestricted prompt sequenceRows [(4,true)] with
  | .invalidRow p => p == (4,true)
  | _ => false
#guard match Booking.routeStablePinned unrestricted prompt sequenceRows [(3,true),(3,true)] with
  | .assigned ps => (ps.map Prod.snd)[0]? == some true
  | _ => false

#guard Booking.stableOptions unrestricted prompt sequenceRows locks 3 == some []
#guard Booking.stableOptions unrestricted prompt sequenceRows (locks.eraseIdx 2) 3 == some [false]
#guard Booking.stableOptions unrestricted prompt sequenceRows (locks.eraseIdx 0) 1 == some [false]
#guard Booking.stableOptions unrestricted prompt sequenceRows [(4,true)] 0 == some []
#guard Booking.stableOptions unrestricted prompt sequenceRows [] 4 == none
#guard Booking.stableOptions (fun _ => [true,true,false]) prompt sequenceRows [] 0 ==
  some [true,false]

-- Compare every row's choices with all stable assignments satisfying the pins.
private def checkStablePins (mask : Nat) :=
  let legal := eligible mask
  let stable := (assignments mask sequenceRows).filter fun b => b.testBit 0 == b.testBit 3
  let works := fun (pins : List (Nat × Bool)) (b : Nat) =>
    pins.all fun p => b.testBit p.1 == p.2
  (List.range 16).all fun bits =>
    let fixed := [(0,bits.testBit 0),(3,bits.testBit 1)] ++
      (if bits.testBit 2 then [(2,bits.testBit 3)] else [(1,bits.testBit 3)])
    let feasible := stable.filter (works fixed)
    let options := (List.range 4).all fun i =>
      Booking.stableOptions legal prompt sequenceRows fixed i ==
        some ([false,true].filter fun c => feasible.any fun b => b.testBit i == c)
    options && match Booking.routeStablePinned legal prompt sequenceRows fixed with
      | .invalidRow _ => false
      | .impossible => stable.isEmpty
      | .assigned ps => feasible.any fun b =>
        ps.map Prod.snd == (List.range 4).map b.testBit
      | .conflict core =>
        !core.isEmpty && core.all fixed.contains && !(stable.any (works core)) &&
          core.all fun p => stable.any (works (core.erase p))

#guard (List.range 256).all checkStablePins

end RoutingTest
