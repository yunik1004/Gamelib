import Gamelib.Time.Routing.Minimum

open Gamelib
namespace RoutingPoolTest

private abbrev Cue := Booking Unit Nat

private def long : Cue := ⟨(),0,⟨0,4,by decide⟩⟩
private def early : Cue := ⟨(),1,⟨0,2,by decide⟩⟩
private def late : Cue := ⟨(),2,⟨2,4,by decide⟩⟩
private def extra : Cue := ⟨(),3,⟨4,5,by decide⟩⟩

private def earlier : List Cue := (List.range 64).map fun i =>
  ⟨(),i+4,⟨5+i,6+i,by omega⟩⟩

private def prompts : List Cue :=
  [⟨(),0,Window.mk 0 1⟩,⟨(),1,Window.mk 0 2⟩,⟨(),2,Window.mk 1 3⟩,⟨(),3,Window.mk 2 3⟩]

private def prompt (b : Cue) := b.task % 3

#guard (Booking.minimumStable prompt prompts 2).isNone
#guard (Booking.minimumStable prompt prompts 4).map Prod.fst == some 3
#guard (Booking.minimumStable prompt [] 0).map Prod.fst == some 0
#guard (Booking.minimumStable prompt [long,long] 4).isNone
#guard (Booking.minimumStable prompt [long,extra] 1).map Prod.fst == some 1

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

end RoutingPoolTest
