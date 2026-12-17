import Gamelib.Time.Capacity

namespace GamelibTest.Capacity
open Gamelib

private def voices : Gamelib.Capacity Nat := { limit := 2 }
private def tasks : List (Booking Bool Nat) :=
  [⟨true,8,⟨0,5,by decide⟩⟩,⟨true,4,⟨3,10,by decide⟩⟩,⟨true,3,⟨4,5,by decide⟩⟩,
   ⟨true,7,⟨5,15,by decide⟩⟩,⟨false,9,⟨4,20,by decide⟩⟩]

private def repeated : List (Booking Bool Nat) :=
  [⟨true,3,⟨1,5,by decide⟩⟩,⟨true,3,⟨1,5,by decide⟩⟩,
   ⟨true,2,⟨5,8,by decide⟩⟩,⟨false,9,⟨1,9,by decide⟩⟩]
private def costs : Capacity Nat := ⟨4,id⟩

#guard Capacity.earliestMax (8,1) [(6,3),(2,3),(4,2),(2,3)] == (2,3)
#guard Capacity.earliestMaxBy (fun _ => 5) 8 [4,9,2,2] == (2,5)
#guard Capacity.peakPointBy true repeated (fun xs => if xs == [2] then 9 else 1) == (5,9)
#guard Capacity.peakPointBy true [] (fun _ : List Nat => 7) == (0,7)
#guard costs.peakPointAfter true repeated (10^40) == (10^40,0)
#guard costs.peak true repeated == 6
#guard costs.peak true repeated.tail == 3
#guard costs.peakDuring true repeated ⟨0,1,by decide⟩ == 0
#guard costs.peakAfter true repeated 4 == 6
#guard costs.peakAfter true repeated 5 == 2
#guard costs.peakAfter true repeated 8 == 0
#guard costs.peakAfter false repeated 8 == 9

-- The peak is already active at the window start. An equal replacement
-- cannot move the first peak, and a heavier arrival at the stop is excluded.
private def handoff : List (Booking Bool Nat) :=
  [⟨true,5,⟨0,4,by decide⟩⟩,⟨true,5,⟨4,6,by decide⟩⟩,⟨true,8,⟨6,9,by decide⟩⟩]
#guard costs.peakPointDuring true handoff ⟨2,6,by decide⟩ == (2,5)
#guard costs.peakPointDuring true handoff ⟨2,7,by decide⟩ == (6,8)

example {xs ys : List (Booking Bool Nat)} (sub : xs.Sublist ys) (w : Window) :
    costs.peak true xs ≤ costs.peak true ys ∧
    costs.peakDuring true xs w ≤ costs.peakDuring true ys w ∧
    costs.peakAfter true xs w.stop ≤ costs.peakAfter true ys w.stop :=
  ⟨costs.peak_sublist true sub, costs.peakDuring_sublist true sub w,
    costs.peakAfter_sublist true sub w.stop⟩

#guard voices.peakDuring true tasks ⟨1,3,by decide⟩ == 1
#guard voices.peakDuring true tasks ⟨1,4,by decide⟩ == 2
#guard voices.peakDuring true tasks ⟨1,5,by decide⟩ == 3
#guard voices.peakDuring true tasks ⟨5,6,by decide⟩ == 2
#guard voices.peakDuring true tasks ⟨15,20,by decide⟩ == 0
#guard voices.peakDuring false tasks ⟨15,20,by decide⟩ == 1
#guard voices.peakTimeDuring true tasks ⟨1,3,by decide⟩ == 1
#guard voices.peakTimeDuring true tasks ⟨1,4,by decide⟩ == 3
#guard voices.peakTimeDuring true tasks ⟨1,5,by decide⟩ == 4
#guard voices.peakTimeDuring true tasks ⟨15,20,by decide⟩ == 15
#guard voices.peakTimeDuring true [] ⟨10^40,10^40+1,by decide⟩ == 10^40
#guard voices.overloads true tasks == [4]
#guard voices.overloads false tasks == []
#guard voices.overloads true [] == []
#guard voices.select (Gamelib.Capacity.activeAt true tasks 4) == [8,4]
#guard voices.select (Gamelib.Capacity.activeAt true tasks 4) [ascending id] == [3,4]
#guard voices.select (Gamelib.Capacity.activeAt true tasks 5) == [4,7]
#guard Gamelib.Capacity.activeAt true tasks 15 == []
example : ∀ t, voices.load (Gamelib.Capacity.activeAt false tasks t) ≤ voices.limit :=
  (voices.overloads_iff false tasks).mp (by decide)

private def budget : Gamelib.Capacity Nat := ⟨10,id⟩
#guard budget.select [6,5,4,2] == [6,4]
#guard budget.select [11,0,9] == [0,9]
#guard budget.overloads true tasks == [3,4,5]
#guard budget.overloads false [⟨false,11,⟨500000000,900000000,by decide⟩⟩] == [500000000]

private def report (c : Gamelib.Capacity Nat) (xs : List (Booking Bool Nat)) :=
  (c.overloadWindows true xs).map fun (w,ts) => (w.start,w.stop,ts)

#guard voices.peakTime true tasks == 4
#guard voices.peak true tasks == 3
#guard budget.peak true tasks == 15
#guard budget.peakTime true tasks == 4
#guard budget.peak false tasks == 9
#guard report budget tasks == [(3,4,[8,4]),(4,5,[8,4,3]),(5,10,[4,7])]
#guard voices.peakTime true [] == 0
#guard voices.peak true [] == 0
#guard report voices [] == []

private def swaps : List (Booking Bool Nat) :=
  [⟨true,6,⟨8,10,by decide⟩⟩,⟨true,6,⟨2,8,by decide⟩⟩,
   ⟨true,5,⟨1,12,by decide⟩⟩,⟨true,0,⟨10,11,by decide⟩⟩]
#guard budget.peakTime true swaps == 2
#guard (budget.overloadRuns true swaps ⟨3,9,by decide⟩).map
  (fun w => (w.start,w.stop)) == [(3,9)]
#guard budget.overloadTicks true swaps ⟨0,12,by decide⟩ == 8
#guard budget.overloadTicks true swaps ⟨10,12,by decide⟩ == 0
#guard budget.overloadTicks false swaps ⟨1,12,by decide⟩ == 0
#guard budget.overloadTicks true [] ⟨0,10^60,by decide⟩ == 0
#guard budget.overloadTicks true [⟨true,11,⟨4,10^60,by decide⟩⟩]
  ⟨5,10^60+1,by decide⟩ == 10^60-5

private def interrupted : List (Booking Bool Nat) :=
  [⟨true,11,⟨2,4,by decide⟩⟩,⟨true,10,⟨4,5,by decide⟩⟩,⟨true,11,⟨5,7,by decide⟩⟩]
#guard (budget.overloadRuns true interrupted ⟨1,8,by decide⟩).map
  (fun w => (w.start,w.stop)) == [(2,4),(5,7)]
#guard budget.overloadTicks true interrupted ⟨1,8,by decide⟩ == 4
#guard !Window.continuous (budget.overloadRuns true interrupted ⟨1,8,by decide⟩) 3

#guard report budget swaps == [(2,8,[6,5]),(8,10,[6,5])]
#guard budget.peakTime true [⟨true,0,⟨8,10,by decide⟩⟩] == 0
#guard report budget [⟨true,6,⟨3,8,by decide⟩⟩,⟨true,6,⟨4,12,by decide⟩⟩] ==
  [(4,8,[6,6])]
#guard report budget [⟨true,12,⟨500000000,900000000,by decide⟩⟩] ==
  [(500000000,900000000,[12])]

-- Independently scan every tick of each small calendar, including its final stop.
private def sample : List (Booking Bool Nat) :=
  [⟨true,3,⟨3,6,by decide⟩⟩,⟨true,2,⟨1,4,by decide⟩⟩,⟨true,0,⟨0,4,by decide⟩⟩,
   ⟨true,1,⟨0,2,by decide⟩⟩,⟨true,2,⟨2,6,by decide⟩⟩,⟨false,9,⟨1,5,by decide⟩⟩,
   ⟨true,3,⟨3,6,by decide⟩⟩,⟨true,3,⟨6,7,by decide⟩⟩]

private def check (mask : Nat) : Bool :=
  let xs := (sample.zipIdx.filter fun (_,i) => mask.testBit i).map Prod.fst
  let ticks := List.range 8
  let tasksAt := fun t => xs.filterMap fun b =>
    if b.owner && b.slot.start ≤ t && t < b.slot.stop then some b.task else none
  let loads := ticks.map fun t => (tasksAt t).sum
  let maximum := loads.foldl max 0
  let cuts := ticks.filter fun t =>
    xs.any fun b => b.owner && (b.slot.start == t || b.slot.stop == t)
  let idx := Capacity.index true xs
  let ordered := (xs.filter (·.owner)).flatMap fun b => [b.slot.start,b.slot.stop]
  ticks.map idx.lookup == ticks.map tasksAt &&
    Capacity.boundaries true xs == ordered.eraseDups &&
    budget.profile true xs == cuts.map (fun t => (t,(tasksAt t).sum)) &&
    budget.peakPoint true xs == (loads.idxOf maximum,maximum) &&
    Capacity.peakPointBy true xs List.sum == (loads.idxOf maximum,maximum) &&
    (ticks.all fun cut =>
      let tail := loads.drop cut
      let peak := tail.foldl max 0
      budget.peakPointAfter true xs cut == (cut + tail.idxOf peak,peak)) &&
    budget.peak true xs == maximum && budget.peakTime true xs == loads.idxOf maximum &&
    (ticks.all fun start => (List.range (8-start)).all fun extra =>
      let w : Window := ⟨start,start+extra+1,by omega⟩
      let values := (loads.drop start).take (extra+1)
      let peak := values.foldl max 0
      ({budget with limit := 4}).overloadTicks true xs w == values.countP (· > 4) &&
        budget.peakPointDuring true xs w == (start + values.idxOf peak,peak) &&
        budget.peakDuring true xs w == peak &&
        budget.peakTimeDuring true xs w == start + values.idxOf peak) &&
    [0,2,5,10].all fun limit =>
      let c := { budget with limit }
      let windows := c.overloadWindows true xs
      let runs := c.overloadRuns true xs ⟨0,8,by decide⟩
      c.overloads true xs == cuts.filter (fun t => (tasksAt t).sum > limit) &&
      ticks.all fun t =>
        let here := (windows.filter (·.1.active t)).map Prod.snd
        runs.any (·.active t) == decide ((tasksAt t).sum > limit) &&
          here == (if (tasksAt t).sum > limit then [tasksAt t] else [])

#guard (List.range 256).all check

-- Split several times, with a booking spanning every split and inputs in reverse order.
private def longCalendar : List (Booking Bool Nat) :=
  ⟨true,99,⟨0,405,by decide⟩⟩ :: ((List.range 200).reverse.map fun i =>
    ⟨true,i,⟨2*i,2*i+7,by omega⟩⟩)

#guard (voices.overloadSpans true longCalendar).map (fun w => (w.start,w.stop)) ==
  [(2,4),(4,6)] ++ ((List.range 393).map fun k => (k+6,k+7)) ++ [(399,401),(401,403)]
#guard (report voices longCalendar).all fun (start,_,ids) =>
  ids == Gamelib.Capacity.activeAt true longCalendar start
#guard budget.profile true swaps == [(1,5),(2,11),(8,11),(10,5),(11,5),(12,0)]
#guard budget.profile false swaps == []

-- Each interior tick ends one booking and starts the next. Emit one sample
-- per boundary in chronological order, including the final zero load.
#guard
  let ticks := List.range 100000
  let bookings : List (Booking Bool Nat) := ticks.reverse.map fun i =>
    ⟨true,i+1,⟨i,i+1,by omega⟩⟩
  costs.profile true bookings == (ticks.map fun i => (i,i+1)) ++ [(100000,0)]

private def duplicateRows := tasks.reverse ++ tasks
#guard (BookingIndex.build true duplicateRows).lookup 4 == [3,4,8,8,4,3]
#guard BookingIndex.boundaries true duplicateRows == [5,15,4,3,10,0]
#guard (BookingIndex.build false duplicateRows).lookup 20 == []

private def net (xs : List Nat) : Rat := (xs.sum : Rat) / 3 - 2

#guard Capacity.integralRat false tasks 21 net == 6
#guard Capacity.integralRatOn true tasks 4 1 net == 3
#guard Capacity.integralRatOn true tasks 5 0 net == 0
#guard Capacity.integralRatOn true tasks (10^18) (10^15) net == -2 * 10^15
#guard (List.range 441).all fun i =>
  let s := i / 21
  let d := i % 21
  Capacity.integralRatOn true tasks s d net ==
    ((List.range' s d).map fun t => net (Capacity.activeAt true tasks t)).sum

#guard (Capacity.mk 8 (id : Nat → Nat)).load (List.replicate 100000 2) == 200000

end GamelibTest.Capacity
