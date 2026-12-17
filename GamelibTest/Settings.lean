import Gamelib.Time.Settings
import Gamelib.Time.Order

open Gamelib

private def changes : Timeline Nat Nat := [⟨6,1⟩,⟨3,2⟩,⟨3,0⟩,⟨4,2⟩,⟨9,0⟩]
#guard (List.range 11).map (Timed.valueAt 1 changes) == [1,1,1,0,2,2,1,1,1,0,0]
#guard Timed.valueAt 7 [⟨0,8⟩,⟨0,2⟩] 0 == 2

#guard Timed.latest? ([] : Timeline Nat Nat) (10^60) == none
#guard Timed.latest? changes 2 == none
#guard Timed.valueAt 1 changes 2 == Timed.valueAt 1 changes 7
#guard Timed.latest? changes 2 != Timed.latest? changes 7
#guard Timed.latest? changes 3 == some ⟨3,0⟩
#guard Timed.latest? changes 7 == some ⟨6,1⟩
#guard Timed.latest? changes (10^60) == some ⟨9,0⟩
#guard Timed.latest? ([⟨0,4⟩,⟨1,6⟩,⟨0,5⟩] : Timeline Nat Nat) 0 == some ⟨0,5⟩

private def fromZero : Timeline Nat Nat := [⟨3,4⟩,⟨0,2⟩,⟨0,1⟩,⟨2,3⟩]
#guard (List.range 6).all fun t =>
  (Timed.Cursor.start 5 fromZero).advance t ==
    ((fromZero.mergeSort Timed.noLater).filter (·.atTime ≤ t),(Timed.prepare 5 fromZero).lookup t)

private def volume := Timed.prepare 1 changes
#guard (volume.lookup 2).advance 3 == ([⟨3,2⟩,⟨3,0⟩],volume.lookup 3)
#guard (volume.lookup 3).advance 3 == ([],volume.lookup 3)
#guard (volume.lookup 6).advance 1 == ([],volume.lookup 6)
#guard (volume.lookup 9).advance (10^60) == ([],volume.lookup 9)
#guard (List.range 12).all fun a =>
  (List.range 12).all fun b =>
    let sorted := changes.mergeSort Timed.noLater
    (volume.lookup a).advance b == (Timed.between sorted a b,volume.lookup (max a b))

private def holds : List (Booking Nat Nat) :=
  [⟨0,1,⟨0,10,by decide⟩⟩,⟨0,2,⟨2,9,by decide⟩⟩,
   ⟨1,3,⟨1,6,by decide⟩⟩,⟨0,1,⟨4,8,by decide⟩⟩]
private def kept := Booking.selectBy 1 changes (fun level owner task =>
  owner == 1 || task ≤ level) holds
#guard Capacity.activeAt 0 kept 3 == []
#guard Capacity.activeAt 1 kept 3 == [3]
#guard Capacity.activeAt 0 kept 4 == [1,2,1]
#guard Capacity.activeAt 0 kept 6 == [1,1]
#guard Capacity.activeAt 0 kept 9 == []

private def long := Booking.selectBy false [⟨10^12,true⟩] (fun on _ _ => on)
  [⟨0,5,⟨0,10^12+1,by decide⟩⟩]
#guard long.length == 1
#guard Capacity.activeAt 0 long (10^12) == [5]

private def encode (bs : List (Booking Nat Nat)) :=
  bs.map fun b => (b.owner,b.task,b.slot.start,b.slot.stop)

private def compare (history : Timeline Nat Nat) :=
  let keep := fun (s i task : Nat) => decide (task ≤ s+i)
  let reference := holds.flatMap fun b =>
    ((b.slot.partition (history.map (·.atTime))).filter fun w =>
      keep (Timed.valueAt 0 history w.start) b.owner b.task).map fun w =>
        (b.owner,b.task,w.start,w.stop)
  encode (Booking.selectBy 0 history keep holds) == reference

#guard (List.range 12).all fun t =>
  (List.range 12).all fun u => compare [⟨t,3⟩,⟨u,1⟩,⟨4,0⟩,⟨t,2⟩]
#guard compare []
#guard compare [⟨10,0⟩,⟨20,1⟩]
#guard encode (Booking.selectBy 0 [⟨1,0⟩,⟨1,0⟩] (fun _ _ _ => true) holds) ==
  [(0,1,0,1),(0,1,1,10),(0,2,2,9),(1,3,1,6),(0,1,4,8)]

private def index := Timed.prepare 1 changes
#guard (index.lookup 6) == ⟨1,[⟨9,0⟩]⟩
#guard (index.lookup 3) == ⟨0,[⟨4,2⟩,⟨6,1⟩,⟨9,0⟩]⟩
#guard (index.lookup 0).remaining == [⟨3,2⟩,⟨3,0⟩,⟨4,2⟩,⟨6,1⟩,⟨9,0⟩]
#guard (index.lookup (10^12)) == ⟨0,[]⟩
#guard (Timed.prepare 12 []).lookup 0 == ⟨12,[]⟩
#guard (List.range 12).all fun a =>
  (List.range 12).all fun b =>
    let history := [⟨a,3⟩,⟨b,1⟩,⟨4,0⟩,⟨a,2⟩]
    let prepared := Timed.prepare 0 history
    (List.range 13).reverse.all fun t =>
      let cursor := prepared.lookup t
      let sorted := history.mergeSort Timed.noLater
      Timed.latest? history t == (sorted.filter (·.atTime ≤ t)).getLast? &&
        cursor.value == Timed.valueAt 0 history t &&
        cursor.remaining == (sorted.filter (t < ·.atTime))

private def spansFor (n : Nat) : List Window :=
  if n == 1 then [Window.mk 0 7,Window.mk 5 9] else [Window.mk 3 6,Window.mk 9 (10^12)]
#guard (Timed.selectRuns 1 changes spansFor (Window.mk 2 (10^12))).map
  (fun w => (w.start,w.stop)) == [(2,10^12)]
#guard (Timed.selectRuns 1 [] spansFor (Window.mk 9 10)).isEmpty

private def lights : Timeline Nat Bool := [⟨9,true⟩,⟨0,true⟩,⟨3,true⟩,⟨3,false⟩]
private def combined := Timed.combine 1 changes false lights Prod.mk
#guard combined.map (·.atTime) == [0,3,4,6,9]
#guard combined.map (·.event) == [(1,true),(0,false),(2,false),(1,false),(0,true)]
#guard (Timed.combine 1 [] false [] Prod.mk).isEmpty
#guard (Timed.combine 0 [⟨10^30,1⟩] 0 [⟨10^30,2⟩] (· + ·)) == [⟨10^30,3⟩]

private def assignments (n : Nat) : Timeline Nat Nat :=
  [⟨n%4,n%2⟩,⟨n/4%4,2⟩,⟨n/16,3⟩]

private def pairCheck (x y : Nat) :=
  let a := assignments x
  let b := assignments y
  let out := Timed.combine 0 a 0 b Prod.mk
  let ts := List.range 6
  let runs := Timed.matchRuns 1 a 0 b (· < ·) ⟨1,5,by decide⟩
  (runs.flatMap fun s => List.range' s.start (s.stop-s.start)) ==
    ((List.range' 1 4).filter fun t => Timed.valueAt 1 a t < Timed.valueAt 0 b t) &&
  Timed.firstDifference? 0 a 0 b == ts.find? (fun t => Timed.valueAt 0 a t != Timed.valueAt 0 b t) &&
  Timed.firstMatch? 1 a 0 b (· < ·) == ts.find? (fun t => Timed.valueAt 1 a t < Timed.valueAt 0 b t) &&
  out.map (·.atTime) == ts.filter (fun t => (a++b).any (·.atTime == t)) &&
    ts.all fun t => Timed.valueAt (0,0) out t == (Timed.valueAt 0 a t,Timed.valueAt 0 b t)

#guard (List.range 64).all fun i => (List.range 64).all (pairCheck i)

private def writes (n : Nat) : Timeline Nat Nat := [⟨n%3,1⟩,⟨n/3%3,2⟩]

private def manyCheck (n : Nat) :=
  let sources := [(0,writes n),(4,writes (n/9)),(5,writes (n/81))]
  let out := Timed.combineMany sources id
  let ticks := List.range 4
  out.map (·.atTime) == ticks.filter (fun t => sources.any fun (_,xs) => xs.any (·.atTime == t)) &&
    ticks.all fun t =>
      Timed.valueAt [0,4,5] out t == sources.map fun (a,xs) => Timed.valueAt a xs t

#guard (List.range 729).all manyCheck
#guard (Timed.combineMany (S := Nat) [] id).isEmpty
#guard (Timed.combineMany [(0,changes),(1,[]),(0,changes)] id).map (·.event) ==
  [[0,1,0],[2,1,2],[1,1,1],[0,1,0]]

#guard TimeOrder.checkFrom id 3 [3,3,5,6]
#guard !TimeOrder.checkFrom id 4 [3,3,5,6]
#guard !TimeOrder.check id [1,2,1]
#guard TimeOrder.checkFrom id (10^60) []
#guard TimeOrder.firstViolation? id (10^60) [] == none
#guard TimeOrder.firstViolation? id 4 [3,2,1] == some ⟨0,4,3⟩
#guard TimeOrder.firstViolation? id 3 [3,3,5,6] == none
#guard TimeOrder.firstViolation? id 3 [3,3,5,4,0] == some ⟨3,5,4⟩
#guard TimeOrder.firstViolation? id 0 [10^60,10^60-1] == some ⟨1,10^60,10^60-1⟩

-- Compare adjacent ticks, including the initial clock as the predecessor of row zero.
private def checkViolation (n : Nat) : Bool :=
  let ticks := (List.range 6).map fun i => n / (4^i) % 4
  let low := n / (4^6)
  let expected := ((low :: ticks).zip ticks).zipIdx.findSome? fun ((prev,t),i) =>
    if prev > t then some (TimeOrder.Violation.mk i prev t) else none
  TimeOrder.firstViolation? id low ticks == expected &&
    expected.isNone == TimeOrder.checkFrom id low ticks

example : (List.range (4^7)).all checkViolation = true := by native_decide
#guard TimeOrder.sort Timed.atTime changes == [⟨3,2⟩,⟨3,0⟩,⟨4,2⟩,⟨6,1⟩,⟨9,0⟩]
private def resets : Timeline Nat Nat :=
  [⟨0,1⟩,⟨0,0⟩,⟨1,1⟩,⟨2,0⟩,⟨2,1⟩,⟨4,2⟩,⟨4,0⟩]
#guard Timed.compact 0 resets == [⟨1,1⟩,⟨4,0⟩]
example : (Timed.compact 0 resets).Sublist resets :=
  Timed.compact_sublist 0 resets (by decide)
example : (Timed.compact 1 changes).Sublist (changes.mergeSort Timed.noLater) :=
  Timed.compact_sublist_sort 1 changes

#guard (Timed.compact 1 []).isEmpty
#guard (Timed.compact 1 [⟨0,2⟩,⟨0,1⟩,⟨3,1⟩]).isEmpty
#guard Timed.compact 1 [⟨10^30,1⟩,⟨0,1⟩,⟨0,2⟩,⟨7,2⟩] == [⟨0,2⟩,⟨10^30,1⟩]
#guard Timed.compact 1 changes != Timed.compact 1 [⟨3,0⟩]

private def level : Timeline Nat Nat := [⟨7,8⟩,⟨3,2⟩,⟨3,4⟩]
private def muted : Timeline Nat Bool := [⟨3,true⟩,⟨9,false⟩]
private def output := Timed.combine 5 level false muted fun n off => if off then 0 else n
#guard Timed.compact 5 output == [⟨3,0⟩,⟨9,8⟩]

-- Apply writes in input order at each tick, independently of the timeline index.
private def compactCheck (n : Nat) : Bool :=
  let xs : Timeline Nat Nat := (List.range 4).map fun i =>
    let k := n / (9^i)
    ⟨k%3,k/3%3⟩
  let result := Timed.compact 0 xs
  let (_,expected) := (List.range 4).foldl (fun (prev,acc) t =>
    let next := xs.foldl (fun s x => if x.atTime == t then x.event else s) prev
    (next,if prev == next then acc else acc ++ [Timed.mk t next])) (0,[])
  let ordered := TimeOrder.sort Timed.atTime xs
  result == expected && Timed.compact 0 result == result &&
    ordered == xs.mergeSort Timed.noLater && Timed.compact 0 ordered == expected &&
    TimeOrder.check Timed.atTime xs == (xs == ordered) &&
    (List.range 4).all fun t => Timed.valueAt 0 result t == Timed.valueAt 0 xs t

#guard (List.range (9^4)).all compactCheck

-- The last write at each tick overrides an intermediate value of 2.
private def longHistory : Timeline Nat Nat :=
  (List.range 50000).flatMap fun t => [⟨t,2⟩,⟨t,t%2⟩]

example : TimeOrder.firstViolation? Timed.atTime 0 (longHistory ++ [⟨0,1⟩]) =
    some ⟨100000,49999,0⟩ := by native_decide

example : (Timed.compact 1 longHistory).length = 50000 := by native_decide

#guard Timed.firstDifference? 1 [] 2 [] == some 0
#guard Timed.firstDifference? 1 [⟨0,3⟩,⟨0,2⟩] 2 [] == none
#guard Timed.firstDifference? 5 output 5 (Timed.compact 5 output) == none
#guard Timed.firstDifference? 5 output 5 [⟨3,0⟩,⟨9,4⟩,⟨10,8⟩] == some 9
#guard Timed.firstDifference? 0 [] 0 [⟨10^30,1⟩] == some (10^30)
#guard Timed.firstMatch? 5 level false muted (fun n off => off && n > 5) == some 7
#guard Timed.firstMatch? 5 output false muted (fun n off => off && n > 0) == none

private def mismatch := Timed.matchRuns 0 [⟨3,1⟩,⟨4,2⟩,⟨6,0⟩,⟨7,1⟩,⟨9,0⟩]
  0 [] (· != ·) ⟨2,9,by decide⟩
#guard mismatch.map (fun s => (s.start,s.stop)) == [(3,6),(7,9)]
#guard Window.totalTicks mismatch == 5
#guard Window.firstContinuous? mismatch 3 == some 3
#guard !Window.continuous mismatch 4
#guard Window.totalTicks (Timed.matchRuns 0 [] false [⟨10^30,true⟩]
  (fun _ off => !off) ⟨2,10^30+1,by decide⟩) == 10^30-2
