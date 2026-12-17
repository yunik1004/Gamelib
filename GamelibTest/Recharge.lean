import Gamelib.Time.RechargeRegions
import Gamelib.Time.RechargeTuning
import Gamelib.Time.RechargePeriod
import Gamelib.Time.ParallelRecharge
import Gamelib.Time.Recharge

namespace GamelibTest.Recharge
open Gamelib

private def pool : Gamelib.Recharge := ⟨3,5,by decide⟩
private def attempts : List Recharge.Request :=
  [⟨0,2⟩,⟨4,2⟩,⟨1,2⟩,⟨0,4⟩,⟨9,2⟩,⟨1,2⟩]
private def result := pool.full.run attempts

#guard result.2 == [⟨1,1,some 1⟩,⟨3,0,none⟩,⟨4,1,some 1⟩]
#guard result.1.debt == 15
#guard result.1.waitFor 0 == some 0
#guard result.1.waitFor 3 == some 15
#guard (result.1.advance 14).available == 2
#guard (result.1.advance 15).available == 3
#guard (result.1.advance 1000000000).debt == 0
#guard (pool.full.run [⟨0,1⟩,⟨4,1⟩]).1.debt == 6
#guard Recharge.minimumCapacity 5 attempts == 11
#guard Recharge.minimumCapacity 5 [] == 0
#guard Recharge.minimumCapacity 5 [⟨0,1⟩,⟨5,1⟩] == 1
#guard Recharge.minimumCapacity 5 [⟨0,1⟩,⟨4,1⟩] == 2
#guard Recharge.minimumCapacity 5 [⟨100,2⟩,⟨6,3⟩] == 4

-- Compare remaining work with a counter that restores one use at a time.
private def tick (cap period : Nat) (state : Nat × Nat) : Nat × Nat :=
  if state.1 == cap then (cap,0)
  else if state.2 + 1 == period then (state.1+1,0)
  else (state.1,state.2+1)

private def compareTrace (p : Gamelib.Recharge) (rs : List Recharge.Request) :=
  let ref := rs.foldl (fun (state,denied) r =>
    let (uses,progress) := (List.range r.elapsed).foldl (fun s _ => tick p.capacity p.period s) state
    if uses < r.amount then ((uses,progress),denied+1)
    else ((uses-r.amount,progress),denied)) ((p.capacity,0),0)
  let (out,errors) := p.full.run rs
  out.available == ref.1.1 && errors.length == ref.2 &&
    out.debt == (p.capacity - ref.1.1) * p.period - ref.1.2 &&
    errors.isEmpty == decide (Recharge.minimumCapacity p.period rs p.positive ≤ p.capacity)

example : ((List.range 5).all fun cap => (List.range 4).all fun k =>
    (List.range 6).all fun a => (List.range 6).all fun b =>
    (List.range 10).all fun d => compareTrace ⟨cap,k+1,by omega⟩
      [⟨0,a⟩,⟨d,b⟩,⟨2,1⟩,⟨1,0⟩]) = true := by native_decide

#guard Recharge.minimumCapacity 5 (List.replicate 100000 ⟨0,1⟩) == 100000
#guard (pool.full.run (List.replicate 100000 ⟨0,1⟩)).2.length == 99997

private def independent := pool.parallelFull.run attempts
#guard independent.2 == [⟨1,1,some 1⟩,⟨3,1,none⟩,⟨5,1,some 4⟩]
#guard independent.1.waitFor 3 == some 4
#guard independent.1.waitFor 4 == none
#guard Recharge.Parallel.minimumCapacity 5 attempts == 8
#guard Recharge.Parallel.minimumCapacity 5 [] == 0
#guard Recharge.Parallel.minimumCapacity 5 [⟨0,3⟩,⟨5,3⟩] == 3
#guard Recharge.Parallel.minimumCapacity 5 [⟨0,3⟩,⟨4,3⟩] == 6
#guard Recharge.Parallel.minimumCapacity 1000000000
  [⟨0,1000000000⟩,⟨999999999,2⟩,⟨1,3⟩] == 1000000002

-- Keep an individual timer for each spent use in the reference model.
private def timers (p : Gamelib.Recharge) (rs : List Recharge.Request) :=
  let ref := rs.foldl (fun (ts,errors) r =>
    let left := (ts.map (fun t => t - r.elapsed)).filter (· > 0)
    let free := p.capacity - left.length
    if free < r.amount then
      let wait := (List.range (p.period+1)).find? fun d =>
        (left.filter (· > d)).length + r.amount ≤ p.capacity
      (left,errors ++ [(free,wait)])
    else (left ++ List.replicate r.amount p.period,errors))
      (([] : List Nat),([] : List (Nat × Option Nat)))
  let (out,issues) := p.parallelFull.run rs
  let least := Recharge.Parallel.minimumCapacity p.period rs p.positive
  (issues.map (fun (e : Recharge.Rejection) => (e.available,e.wait))) == ref.2 &&
    issues.isEmpty == decide (least ≤ p.capacity) &&
    (List.range (p.period+1)).all fun d =>
      (out.advance d).available == p.capacity - (ref.1.filter (· > d)).length

example : ((List.range 5).all fun cap => (List.range 4).all fun k =>
    (List.range 6).all fun a => (List.range 6).all fun b =>
    (List.range 10).all fun d => timers ⟨cap,k+1,by omega⟩
      [⟨0,a⟩,⟨1,1⟩,⟨d,b⟩,⟨0,1⟩,⟨1,0⟩]) = true := by native_decide

#guard Recharge.Parallel.minimumCapacity 1000 (List.replicate 100000 ⟨1,2⟩) == 2000

private def burst : List Recharge.Request := [⟨0,3⟩,⟨5,1⟩]
#guard (pool.full.run burst).1.waitFor 2 == some 10
#guard (pool.parallelFull.run burst).1.waitFor 2 == some 0
example : ∃ e, (pool.parallelFull.run burst).1.waitFor 2 = some e ∧ e ≤ 10 :=
  Recharge.parallel_wait_le_serial pool burst (by decide) (by decide)

-- Parallel timers pay for the second request. The serial pool keeps its one
-- available use and can pay for the third request instead.
private def divergent : List Recharge.Request := [⟨0,3⟩,⟨5,3⟩]
#guard (pool.full.run divergent).1.available == 1
#guard (pool.parallelFull.run divergent).1.available == 0
#guard (pool.full.run (divergent ++ [⟨0,1⟩])).2 == [⟨1,1,some 10⟩]
#guard (pool.parallelFull.run (divergent ++ [⟨0,1⟩])).2 == [⟨2,0,some 5⟩]
#guard Recharge.minimumCapacity 5 divergent == 5
#guard Recharge.Parallel.minimumCapacity 5 divergent == 3
#guard Recharge.minimumCapacity 5 burst == Recharge.Parallel.minimumCapacity 5 burst

private def twice (gap : Nat) : List Recharge.Request := [⟨0,3⟩,⟨gap,3⟩]

#guard Recharge.Mode.serial.periodLimit 3 (twice 10) == .through 3
#guard Recharge.Mode.parallel.periodLimit 3 (twice 10) == .through 10
#guard Recharge.Mode.serial.periodLimit 3 (twice 2) == .impossible
#guard Recharge.Mode.parallel.periodLimit 3 (twice 1) == .through 1
#guard Recharge.Mode.parallel.periodLimit 5 (twice 0) == .impossible
#guard Recharge.Mode.serial.periodLimit 6 (twice 0) == .unbounded
#guard Recharge.Mode.serial.periodLimit 0 [] == .unbounded
#guard !(Recharge.PeriodLimit.unbounded.allows 0)
#guard Recharge.Mode.serial.periodLimit 3 (twice 1000000000) == .through 333333333
#guard Recharge.Mode.parallel.periodLimit 3 (twice 1000000000) == .through 1000000000
#guard Recharge.Mode.serial.periodLimit 2 [⟨1000000000,3⟩] == .impossible

-- Include two periods beyond the full trace duration in each comparison.
private def checkPeriods (cap a b gap : Nat) :=
  let rs : List Recharge.Request := [⟨1,a⟩,⟨gap,b⟩,⟨2,1⟩]
  let serial := Recharge.Mode.serial.periodLimit cap rs
  let parallel := Recharge.Mode.parallel.periodLimit cap rs
  (List.range (gap+5)).all fun i =>
    let p : Gamelib.Recharge := ⟨cap,i+1,by omega⟩
    serial.allows (i+1) == (p.full.run rs).2.isEmpty &&
      parallel.allows (i+1) == (p.parallelFull.run rs).2.isEmpty

example : ((List.range 5).all fun cap => (List.range 4).all fun a =>
    (List.range 4).all fun b => (List.range 6).all (checkPeriods cap a b)) = true := by
  native_decide

private def normal : Recharge.Trial := ⟨"normal",.serial,3,twice 10,.acceptAll⟩
private def rapid : Recharge.Trial :=
  ⟨"rapid",.serial,3,[⟨0,3⟩],.rejectNext ⟨6,3⟩⟩
private def rangeOf (trials : List Recharge.Trial) :=
  (Recharge.tune trials).map fun b => (b.first,b.stop)

#guard rangeOf [] == some (1,none)
#guard rangeOf [normal,rapid] == some (3,some 4)
#guard rangeOf [rapid] == some (3,none)
#guard rangeOf [normal,{rapid with mode := .parallel}] == none
#guard rangeOf [{rapid with requests := twice 3, expect := .rejectNext ⟨1,3⟩}] == some (1,some 2)
#guard rangeOf [{rapid with requests := twice 0}] == none
#guard rangeOf [{rapid with requests := twice 0, expect := .rejectSome}] == some (1,none)
#guard rangeOf [{rapid with requests := [], expect := .rejectSome}] == none
#guard rangeOf [{normal with requests := twice 1000000000},rapid] ==
  some (3,some 333333334)

private def stocks (period : Nat) (trials : List Recharge.Trial) (pos : 0 < period := by decide) :=
  (Recharge.tuneCapacity period trials pos).map fun b => (b.first,b.stop)

#guard stocks 4 [] == some (0,none)
#guard stocks 4 [normal,rapid] == some (4,some 5)
#guard stocks 4 [{normal with capacity := 0},{rapid with capacity := 999}] == some (4,some 5)
#guard stocks 6 [normal,rapid] == none
#guard stocks 4 [{normal with mode := .parallel},rapid] == some (3,some 5)
#guard stocks 4 [{rapid with requests := [],expect := .rejectSome}] == none
#guard stocks 4 [{rapid with requests := [⟨0,1⟩],expect := .rejectSome}] == some (0,some 1)
#guard stocks 1 [{normal with requests := [⟨0,1000000000⟩]}] == some (1000000000,none)
#guard ((Recharge.tuneCapacity 4 [normal,rapid]).bind (·.closest? 3)) == some 4

-- Compare the entire capacity band with replay, including the first rejection index.
private def checkTrial (mode : Recharge.Mode) (a b gap k : Nat) :=
  let rs : List Recharge.Request := [⟨0,a⟩,⟨gap,b⟩]
  let next : Recharge.Request := ⟨2,2⟩
  let trial : Recharge.Trial := ⟨"test",mode,0,rs,.acceptAll⟩
  let band := fun e => Recharge.Trial.capacities {trial with expect := e} (k+1) (by omega)
  let allOK := band .acceptAll
  let blocked := band .rejectSome
  let last := band (.rejectNext next)
  (List.range 10).all fun n =>
    let p : Gamelib.Recharge := ⟨n,k+1,by omega⟩
    let failed := match mode with
      | .serial => (p.full.run (rs ++ [next])).2.head?.map Recharge.Rejection.index
      | .parallel => (p.parallelFull.run (rs ++ [next])).2.head?.map Recharge.Rejection.index
    let early := failed.any (· < rs.length)
    allOK.accepts n == !early && blocked.accepts n == early &&
      last.accepts n == (failed == some rs.length)

example : ([Recharge.Mode.serial,.parallel].all fun mode =>
    (List.range 4).all fun a => (List.range 4).all fun b =>
    (List.range 5).all fun gap => (List.range 4).all (checkTrial mode a b gap)) = true := by
  native_decide

private def paired := [normal,rapid]
private def regionsOf (ts : List Recharge.Trial) :=
  (Recharge.regions ts).map fun r =>
    (r.periods.first,r.periods.stop,r.capacities.first,r.capacities.stop)

#guard regionsOf paired == [(3,some 4,3,some 4),(4,some 6,4,some 5),(7,some 11,5,some 6)]
#guard regionsOf [] == [(1,none,0,none)]
#guard regionsOf [normal,{normal with expect := .rejectSome}] == []
#guard regionsOf [{normal with requests := twice 1000000000, mode := .parallel}] ==
  [(1,some 1000000001,3,none),(1000000001,none,6,none)]
#guard (Recharge.tune (paired.map fun t => {t with capacity := 2})).isNone
#guard (Recharge.tuneCapacity 6 paired).isNone

private def adjust (price : Nat) (ts : List Recharge.Trial) :=
  let a : Recharge.Adjustment := ⟨⟨2,6,by decide⟩,1,price⟩
  (a.fit ts).map fun p => (p.capacity,p.period,a.cost p)

#guard adjust 1 paired == some (4,5,3)
#guard adjust 3 paired == some (3,3,6)
#guard adjust 2 paired == some (3,3,5)
#guard adjust 1 [] == some (2,6,0)
#guard adjust 1 [normal,{normal with expect := .rejectSome}] == none

-- Exhaustively compare the returned regions with full replay for small traces.
private def grid (gap pause : Nat) (mode : Recharge.Mode) :=
  let a := {normal with requests := twice gap}
  let b := {rapid with mode, expect := .rejectNext ⟨pause,3⟩}
  let regions := Recharge.regions [a,b]
  (List.range 9).all fun k => (List.range 8).all fun c =>
    let p : Gamelib.Recharge := ⟨c,k+1,by omega⟩
    let blocked := match mode with
      | .serial => (p.full.run (twice pause)).2
      | .parallel => (p.parallelFull.run (twice pause)).2
    let ok := (p.full.run (twice gap)).2.isEmpty &&
      (blocked.head?.map Recharge.Rejection.index == some 1)
    (Recharge.auditPool p [a,b]).isEmpty == ok &&
      (regions.filter fun r => r.accepts p.period c).length == if ok then 1 else 0

example : ((List.range 7).all fun gap => (List.range 7).all fun pause =>
    [Recharge.Mode.serial,.parallel].all (grid gap pause)) = true := by native_decide

-- All feasible pairs in this example fall inside the enumerated grid.
private def costCheck (start tick use : Nat) :=
  let a : Recharge.Adjustment := ⟨⟨start,6,by decide⟩,tick,use⟩
  let costs := (List.range 10).flatMap fun k => (List.range 7).filterMap fun c =>
    let p : Gamelib.Recharge := ⟨c,k+1,by omega⟩
    if (p.full.run (twice 10)).2.isEmpty &&
        ((p.full.run (twice 6)).2.head?.map Recharge.Rejection.index == some 1)
    then some (a.cost p) else none
  (a.fit paired).map a.cost == costs.min?

example : ((List.range 8).all fun start => (List.range 4).all fun tick =>
    (List.range 4).all (costCheck start tick)) = true := by native_decide

private def early : Recharge.Trial := {rapid with label := "early", requests := twice 0}
private def tooLarge : Recharge.Trial := {normal with label := "oversized",capacity := 2}
private def missing : Recharge.Trial :=
  {rapid with label := "missing",mode := .parallel,expect := .rejectSome}

#guard Recharge.audit 3 paired == []
#guard Recharge.audit 2 paired == [(rapid,none)]
#guard Recharge.audit 4 [normal,rapid,early,tooLarge,missing,normal] ==
  [(normal,some ⟨1,2,some 2⟩),(early,some ⟨1,0,some 12⟩),
   (tooLarge,some ⟨0,2,none⟩),(missing,none),(normal,some ⟨1,2,some 2⟩)]
#guard Recharge.auditPool ⟨4,4,by decide⟩ paired == []
#guard Recharge.auditPool ⟨2,4,by decide⟩ [normal] ==
  [({normal with capacity := 2},some ⟨0,2,none⟩)]
#guard Recharge.audit 5 [] == []
#guard Recharge.Mode.serial.first? pool (List.replicate 100000 ⟨5,1⟩) == none
#guard Recharge.Mode.parallel.first? pool (List.replicate 100000 ⟨0,1⟩) ==
  some ⟨3,0,some 5⟩

#guard Recharge.requested (List.replicate 100000 ⟨1,2⟩) == 200000
#guard Recharge.duration (List.replicate 100000 ⟨1,2⟩) == 100000

end GamelibTest.Recharge
