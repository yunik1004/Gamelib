import Gamelib.Time.Capacity.Peak
import Gamelib.Time.Runs

namespace GamelibTest.Runs
open Gamelib

private def layers : List Window :=
  [⟨8,10,by decide⟩,⟨1,4,by decide⟩,⟨0,2,by decide⟩,⟨4,5,by decide⟩,
   ⟨6,7,by decide⟩,⟨1,2,by decide⟩,⟨0,2,by decide⟩]

#guard (Window.runs layers).map (fun w => (w.start,w.stop)) == [(0,5),(6,7),(8,10)]
#guard Window.onsets layers == [0,6,8]
#guard Window.recentOnsets layers 8 8 == [6,8]
#guard Window.recentOnsets layers 9 8 == [0,6,8]
#guard (Window.onsetOverloads layers 0 0).isEmpty
#guard (Window.onsetOverloads [] 9 0).isEmpty
#guard (Window.onsetOverloads layers 9 2).map (fun (w,ss) => (w.start,w.stop,ss)) ==
  [(8,9,[0,6,8])]
#guard (Window.onsetOverloads layers 8 2).isEmpty

private def sparse : List Window :=
  [⟨10^12,10^12+4,by decide⟩,⟨0,1,by decide⟩]
#guard (Window.onsetOverloads sparse (10^12+1) 1).map (fun (w,_) => (w.start,w.stop)) ==
  [(10^12,10^12+1)]

private def check (n : Nat) :=
  let ws := (List.range 6).filterMap fun i =>
    let duration := n / 3^i % 3
    if h : 0 < duration then some (Window.mk i (i+duration) (by omega)) else none
  let lit (t : Nat) := ws.any (·.active t)
  let starts := (List.range 8).filter fun t => lit t && (t == 0 || !lit (t-1))
  Window.onsets ws.reverse == starts &&
    (List.range 7).all fun width => (List.range 4).all fun limit =>
      let reports := Window.onsetOverloads ws.reverse width limit
      (List.range 14).all fun t =>
        let expected := starts.filter fun s => t + 1 - width ≤ s && s ≤ t
        let actual := (reports.filter fun p => p.1.active t).map Prod.snd
        actual == if limit < expected.length then [expected] else []

#guard (List.range 729).all check

private def sampleView : Window := ⟨4,18,by decide⟩
private def sample (t : Nat) := t % 3 != 1
private def checkSampling (n : Nat) :=
  let classify := fun w : Window =>
    if w.stop - w.start ≤ n then
      let ticks := List.range' w.start (w.stop - w.start)
      if ticks.all sample then some true
      else if ticks.any sample then none else some false
    else none
  let ranges := Window.sampleRuns sample classify sampleView
  ranges.map (fun w => (w.start,w.stop)) == [(5,7),(8,10),(11,13),(14,16),(17,18)]

#guard (List.range 16).all checkSampling
#guard (Window.sampleRuns sample (fun _ => some false) ⟨1,2,by decide⟩).isEmpty

private def subset (mask : Nat) :=
  layers.zipIdx.filterMap fun (w,i) => if mask.testBit i then some w else none

private def common (a b : List Window) :=
  let ws := Window.commonRuns a b
  let expected := (List.range 12).filter fun t => a.any (·.active t) && b.any (·.active t)
  ws.flatMap (fun w => List.range' w.start (w.stop-w.start)) == expected &&
    Window.totalTicks ws == expected.length

#guard (List.range 128).all fun i => (List.range 128).all fun j => common (subset i) (subset j)
#guard (Window.commonRuns [Window.mk 0 10] [Window.mk 10 11]).isEmpty
#guard Window.totalTicks (Window.commonRuns [Window.mk 0 (10^30)] [Window.mk 3 (10^30)]) == 10^30-3

private def checkStart (ws : List Window) (need : Nat) :=
  let expected := (List.range 11).find? fun a =>
    (List.range' a need).all fun t => ws.any (·.active t)
  let covered := ((List.range 10).filter fun t => ws.any (·.active t)).length
  let merged := Window.runs ws
  Window.firstContinuous? ws need == expected &&
    (List.range 12).all fun total =>
      Window.meetsDuration merged total need == (decide (total ≤ covered) && expected.isSome)

#guard (List.range 128).all fun i => (List.range 12).all (checkStart (subset i))
#guard Window.firstContinuous? [] 0 == some 0
#guard Window.firstContinuous? [] 1 == none
#guard Window.firstContinuous? sparse 4 == some (10^12)
#guard Window.firstContinuous? layers 5 == some 0
#guard Window.firstContinuous? layers 6 == none

private def endpoints (w : Window) := (w.start,w.stop)

-- Try every positive length from longest to shortest, then each start in order.
private def bruteLongest (on : Nat → Bool) :=
  ((List.range 10).reverse.findSome? fun n =>
    ((List.range 10).find? fun a =>
      a+n+1 ≤ 10 && (List.range' a (n+1)).all on).map fun a => (a,a+n+1))

private def checkGaps (ws : List Window) (w : Window) :=
  let gaps := w.gaps ws
  let off := fun t => w.active t && !(ws.any (·.active t))
  (gaps.flatMap fun s => List.range' s.start (s.stop-s.start)) == (List.range 10).filter off &&
    (Window.longestRun? gaps).map endpoints == bruteLongest off

#guard (List.range 128).all fun i =>
  let ws := subset i
  (Window.longestRun? ws).map endpoints == bruteLongest (fun t => ws.any (·.active t)) &&
    (List.range 10).all fun a => (List.range (10-a)).all fun n =>
      checkGaps ws ⟨a,a+n+1,by omega⟩

#guard (Window.longestRun? [Window.mk 7 10,Window.mk 1 2,Window.mk 2 4]).map endpoints ==
  some (1,4)
#guard ((Window.mk 3 5).gaps [Window.mk 0 10]).isEmpty
#guard ((Window.mk 1 (10^30)).gaps sparse).map endpoints ==
  [(1,10^12),(10^12+4,10^30)]

private def concurrent (n : Nat) :=
  let rows := layers.zipIdx.map fun (w,i) => (n / (3^i) % 3,[w])
  let plan := Window.bookingsBy () rows Prod.fst Prod.snd
  let budget : Capacity Nat := ⟨1,fun _ => 1⟩
  let ts := List.range 11
  let expected := fun t => (rows.map Prod.fst).eraseDups.filter fun k =>
    rows.any fun (id,ws) => id == k && ws.any (·.active t)
  let peak := (ts.map fun t => (expected t).length).max?.getD 0
  (ts.all fun t => Capacity.activeAt () plan t == expected t) &&
    budget.peak () plan == peak &&
    some (budget.peakTime () plan) == ts.find? (fun t => (expected t).length == peak)

#guard (List.range (3^7)).all concurrent

private def grouped := Window.bookingsBy true
  [("b",[]),("a",[Window.mk 1 3]),("b",[Window.mk 2 4,Window.mk 2 4]),
   ("a",[Window.mk 3 5]),("a",[Window.mk 2 4])] Prod.fst Prod.snd

#guard grouped.map (fun b => (b.task,endpoints b.slot)) == [("b",(2,4)),("a",(1,5))]
#guard Capacity.activeAt true grouped 2 == ["b","a"]
#guard Capacity.activeAt false grouped 2 == []
#guard Capacity.activeAt true grouped 5 == []
#guard (Window.bookingsBy () ([] : List (Nat × List Window)) Prod.fst Prod.snd).isEmpty

#guard Window.totalTicks ((List.range 100000).map fun i => ⟨2*i,2*i+1,by omega⟩) == 100000

end GamelibTest.Runs
