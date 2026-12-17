import Gamelib.Presentation.Particles
import Gamelib.Presentation.Markers

namespace GamelibTest.Particles
open Gamelib Particle

private def sparks : Emitter String where
  id := "sparks"
  start := 2
  lifetime := 3
  burst := 4
  duration := 6
  count := 3
  period := 2

private def haze : Emitter String where
  id := "haze"
  start := 4
  lifetime := 2
  burst := 3

private def cost (name : String) := if name == "haze" then 2 else 1
private def scene := [sparks,haze]

#guard (List.range 11).map sparks.births == [0,0,5,2,1,2,1,2,0,0,0]
#guard (List.range 11).map sparks.live == [0,0,5,7,8,5,4,5,3,2,0]
#guard peak scene cost == (4,14)
#guard firstOverload scene cost 6 == some 3
#guard firstOverload scene cost 13 == some 4
#guard firstOverload scene cost 14 == none
#guard peak [haze,haze] cost == (4,12)
#guard peak [sparks] (fun _ => 0) == (0,0)
#guard peak [] cost == (0,0)
#guard firstOverload [] cost 0 == none
#guard (Capacity.activeAt () (schedule scene) 5).map (fun b => (b.source,b.count)) ==
  [("sparks",2),("sparks",1),("sparks",2),("haze",3)]

private def sparse : Emitter Unit where
  id := ()
  start := 10^40
  lifetime := 10^20
  burst := 10^50
  duration := 2*10^30
  count := 1
  period := 10^30

#guard sparse.bookings.map (fun b => (b.slot.start,b.task.count)) ==
  [(10^40,10^50),(10^40+10^30-1,1),(10^40+2*10^30-1,1)]
#guard peak [sparse] (fun _ => 2) == (10^40,2*10^50)

-- Carry the fractional remainder forward one tick at a time. Store each
-- particle's expiration explicitly to check both count and release order.
private def reference (e : Emitter Nat) : List (Nat × Nat) := Id.run do
  let mut rem := e.phase % e.period
  let mut ends : List Nat := []
  let mut samples := []
  for t in [:12] do
    ends := ends.filter (fun stop => t < stop)
    let mut n := if t == e.start then e.burst else 0
    if e.start ≤ t && t < e.start + e.duration then
      rem := rem + e.count
      n := n + rem / e.period
      rem := rem % e.period
    ends := List.replicate n (t+e.lifetime) ++ ends
    samples := (n,ends.length) :: samples
  return samples.reverse

private def check (duration count period phase life burst : Nat) :=
  let e : Emitter Nat :=
    { id := 0, start := 2, lifetime := life+1, positive := by omega,
      duration, count, period := period+1, valid := by omega, phase, burst }
  let samples := reference e
  let births := samples.zipIdx.filterMap fun ((n,_),t) => if n == 0 then none else some (t,n)
  let counts := samples.map Prod.snd
  let top := counts.max?.getD 0
  let price := fun _ : Nat => 1
  (List.range 12).map (fun t => (e.births t,e.live t)) == samples &&
    e.bookings.map (fun b => (b.slot.start,b.task.count)) == births &&
    peak [e] price == (counts.idxOf top,top) &&
    firstOverload [e] price 3 == counts.findIdx? (· > 3)

#guard (List.range 6).all fun duration => (List.range 5).all fun count =>
  (List.range 4).all fun period => [0,1,5].all fun phase => (List.range 3).all fun life =>
    [0,3].all (check duration count period phase life)

example {E I : Type} (w : Window) (cues : Timeline Nat E) (make : E → List (Emitter I))
    (a b c : Nat) (ab : a ≤ b) (bc : b ≤ c) :
    trigger make (w.loopEvents cues a b) ++ trigger make (w.loopEvents cues b c) =
      trigger make (w.loopEvents cues a c) := by
  rw [← trigger_append, w.loopEvents_append cues a b c ab bc]

private def loop : Window := ⟨0,3,by decide⟩
private def markers : Timeline Nat Bool := [⟨1,true⟩,⟨1,false⟩,⟨1,true⟩]
private def templates (hit : Bool) := if hit then [sparks,haze] else []
private def triggered := trigger templates (loop.loopEvents markers 0 8)

#guard triggered.map Emitter.start == [3,5,3,5,6,8,6,8,9,11,9,11]
#guard (stopAt triggered 8).map Emitter.start == [3,5,3,5,6,6]
#guard (stopAt triggered 0).isEmpty
#guard (sparks.stopAt 2).births 2 == 0
#guard ((sparks.shift (10^50)).stopAt (10^50+3)).live (10^50+4) == 5
#guard ((sparks.shift (10^50)).stopAt (10^50+3)).live (10^50+5) == 0

-- Count each surviving birth in local time, including both copies of the marker.
private def cueReference (cut t : Nat) :=
  ([1,4,7].map fun offset =>
    ([sparks,haze].map fun e =>
      ((List.range (t+1)).map fun b =>
        if offset+b < cut ∧ offset+b ≤ t ∧ t < offset+b+e.lifetime
        then 2 * e.births b else 0).sum).sum).sum

#guard (List.range 17).all fun cut => (List.range 20).all fun t =>
  loadAt (stopAt triggered cut) (fun _ => 1) t == cueReference cut t

-- A second cancellation cannot restart emission or shorten a particle's lifetime.
#guard (List.range 17).all fun a => (List.range 17).all fun b =>
  let twice := stopAt (stopAt triggered a) b
  (List.range 20).all fun t =>
    loadAt twice (fun _ => 1) t == cueReference (min a b) t

#guard loadAt (List.replicate 100000 ({id := 2, start := 0, lifetime := 1, burst := 1} :
  Emitter Nat)) id 0 == 200000

end GamelibTest.Particles
