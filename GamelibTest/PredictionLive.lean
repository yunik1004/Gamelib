import Gamelib.Simulation.Prediction.Live

namespace GamelibTest.PredictionLive
open Gamelib Gamelib.System.Prediction

private def game : Gamelib.System Nat Nat Nat where
  initial := 0
  step s a :=
    if a == 0 then some ⟨s,[]⟩
    else if a == 1 then some ⟨s+1,[s,s+1]⟩
    else if s > 0 then some ⟨s-1,[s]⟩ else none

private def view (r : Except (Failure Nat) (Live game)) :=
  match r with
  | .error e => Sum.inl e
  | .ok l => Sum.inr (l.first,l.base,l.provisional,l.forecast.state,l.forecast.signals)

private def client := Live.start game 100 1 [1,2,0]
#guard view client == .inr (100,1,[1,2,0],1,[1,2,2])
#guard view (Live.start game 100 1 [2,2]) == .inl (.rejected 101 2)
#guard view (client.bind (·.extend [2,0,2])) == .inl (.rejected 105 2)
#guard view (client.bind (·.correct 100 2)) == .inl (.rejected 101 2)
#guard view (client.bind (·.correctMany [(100,2),(101,1)])) == .inr (100,1,[2,1,0],1,[1,0,1])
#guard view (client.bind (·.correctMany [(103,1),(99,2)])) == .inl (.outOfRange 103)
#guard view (client.bind (·.correctMany [(99,2),(103,1)])) == .inl (.confirmed 99)
#guard patch 100 #[3,4] [(99,7),(102,8)] == [3,4]
#guard patch 100 #[3,4] [(101,5),(100,6),(101,7)] == [6,7]

private def cycle : Bool :=
  let result := do
    let live ← client
    let (first,events) ← live.confirmBefore 102
    let (same,empty) ← first.confirmBefore 102
    let corrected ← same.correct 102 1
    let longer ← corrected.extend [0,2]
    let (done,last) ← longer.confirmBefore 105
    return events == [1,2,2] && empty.isEmpty && first.provisional == [0] &&
      view (same.correct 101 1) == Sum.inl (Failure.confirmed 101) &&
      last == [1,2,2] && done.first == 105 && done.base == 1 &&
      done.provisional.isEmpty && done.forecast.signals.isEmpty
  result.toOption == some true
#guard cycle

private def check (p : game.Prediction) (stop : Nat) : Bool :=
  match p.confirmBefore stop, p.compact.confirmBefore stop with
  | .error e, .error f => e == f
  | .ok (q,x), .ok (l,y) =>
    x == y && view (.ok q.compact) == view (.ok l) &&
    view (Live.start game stop l.base l.provisional) == view (.ok l) &&
    view (l.extend [0,2]) == view ((q.extend [0,2]).map compact) &&
    (List.range 7).all fun i =>
      let edits := [(stop,2),(i,1),(stop,0)]
      view (l.correctMany edits) == view ((q.correctMany edits).map compact)
  | _, _ => false

private def paths : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 =>
    let rest := paths n
    [0,1,2].flatMap fun a => rest.map (a :: ·)

#guard (paths 5).all fun xs => (List.range 6).all fun i =>
  match game.predict (xs.take i) (xs.drop i) with
  | .error _ => (game.replay xs).isNone
  | .ok p => (List.range 7).all (check p)

-- The absolute tick can exceed machine-sized integers. Every tick emits two signals.
private def long : Bool :=
  let start := 10^24
  let result := do
    let l ← Live.start game start 0 (List.replicate 100000 1)
    let done ← (List.range 100000).foldlM (fun (q : Live game) i => do
      let (next,events) ← q.confirmBefore (start+i+1)
      if events == [i,i+1] then pure next else throw (Failure.rejected i 1)) l
    return done.base == 100000 && done.first == start+100000 &&
      done.provisional.isEmpty && done.forecast.signals.isEmpty
  result.toOption == some true

#guard long

-- Confirm the entire pending segment in one call in both representations.
#guard
  let path := List.replicate 100000 1
  let result := do
    let p ← game.predict [1,0] path
    let (q,events) ← p.confirmBefore 100002
    let (next,liveEvents) ← p.compact.confirmBefore 100002
    let (_,again) ← next.confirmBefore 100002
    return q.confirmed.size == 100002 && q.provisional.isEmpty &&
      q.checkpoint.state == 100001 && q.checkpoint.signals == [0,1] ++ events &&
      next.first == 100002 && next.base == q.checkpoint.state &&
      next.provisional.isEmpty && next.forecast.signals.isEmpty && again.isEmpty &&
      events == p.forecast.signals && events == liveEvents && events.length == 200000
  result.toOption == some true
end GamelibTest.PredictionLive
