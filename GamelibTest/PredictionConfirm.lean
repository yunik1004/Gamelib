import Gamelib.Simulation.Prediction.Stream

namespace GamelibTest.PredictionConfirm
open Gamelib

-- A silent tick, a two-signal tick and a move disabled at zero.
private def game : Gamelib.System Nat Nat Nat where
  initial := 0
  step s a :=
    if a == 0 then some ⟨s,[]⟩
    else if a == 1 then some ⟨s+1,[s,s+1]⟩
    else if s == 0 then none else some ⟨s-1,[s]⟩

private def check (xs : List Nat) (start stop : Nat) : Bool :=
  match game.predict (xs.take start) (xs.drop start) with
  | .error _ => (game.replay xs).isNone
  | .ok p =>
    match p.confirmBefore stop with
    | .error (.confirmed i) => i == stop && stop < start
    | .error (.outOfRange i) => i == stop && xs.length < stop
    | .error _ => false
    | .ok (q,events) =>
      start ≤ stop && stop ≤ xs.length &&
      q.inputs == xs && q.confirmed.toList == xs.take stop && q.provisional == xs.drop stop &&
      q.output.state == p.output.state && q.output.signals == p.output.signals &&
      (game.replay (xs.take stop)).any fun expected =>
        expected.state == q.checkpoint.state &&
        expected.signals == q.checkpoint.signals &&
        events == expected.signals.drop p.checkpoint.signals.length &&
        (q.confirmBefore stop).toOption.any fun (_,again) => again.isEmpty

private def paths : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 =>
    let rest := paths n
    [0,1,2].flatMap fun a => rest.map (a :: ·)

#guard (paths 5).all fun xs =>
  (List.range 6).all fun start => (List.range 7).all (check xs start)
#guard check [] 0 0 && check [] 0 1

private def cycle : Bool :=
  let accepted := do
    let p ← game.predict [1] [1,1,2]
    let q ← p.correctMany [(1,0),(2,2),(3,1)]
    let (r,first) ← q.confirmBefore 3
    let s ← r.extend [2,1]
    let (t,second) ← s.confirmBefore 6
    let locked := match t.correct 5 0 with
      | .error (.confirmed 5) => true
      | _ => false
    return locked && first == [1] && second == [0,1,1,0,1] &&
      t.output.signals == [0,1] ++ first ++ second && t.forecast.signals.isEmpty &&
      t.confirmed.toList == [1,0,2,1,2,1] && t.provisional.isEmpty
  accepted.toOption == some true

#guard cycle

#guard ((game.predict [] (List.replicate 100000 1)).bind (·.confirmBefore 99999)).toOption.any
  fun (q,delta) => q.checkpoint.state == 99999 && delta.length == 199998 &&
    q.forecast.signals == [99999,100000] && q.provisional == [1]

-- A long event history followed by silent updates to the simulation state.
private def burst : Gamelib.System Nat Bool Nat where
  initial := 0
  step n play := some ⟨n+1,if play then List.range 100000 else []⟩

private def quiet : Bool :=
  let result := do
    let start ← burst.predict [true] (List.replicate 10000 false)
    let last ← (List.range 10000).foldlM (fun (p : burst.Prediction) i => do
      let (q,delta) ← p.confirmBefore (i+2)
      if delta.isEmpty && q.checkpoint.state == i+2 then pure q
      else throw (System.Prediction.Failure.rejected i false)) start
    return last.provisional.isEmpty && last.checkpoint.signals == List.range 100000
  result.toOption == some true

#guard quiet

end GamelibTest.PredictionConfirm
