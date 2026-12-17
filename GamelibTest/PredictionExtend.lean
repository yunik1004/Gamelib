import Gamelib.Simulation.Prediction.Extend

namespace GamelibTest.PredictionExtend
open Gamelib

private inductive Input where
  | charge | fire | reset
  deriving DecidableEq

private def game : Gamelib.System Nat Input Nat where
  initial := 0
  step n
    | .charge => some ⟨n+1,[0,n+1]⟩
    | .fire => if n > 0 then some ⟨n-1,[n]⟩ else none
    | .reset => some ⟨0,[]⟩

private abbrev Result := Except (Gamelib.System.Prediction.Failure Input) game.Prediction

private def view (res : Result) :=
  match res with
  | .ok p => Sum.inr (p.confirmed,p.checkpoint.state,p.checkpoint.signals,
      p.provisional,p.forecast.state,p.forecast.signals,p.output.signals)
  | .error e => Sum.inl e

private def base := game.predict [.charge] [.charge,.fire]
private def extended := base.bind (·.extend [.fire,.charge])

#guard view (base.bind (·.extend [])) == view base
#guard view extended == .inr (#[.charge],1,[0,1],
  [.charge,.fire,.fire,.charge],1,[0,2,2,1,0,1],[0,1,0,2,2,1,0,1])
#guard view ((game.predict [] []).bind (·.extend [.fire])) == .inl (.rejected 0 .fire)
#guard view (base.bind (·.extend [.fire,.fire,.reset])) == .inl (.rejected 4 .fire)
#guard view (extended.bind (·.extend [.reset,.fire,.charge])) == .inl (.rejected 6 .fire)
#guard view (extended.bind (·.extend [.charge,.fire])) ==
  view (base.bind (·.extend [.fire,.charge,.charge,.fire]))

-- A late correction can disable a newly appended input. A batch can replace both.
#guard view (extended.bind (·.correct 0 .reset)) == .inl (.confirmed 0)
#guard view (extended.bind (·.correct 2 .reset)) == .inl (.rejected 3 .fire)
#guard view (extended.bind (·.correct 4 .reset)) ==
  view (game.predict [.charge] [.charge,.fire,.fire,.reset])
#guard view (extended.bind (·.correctMany [(2,.reset),(3,.charge)])) ==
  view (game.predict [.charge] [.charge,.reset,.charge,.charge])

private def logs : Nat → List (List Input)
  | 0 => [[]]
  | n+1 =>
    let tails := logs n
    [Input.charge,.fire,.reset].flatMap fun a => tails.map (a :: ·)

-- Check all boundaries on accepted four-input logs, comparing checkpoints,
-- both signal segments and absolute rejection positions to full prediction.
private def compareAt (xs : List Input) (n : Nat) : Bool :=
  let confirmed := xs.take n
  let provisional := xs.drop n
  match game.predict confirmed provisional with
  | .error _ => (game.replay xs).isNone
  | .ok p => ((List.range 4).flatMap logs).all fun extra =>
    view (p.extend extra) == view (game.predict confirmed (provisional ++ extra))

#guard (logs 4).all fun xs => (List.range 5).all (compareAt xs)

-- A long checkpoint can serve many short alternatives. Inspect the provisional
-- segment directly to avoid rebuilding the complete signal log on each branch.
private def branches (n : Nat) : Bool :=
  match game.predict (List.replicate n .charge) [.fire] with
  | .error _ => false
  | .ok p => (List.range 10000).all fun i =>
    let a := if i%2 == 0 then Input.charge else .reset
    (p.extend [a]).toOption.any fun q =>
      q.confirmed.size == n && q.provisional == [.fire,a] &&
      q.forecast.signals == (if i%2 == 0 then [n,0,n] else [n])

#guard branches 100000

private def long := (game.predict [] [.charge]).bind (·.extend (List.replicate 100000 .charge))
#guard long.toOption.any fun p =>
  p.provisional.length == 100001 && p.forecast.state == 100001 &&
    p.forecast.signals.length == 200002 && p.forecast.signals.getLast? == some 100001

-- One provisional tick produces a large burst. A silent branch should only
-- pay for the short input log. Check the entire retained burst once.
private def quietBranches (n : Nat) : Bool :=
  let burst := List.range n
  let model : Gamelib.System Nat Nat Nat :=
    ⟨0,fun s a => some ⟨s+a,if a == 0 then burst else []⟩⟩
  match model.predict [] [0] with
  | .error _ => false
  | .ok p =>
    (p.extend [1]).toOption.any (fun q => q.forecast.signals == burst) &&
    (List.range 10000).all fun i =>
      (p.extend [i+1]).toOption.any fun q =>
        q.forecast.state == i+1 && q.provisional == [0,i+1] &&
          q.forecast.signals.head? == some 0

#guard quietBranches 100000

end GamelibTest.PredictionExtend
