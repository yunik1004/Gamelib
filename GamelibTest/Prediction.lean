import Gamelib.Simulation.Prediction

namespace GamelibTest.Prediction
open Gamelib

inductive Move where
  | hit | guardHeld | finish
  deriving DecidableEq, Repr

private def duel : Gamelib.System Nat Move Nat where
  initial := 0
  step combo
    | .hit => some ⟨combo+1,[combo,combo+1]⟩
    | .guardHeld => some ⟨0,[]⟩
    | .finish => if 2 ≤ combo then some ⟨0,[99]⟩ else none

-- An external checkpoint can use absolute ticks beyond the machine word size.
private def startTick : Nat := 2^70 + 17
private def resume := Gamelib.System.Prediction.simulateFrom duel 1 startTick

#guard (resume []).toOption.any fun c => c.state == 1 && c.signals == []
#guard (resume [.hit,.finish,.guardHeld,.hit]).toOption.any fun c =>
  c.state == 1 && c.signals == [1,2,99,0,1]
#guard (resume (List.replicate 100000 .hit)).toOption.any fun c =>
  c.state == 100001 && c.signals.length == 200000 &&
    c.signals.take 4 == [1,2,2,3] && c.signals.getLast? == some 100001

private def rejectedAt (inputs : List Move) (tick : Nat) : Bool :=
  match resume inputs with
  | .error (.rejected t .finish) => t == tick
  | _ => false

#guard rejectedAt (.finish :: List.replicate 99999 .hit) startTick
#guard rejectedAt (List.replicate 99999 .guardHeld ++ [.finish]) (startTick + 99999)

private abbrev Result := Except (Gamelib.System.Prediction.Failure Move) duel.Prediction
private def view (result : Result) :=
  match result with
  | .ok p => Sum.inr (p.inputs,p.output.state,p.output.signals)
  | .error e => Sum.inl e

private def predicted := duel.predict [.hit] [.hit,.hit]
#guard view predicted == .inr ([.hit,.hit,.hit],3,[0,1,1,2,2,3])
#guard view (predicted.bind (·.correct 0 .guardHeld)) == .inl (.confirmed 0)
#guard view (predicted.bind (·.correct 3 .guardHeld)) == .inl (.outOfRange 3)
#guard view (predicted.bind (·.correct 1 .finish)) == .inl (.rejected 1 .finish)
#guard view (predicted.bind (·.correct 1 .guardHeld)) == .inr ([.hit,.guardHeld,.hit],1,[0,1,0,1])
#guard view (predicted.bind (·.correct 2 .finish)) == .inr ([.hit,.hit,.finish],0,[0,1,1,2,99])
#guard view (predicted.bind (·.correct 2 .hit)) == view predicted
#guard view ((duel.predict [] []).bind (·.correct 0 .hit)) == .inl (.outOfRange 0)
#guard view ((duel.predict [] [.hit]).bind (·.correct 0 .guardHeld)) == .inr ([.guardHeld],0,[])
#guard view (duel.predict [.hit,.finish] []) == .inl (.rejected 1 .finish)
#guard view (duel.predict [.hit] [.guardHeld,.finish]) == .inl (.rejected 2 .finish)

-- A corrected earlier input can disable a previously legal later finisher.
private def landed := predicted.bind (·.correct 2 .finish)
#guard view (landed.bind (·.correct 1 .guardHeld)) == .inl (.rejected 2 .finish)
#guard view (landed.bind (·.correct 1 .hit)) == view landed

-- The checkpoint includes both signals at tick zero. Never send them twice.
private def fromSaved := duel.predictFrom #[.hit] ⟨1,[0,1]⟩ rfl [.hit,.hit]
#guard view fromSaved == view predicted
#guard (fromSaved.bind (·.correct 1 .guardHeld)).toOption.any fun p =>
  p.confirmed == #[.hit] && p.checkpoint.signals == [0,1] && p.forecast.signals == [0,1]

-- Compare every accepted four-tick prediction against full replay for every
-- prefix length, provisional tick and replacement, including rejected continuations.
private def paths : Nat → List (List Move)
  | 0 => [[]]
  | n+1 =>
    let rest := paths n
    [Move.hit,.guardHeld,.finish].flatMap fun a => rest.map (a :: ·)

private def compareAt (xs : List Move) (n : Nat) : Bool :=
  match duel.predict (xs.take n) (xs.drop n) with
  | .error _ => (duel.replay xs).isNone
  | .ok p => (List.range xs.length).all fun tick =>
    [Move.hit,.guardHeld,.finish].all fun replacement =>
      let next := p.correct tick replacement
      if tick < n then view next == .inl (.confirmed tick)
      else
        let change := xs.set tick replacement
        match next, duel.replay change with
        | .error (.rejected i a), none => tick ≤ i && change[i]? == some a
        | .ok q, some out =>
          q.inputs == change && q.output.state == out.state && q.output.signals == out.signals
        | _, _ => false

#guard (paths 4).all fun xs => (List.range 5).all (compareAt xs)

private def long := duel.predict [.hit] (List.replicate 100000 .hit)
#guard (long.bind (·.correct 100000 .guardHeld)).toOption.any fun p =>
  p.output.state == 0 && p.output.signals.length == 200000 && p.output.signals.getLast? == some 100000

-- Replacing the hit first would invalidate the finisher. Apply both edits before replay.
#guard view (landed.bind (·.correctMany [(1,.guardHeld),(2,.hit)])) ==
  .inr ([.hit,.guardHeld,.hit],1,[0,1,0,1])
#guard view (landed.bind (·.correctMany [(2,.hit),(1,.guardHeld)])) ==
  .inr ([.hit,.guardHeld,.hit],1,[0,1,0,1])
#guard view (landed.bind (·.correctMany [(1,.guardHeld),(1,.hit)])) == view landed
#guard view (landed.bind (·.correctMany [(1,.guardHeld),(2,.finish)])) ==
  .inl (.rejected 2 .finish)
#guard view (landed.bind (·.correctMany [(1,.finish),(3,.hit),(0,.hit)])) ==
  .inl (.outOfRange 3)
#guard view (landed.bind (·.correctMany [(0,.hit),(3,.hit)])) == .inl (.confirmed 0)
#guard view (landed.bind (·.correctMany [])) == view landed

private def edits : List (Nat × Move) :=
  (List.range 6).flatMap fun tick => [Move.hit,.guardHeld,.finish].map (tick,·)

-- Independent oracle: check bounds in packet order, patch the full log and start from zero.
private def comparePacket (xs : List Move) (n : Nat) : Bool :=
  match duel.predict (xs.take n) (xs.drop n) with
  | .error _ => (duel.replay xs).isNone
  | .ok p => edits.all fun a => edits.all fun b =>
    let actual := view (p.correctMany [a,b])
    if a.1 < n then actual == .inl (.confirmed a.1)
    else if xs.length ≤ a.1 then actual == .inl (.outOfRange a.1)
    else if b.1 < n then actual == .inl (.confirmed b.1)
    else if xs.length ≤ b.1 then actual == .inl (.outOfRange b.1)
    else actual == view (duel.predict [] ((xs.set a.1 a.2).set b.1 b.2))

#guard (paths 4).all fun xs => (List.range 5).all (comparePacket xs)

#guard (long.bind (·.correctMany ((List.range 100000).reverse.map fun i =>
    (i+1,.guardHeld)))).toOption.any fun p =>
  p.confirmed == #[.hit] && p.forecast.signals == [] && p.output.signals == [0,1] &&
    p.output.state == 0 && p.provisional.length == 100000

end GamelibTest.Prediction
