import Gamelib.Simulation.Prediction.Journal

namespace GamelibTest.PredictionJournal
open Gamelib Gamelib.System.Prediction

private def game : Gamelib.System Nat Nat Nat where
  initial := 0
  step s a :=
    if a == 0 then some ⟨s, []⟩
    else if a == 1 then some ⟨s + 1, [s, s + 1]⟩
    else if s ≥ 2 then some ⟨s - 2, [s]⟩ else none

private def fails {α : Type} (result : Except (Failure Nat) α) (expected : Failure Nat) : Bool :=
  match result with
  | .error actual => actual == expected
  | .ok _ => false

-- Confirm a noisy tick, repeat the acknowledgement, then confirm a silent tick.
private def session : Except (Failure Nat) Bool := do
  let p ← game.predict [1] [1, 0, 1, 2]
  let (first, events) ← p.journal.confirmBefore 2
  let (same, repeated) ← first.confirmBefore 2
  let (j, silent) ← same.confirmBefore 3
  let extended ← j.extend [1]
  let revised ← extended.correctMany [(3, 2), (3, 0)]
  let partialLog := revised.toPrediction
  let (done, last) ← revised.confirmBefore 6
  let saved := done.toPrediction
  return events == [1, 2] && repeated.isEmpty && silent.isEmpty &&
    j.live.first == 3 && j.live.base == 2 &&
    fails (j.confirmBefore 2) (.confirmed 2) &&
    fails (j.confirmBefore 6) (.outOfRange 6) &&
    fails (j.extend [0, 2]) (.rejected 6 2) &&
    fails (j.correctMany [(3, 2)]) (.rejected 4 2) &&
    fails (j.correct 2 1) (.confirmed 2) &&
    fails (j.correctMany [(5, 0), (2, 1)]) (.outOfRange 5) &&
    fails (j.correctMany [(2, 1), (5, 0)]) (.confirmed 2) &&
    partialLog.confirmed == #[1, 1, 0] && partialLog.checkpoint.signals == [0, 1, 1, 2] &&
    partialLog.provisional == [0, 2, 1] && partialLog.forecast.signals == [2, 0, 1] &&
    last == [2, 0, 1] && saved.confirmed == #[1, 1, 0, 0, 2, 1] &&
    saved.provisional.isEmpty && saved.checkpoint.state == 1 &&
    saved.checkpoint.signals == [0, 1, 1, 2, 2, 0, 1] && saved.forecast.signals.isEmpty

#guard session.toOption == some true

private def release (j : Journal game) (tick : Nat) : Nat → Option (Journal game)
  | 0 => some j
  | n + 1 =>
    match j.confirmBefore (tick + 1) with
    | .ok (next, events) =>
      if events == [tick, tick + 1] then release next (tick + 1) n else none
    | .error _ => none

-- Materialize the confirmed history only once, after all single-tick releases.
private def longSession (n : Nat) : Bool :=
  (game.predict [] (List.replicate n 1)).toOption.any fun p =>
    (release p.journal 0 n).any fun j =>
      let saved := j.toPrediction
      j.live.first == n && j.live.base == n && j.live.provisional.isEmpty &&
      saved.confirmed.size == n && saved.checkpoint.state == n &&
      saved.checkpoint.signals == (List.range n).flatMap (fun i => [i, i + 1])

#guard longSession 100000

end GamelibTest.PredictionJournal
