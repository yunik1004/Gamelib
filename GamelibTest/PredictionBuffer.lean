import Gamelib.Simulation.Prediction.Buffer

namespace GamelibTest.PredictionBuffer
open Gamelib Gamelib.System.Prediction

private def game : Gamelib.System Nat Nat Nat where
  initial := 0
  step s a :=
    if a == 99 then none
    else if a == 0 then some ⟨s, []⟩
    else some ⟨s + a, [s, s + a]⟩

private def rejected {α : Type} (result : Except (Failure Nat) α) (tick : Nat) : Bool :=
  match result with
  | .error e => e == .rejected tick 99
  | .ok _ => false

-- Retry a rejected batch from the previous buffer. Its successful prefix must disappear.
private def retry : Except (Failure Nat) Bool := do
  let p ← game.predict [2, 0] [3, 1]
  let start := p.compact.buffer
  let same ← start.extend []
  let b ← same.extend [4, 0]
  let next ← b.extend [2, 1]
  let saved := p.withBuffer next
  let j := p.journal
  let pending ← j.live.buffer.extend [4, 0, 2, 1]
  let (confirmed, events) ← (j.withBuffer pending).confirmBefore 6
  let log := confirmed.toPrediction
  return start.state == 6 && start.nextTick == 4 && same.toLive.provisional == [3, 1] &&
    b.state == 10 && b.nextTick == 6 && rejected (b.extend [5, 99, 0]) 7 &&
    next.state == 13 && next.nextTick == 8 &&
    saved.confirmed == #[2, 0] && saved.checkpoint.signals == [0, 2] &&
    saved.provisional == [3, 1, 4, 0, 2, 1] &&
    saved.forecast.signals == [2, 5, 5, 6, 6, 10, 10, 12, 12, 13] &&
    events == [2, 5, 5, 6, 6, 10] && log.confirmed == #[2, 0, 3, 1, 4, 0] &&
    log.checkpoint.signals == [0, 2, 2, 5, 5, 6, 6, 10] &&
    log.provisional == [2, 1] && log.forecast.signals == [10, 12, 12, 13] &&
    log.inputs == saved.inputs && log.output.signals == saved.output.signals

#guard retry.toOption == some true

private def appendTicks {l : Live game} (b : Buffer l) : Nat → Option (Buffer l)
  | 0 => some b
  | n + 1 =>
    match b.extend [1] with
    | .ok next => appendTicks next n
    | .error _ => none

-- Only the final read materializes the pending inputs and their signals.
private def longSession (origin n : Nat) : Bool :=
  (Live.start game origin 4 [1]).toOption.any fun l =>
    (appendTicks l.buffer n).any fun b =>
      let live := b.toLive
      b.nextTick == origin + n + 1 && b.state == n + 5 &&
      rejected (b.extend [0, 99]) (origin + n + 2) &&
      live.first == origin && live.base == 4 && live.forecast.state == n + 5 &&
      live.provisional == List.replicate (n + 1) 1 &&
      live.forecast.signals == (List.range (n + 1)).flatMap (fun i => [i + 4, i + 5])

#guard longSession (2 ^ 70) 100000

end GamelibTest.PredictionBuffer
