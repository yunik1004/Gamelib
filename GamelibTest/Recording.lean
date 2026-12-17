import Gamelib.Simulation.ClockCues
import Gamelib.Simulation.Recording
import Gamelib.Time.Recharge

namespace GamelibTest.Recording
open Gamelib

private def game : Gamelib.System Nat Nat Nat :=
  ⟨0,fun s a => if a = 0 then none else some ⟨s+a,[s,a,s+a]⟩⟩

private def path : Timeline Nat Nat := [⟨0,1⟩,⟨3,2⟩,⟨3,4⟩,⟨7,5⟩]
private def run := game.recording.resume path

#guard run.toOption.any fun r =>
  r.latest.inputs == path && r.latest.state == 12 && r.latest.count == 4 &&
  (r.frame? 2).any (fun f => f.state == 1 && f.count == 1) &&
  (r.index.snapshot? 3).any (fun f => f.state == 7 && f.count == 3 &&
    f.signals == [⟨0,0⟩,⟨0,1⟩,⟨0,1⟩,⟨3,1⟩,⟨3,2⟩,⟨3,3⟩,⟨3,3⟩,⟨3,4⟩,⟨3,7⟩]) &&
  (r.fork? 5).any fun branch =>
    (branch.resume [⟨3,6⟩]).toOption.any fun changed =>
      changed.latest.state == 13 && changed.latest.count == 4 &&
      changed.latest.inputs == path.take 3 ++ [⟨3,6⟩] &&
      (changed.frame? 7).any (fun f => f.state == 13)

#guard run.toOption.any fun r =>
  match r.resume [⟨7,2⟩,⟨8,0⟩,⟨9,2⟩], r.resume [⟨6,0⟩] with
  | .error a, .error b => a == ⟨5,⟨8,0⟩,.rejected⟩ && b == ⟨4,⟨6,0⟩,.rewind 7⟩
  | _, _ => false

-- Recompute each frame from a prefix of the original input stream.
#guard (List.range 5).all fun stride =>
  let inputs := (List.range 30).map fun i => Timed.mk (i * stride / 3) (i+1)
  (game.recording.resume inputs).toOption.any fun r =>
    let idx := r.index
    (List.range 45).all fun t =>
      let taken := inputs.filter (·.atTime ≤ t)
      (idx.snapshot? t).any fun f =>
        (game.replay (taken.map Timed.event)).any fun result =>
          f.state == result.state && f.count == taken.length && f.inputs == taken &&
          f.signals.map Timed.event == result.signals

#guard let inputs := (List.range 100000).map fun i => Timed.mk (i/2) 1
  (game.recording.resume inputs).toOption.any fun r =>
    r.latest.state == 100000 && r.latest.signals.length == 300000 &&
    (r.fork? 0).any (fun branch => branch.latest.count == 2)

private def pool : Recharge := ⟨2,3,by decide⟩

private def charges : Gamelib.System pool.State Nat Nat :=
  ⟨pool.full,fun s n => (s.spend? n).map fun after => ⟨after,[after.available]⟩⟩

private def recharge := Gamelib.System.Clock.recharge pool

private def timed := charges.clockedRecording recharge

#guard match timed.resume [⟨0,2⟩,⟨2,1⟩] with
  | .error stop => stop == ⟨1,⟨2,1⟩,.rejected⟩
  | _ => false

#guard match timed.resume [⟨0,2⟩,⟨3,1⟩,⟨3,1⟩] with
  | .error stop => stop == ⟨2,⟨3,1⟩,.rejected⟩
  | _ => false

#guard (timed.resume [⟨0,2⟩,⟨3,1⟩,⟨9,2⟩]).toOption.any fun r =>
  r.latest.signals == [⟨0,0⟩,⟨3,0⟩,⟨9,0⟩] &&
  (r.state? 8).map Recharge.State.debt == some 1 &&
  (r.state? 9).map Recharge.State.debt == some 6 &&
  (r.state? (10^12)).map Recharge.State.available == some 2 &&
  (r.fork? 5).any fun branch =>
    (branch.state? 9).map Recharge.State.available == some 2 &&
    (branch.resume [⟨6,1⟩]).toOption.any fun changed =>
      (changed.state? 9).map Recharge.State.available == some 1

-- Compare direct jumps to single-tick updates across ties, failures and idle gaps.
private def single := charges.clockedRecording (.byTick (fun s => s.advance 1))

#guard (List.range 10).all fun first =>
  (List.range 10).all fun second =>
    (List.range 3).all fun amount =>
      let xs := [Timed.mk 0 2,⟨first,amount⟩,⟨first+second,1⟩]
      match timed.resume xs, single.resume xs with
      | .error a, .error b => a == b
      | .ok a, .ok b =>
        let read := a.stateReader
        a.latest.signals == b.latest.signals &&
          (List.range 25).all fun t =>
            (read t).map Recharge.State.debt == (b.state? t).map Recharge.State.debt
      | _, _ => false

private def restored (_ : Nat) (before after : pool.State) : List Nat :=
  if before.available < after.available then [after.available] else []

#guard (timed.resume [⟨0,2⟩,⟨3,1⟩,⟨9,1⟩,⟨9,1⟩]).toOption.any fun r =>
  let read := r.signalReader restored
  read 0 10 == [⟨0,.inr 0⟩,⟨3,.inl 1⟩,⟨3,.inr 0⟩,⟨6,.inl 1⟩,
    ⟨9,.inl 2⟩,⟨9,.inr 1⟩,⟨9,.inr 0⟩] &&
  read 10 16 == [⟨12,.inl 1⟩,⟨15,.inl 2⟩] &&
  read (10^12) (10^12+4) == [] &&
  (r.fork? 6).any fun early =>
    early.signalReader restored 6 16 == [⟨6,.inl 1⟩,⟨9,.inl 2⟩]

#guard run.toOption.any fun r =>
  let read := r.signalReader fun t _ _ => [t,t]
  read 0 1 == [⟨0,.inr 0⟩,⟨0,.inr 1⟩,⟨0,.inr 1⟩] &&
  read 3 4 == [⟨3,.inl 3⟩,⟨3,.inl 3⟩,⟨3,.inr 1⟩,⟨3,.inr 2⟩,⟨3,.inr 3⟩,
    ⟨3,.inr 3⟩,⟨3,.inr 4⟩,⟨3,.inr 7⟩] &&
  read 3 3 == [] && read 4 2 == []

-- Each tick's passive signals come from the prior state before applying inputs.
#guard (List.range 6).all fun delay =>
  (single.resume [⟨0,1⟩,⟨delay,1⟩,⟨delay+4,1⟩]).toOption.any fun r =>
    let read := r.signalReader restored
    (List.range 17).all fun a =>
      (List.range 17).all fun b =>
        let expected := (List.range' a (b-a)).flatMap fun t =>
          let prior := (r.state? (t-1)).getD pool.full
          let signals := if t == 0 then [] else restored t prior (prior.advance 1)
          (signals.map (fun n => Timed.mk t (Sum.inl n))) ++
            (r.latest.signals.filter (·.atTime == t)).map (fun e => Timed.mk t (Sum.inr e.event))
        read a b == expected

#guard (timed.resume [⟨0,2⟩]).toOption.any fun r =>
  r.signalReader restored 1 100001 == [⟨3,.inl 1⟩,⟨6,.inl 2⟩]

private def forecast := (Gamelib.System.Clock.Cues.restored pool).forecast

#guard (timed.resume [⟨0,2⟩,⟨3,1⟩,⟨10^12,1⟩]).toOption.any fun r =>
  let read := r.sparseReader restored forecast
  read 0 (10^12+4) ==
    [⟨0,.inr 0⟩,⟨3,.inl 1⟩,⟨3,.inr 0⟩,⟨6,.inl 1⟩,⟨9,.inl 2⟩,
      ⟨10^12,.inr 1⟩,⟨10^12+3,.inl 2⟩] &&
  read 10 (10^12) == []

#guard (List.range 8).all fun delay =>
  (timed.resume [⟨0,1⟩,⟨delay,1⟩,⟨delay+4,1⟩]).toOption.any fun r =>
    let reader := r.prepare
    let sparse := reader.sparseSignals restored forecast
    let dense := reader.signals restored
    (List.range 19).all fun a =>
      (List.range 19).all fun b =>
        sparse a b == dense a b && dense a b == r.signalReader restored a b

-- An early estimate still makes progress and preserves ties and duplicates.
private def pulse (t : Nat) (_ _ : Nat) := [t,t]
private def early : Gamelib.System.Recording.Forecast .idle pulse where
  next t _ := some t
  quiet t s d h := by simp at h; omega

#guard run.toOption.any fun r =>
  let sparse := r.sparseReader pulse early
  sparse 0 20 == r.signalReader pulse 0 20 &&
  (sparse 10 100010).length == 200000

end GamelibTest.Recording
