import Gamelib.Simulation.Recording.Basic

open Gamelib Gamelib.System

private def game : Gamelib.System Nat Nat Nat :=
  ⟨0,fun s a => some ⟨s+a,[a,a]⟩⟩
private def start := game.clockedRecording (.byTick (·+1))

#guard start.prepare.state? 0 == some 0
#guard start.prepare.state? 5 == some 5

#guard (start.resume [⟨0,1⟩,⟨3,2⟩,⟨3,4⟩,⟨6,8⟩]).toOption.any fun r =>
  let reader := r.prepare
  (reader.frame? 4).any (fun f => f.tick == 3 && f.currentSignals == [2,2,4,4]) &&
  reader.state? 4 == some 11 && reader.state? 6 == some 21 &&
  (reader.fork? 3).any fun branch =>
    branch.latest.count == 3 && branch.state? 6 == some 13 &&
    (branch.resume [⟨3,1⟩]).toOption.any fun next =>
      next.prepare.state? 6 == some 14 && reader.state? 6 == some 21

#guard (start.resume [⟨3,1⟩,⟨2,1⟩]).toOption.isNone

example (r : game.Recording) (reader : Recording.Reader r) (t : Nat) :
    reader.fork? t = r.fork? t ∧ reader.state? t = r.state? t :=
  ⟨reader.fork_eq t,reader.state_eq t⟩

-- A second batch can replace the latest frame without losing its signals.
#guard (start.prepare.resume [⟨0,1⟩,⟨3,2⟩]).toOption.any fun ⟨first,reader⟩ =>
  (reader.resume [⟨3,4⟩,⟨6,8⟩]).toOption.any fun ⟨updated,after⟩ =>
    reader.state? 3 == some 6 && first.latest.count == 2 &&
    updated.latest.count == 4 && after.state? 6 == some 21 &&
    (after.frame? 3).any (fun f => f.currentSignals == [2,2,4,4]) &&
    (after.fork? 3).any (fun branch => branch.latest.count == 3) &&
    (after.resume []).toOption.any (fun pair => pair.2.state? 7 == some 22)

private def limited : Gamelib.System Nat Nat Nat :=
  ⟨4,fun s a => if a ≤ s then some ⟨s-a,[a]⟩ else none⟩

private def stops (x : Timed Nat Nat) (reason : Recording.Failure) :=
  (limited.recording.prepare.resume [⟨1,1⟩]).toOption.any fun ⟨_,reader⟩ =>
    match reader.resume [⟨2,1⟩,x,⟨3,0⟩] with
    | .error stop => stop.index == 2 && stop.input == x && stop.reason == reason &&
        reader.state? 2 == some 3
    | .ok _ => false

#guard stops ⟨2,3⟩ .rejected
#guard stops ⟨1,3⟩ (.rewind 2)

example (xs ys : Timeline Nat Nat) :
    start.prepare.resume (xs ++ ys) =
      (start.prepare.resume xs).bind (fun pair => pair.2.resume ys) :=
  start.prepare.resume_append xs ys

-- Update a reader after the caller has already accepted one input.
private def reuseAccepted : Bool :=
  let reader := start.prepare
  match h : start.resume [⟨2,3⟩] with
  | .error _ => false
  | .ok next =>
    let updated := reader.advance h
    next.latest.state == 5 && updated.state? 4 == some 7 && reader.state? 4 == some 4

#guard reuseAccepted

#guard (start.prepare.resume [⟨0,1⟩,⟨3,2⟩,⟨3,4⟩,⟨6,8⟩]).toOption.any fun ⟨_,original⟩ =>
  (original.forkIndexed? 4).any fun ⟨branch,reader⟩ =>
    branch.latest.count == 3 && reader.state? 6 == some 13 &&
    (reader.resume [⟨3,1⟩]).toOption.any fun ⟨_,updated⟩ =>
      (updated.frame? 3).any (fun f => f.currentSignals == [2,2,4,4,1,1]) &&
      updated.state? 6 == some 14 && original.state? 6 == some 21

example {S A E : Type} {g : Gamelib.System S A E} {c : Clock S}
    (r : Recording g c) (reader : Recording.Reader r) (xs : Timeline Nat A)
    (stop : Recording.Stop A) (failed : reader.resume xs = .error stop) :
    xs[stop.index - r.latest.count]? = some stop.input :=
  r.resume_error_input ((reader.resume_error_iff xs stop).mp failed)

private def checkOffset : Bool :=
  (limited.recording.resume [⟨0,1⟩,⟨0,1⟩]).toOption.any fun r =>
    let xs : Timeline Nat Nat := [⟨1,1⟩,⟨1,2⟩,⟨0,1⟩]
    match r.prepare.resume xs with
    | .error stop => stop.index == 3 && stop.reason == .rejected &&
        xs[stop.index - r.latest.count]? == some stop.input
    | .ok _ => false

#guard checkOffset
