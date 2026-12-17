import Gamelib.Interaction.Feedback
import Gamelib.Interaction.Loop
import Gamelib.Interaction.HoldConfirm

open Gamelib Gamelib.HoldConfirm

private def widget (id x : Nat) : Widget Nat Nat Unit Unit :=
  { id, frame := ⟨x,0,10,10⟩, handle := fun _ _ => none }
private def panel : Panel Nat Nat Unit Unit :=
  ⟨⟨0,0,20,10⟩,[{ widget 0 0 with visible := (· != 1), enabled := (· != 2) },
    widget 1 10,{widget 2 5 with visible := (· == 3), enabled := fun _ => false }]⟩

private def config (_ : Nat) : Hold := {delay := 6, period := some ⟨1,by decide⟩}
private def frame (t : Nat) (down : List Nat) (x := 1) (ctx := 0) :
    Timed Nat (Frame Nat Nat) :=
  ⟨t,panelFrame panel ctx down fun k =>
    if ctx == 4 then none else if k == 0 then some (.inl (x,1)) else some (.inr 1)⟩
private def start := frame 2 [0]
private def play := (system (K := Nat) config).replay
private def events (xs : Timeline Nat (Frame Nat Nat)) := (play xs).map (·.signals)

#guard (play [start,frame 2 []]).isSome
#guard (play [start,frame 1 []]).isNone
#guard (play [start,frame 4 [0]]).any fun r => progress config r.state == 1/3
#guard (List.range 6).all fun n =>
  (play [start,frame (2+n) [0]]).any fun r => progress config r.state == Ramp.fraction 6 n
#guard (play [start,frame 8 [0]]).any fun r => progress config r.state == 0
#guard events [start,frame 7 []] == some []
#guard events [start,frame 8 []] == some [⟨8,0,0⟩]
#guard events [start,frame 8 [] 10] == some []
#guard events [start,frame 9 [0],frame 100 [0],frame 101 []] == some [⟨9,0,0⟩]
#guard events [start,frame 8 [0] 1 1] == some []
#guard events [start,frame 8 [0] 1 2] == some []
#guard events [start,frame 8 [0] 6 3] == some []
#guard events [start,frame 8 [0] 1 4,frame 20 [0]] == some []
#guard events [start,frame 4 [0] 10,frame 5 [0],frame 40 [0]] == some []
#guard events [start,frame 4 [0] 10,frame 5 [],frame 6 [0],frame 12 [0]] ==
  some [⟨12,0,0⟩]
#guard events [frame 0 [1,0],frame 6 [0,1],frame 7 [0],frame 15 [0]] ==
  some [⟨6,1,1⟩]
#guard events [start,frame 6 [0,1],frame 8 [0,1]] == some [⟨8,0,0⟩]
#guard events [start,frame 1 []] == none

#guard (List.range 10).all fun elapsed =>
  (List.range 5).all fun ctx =>
    (List.range 21).all fun x =>
      let accepted := elapsed ≥ 6 && x < 10 && (ctx == 0 || (ctx == 3 && x < 5))
      events [start,frame (2+elapsed) [] x ctx] ==
        some (if accepted then [⟨2+elapsed,0,0⟩] else [])

private def restart : System Nat (Timed Nat (Nat × Nat)) Nat where
  initial := 0
  step n e := if e.atTime < 10 then none else some ⟨n+1,[e.atTime]⟩

private def menu := (system (K := Nat) config).pipe
  (restart.withFeedback 0 fun count _ e result =>
    if result.isNone then ⟨count+1,[e.atTime]⟩ else ⟨count,[]⟩)

private def held := [start,frame 8 [0],frame 10 [0],frame 30 [0]]
#guard (((system config).pipe restart).replay held).isNone
#guard (menu.replay held).any fun out =>
  out.state.1.pending.isNone && out.state.2 == (0,1) && out.signals == [.inr 8]
#guard (menu.replay (held ++ [frame 31 [],frame 32 [0],frame 38 []])).any fun out =>
  out.state.2 == (1,1) && out.signals == [.inr 8,.inl 38]
#guard (menu.replay (held ++ [frame 29 []])).isNone

private def ring (n : Nat) (xs : Timeline Nat (Frame Nat Nat)) :=
  (play xs).bind fun out => indicator config n out.state

#guard ring 4 [start] == some (0,4)
#guard ring 4 [start,frame 4 [0]] == some (1,5)
#guard ring 4 [start,frame 7 [0]] == some (3,8)
#guard ring 4 [start,frame 8 [0]] == none
#guard ring 4 [start,frame 4 [0] 10] == none
#guard ring 0 [start] == some (0,8)
#guard ring 12 [start,frame 3 [0]] == some (2,4)
#guard (Hold.mk 1000000000 none (by decide)).nextSample 3 0 == 333333334

-- Count thresholds crossed and scan future ticks independently of division.
#guard (List.range 12).all fun d =>
  let h : Hold := {delay := d+1, positive := Nat.succ_pos _}
  (List.range 17).all fun n =>
    let count := fun t => ((List.range n).filter fun i => (i+1)*h.delay ≤ t*n).length
    (List.range h.delay).all fun t =>
      h.filled n t == count t &&
      some (h.nextSample n t) == (List.range (h.delay+1)).find? fun u =>
        u == h.delay || count t < count u

private def controller := system (K := Nat) config
private def hum := controller.trackLoop State.pending
private def first : Capture Nat Nat := ⟨0,0,2⟩
private def second : Capture Nat Nat := ⟨1,1,4⟩
private def handoff := [start,frame 3 [0],frame 4 [1],frame 10 []]
private def sound : Timeline Nat (LoopCommand (Capture Nat Nat)) :=
  [⟨2,.start first⟩,⟨4,.stop first⟩,⟨4,.start second⟩,⟨10,.stop second⟩]

#guard controller.auditLoop State.pending handoff sound == .matched none
#guard controller.auditLoop State.pending [start] [⟨2,.start first⟩] == .matched (some first)
#guard controller.auditLoop State.pending handoff sound.dropLast ==
  .mismatch ⟨3,some ⟨10,.stop second⟩,none⟩
#guard controller.auditLoop State.pending handoff [⟨2,.start first⟩,⟨4,.start second⟩] ==
  .mismatch ⟨1,some ⟨4,.stop first⟩,some ⟨4,.start second⟩⟩
#guard controller.auditLoop State.pending [start,frame 1 []] [] == .invalidInput
#guard controller.auditLoop State.pending [start,frame 4 [0] 1 4] [⟨2,.start first⟩,⟨5,.stop first⟩] ==
  .mismatch ⟨1,some ⟨4,.stop first⟩,some ⟨5,.stop first⟩⟩
#guard (hum.replay held).any fun out => out.signals == [⟨2,.start first⟩,⟨8,.stop first⟩]
#guard LoopCommand.step (some first) (Timed.mk 3 (.start first)) == none
#guard LoopCommand.step (some first) (Timed.mk 3 (.stop second)) == none
#guard LoopCommand.step none (Timed.mk 3 (.stop first)) == none

private def combined := controller.withLoop State.pending
#guard (combined.replay held).any fun out =>
  out.signals == [.inr ⟨2,.start first⟩,.inr ⟨8,.stop first⟩,.inl ⟨8,0,0⟩]
#guard (combined.replay [start,frame 4 [0] 1 4]).any fun out =>
  out.signals == [.inr ⟨2,.start first⟩,.inr ⟨4,.stop first⟩]
#guard (combined.replay [start,frame 1 []]).isNone

-- A single frame can emit multiple game events between two loop commands.
private def switcher : System (Option Nat) (Timed Nat Nat) Nat where
  initial := some 0
  step _ f := some ⟨some f.event,[1,2]⟩

#guard ((switcher.withLoop id).replay [⟨7,1⟩,⟨7,1⟩]).any fun out =>
  out.signals == [.inr ⟨7,.stop 0⟩,.inl 1,.inl 2,.inr ⟨7,.start 1⟩,.inl 1,.inl 2]

-- Four input frames with idle, two owners, overlapping presses or focus loss.
#guard (List.range (5^4)).all fun code =>
  let frames := (List.range 4).map fun i =>
    match code / 5^i % 5 with
    | 0 => frame (3*i) []
    | 1 => frame (3*i) [0]
    | 2 => frame (3*i) [1]
    | 3 => frame (3*i) [0,1]
    | _ => frame (3*i) [0] 1 4
  match hum.replay frames, play frames, combined.replay frames with
  | some out, some actual, some both =>
    both.state == actual.state && both.signals.filterMap Sum.getLeft? == actual.signals &&
      both.signals.filterMap Sum.getRight? == out.signals && out.state == actual.state &&
      out.signals.foldlM LoopCommand.step none == some actual.state.pending
  | _, _, _ => false

-- The sound follows the owner, the ring follows the widget and haptics can be disabled.
private def channelKey (s : State Nat Nat) (channel : Nat) :=
  match channel with
  | 0 => s.pending.map Capture.owner
  | 1 => s.pending.map Capture.widget
  | _ => none

private def effects := controller.withLoops [1,0,1,2] channelKey
#guard (effects.replay held).any fun out =>
  out.signals == [.inr (1,⟨2,.start 0⟩),.inr (0,⟨2,.start 0⟩),
    .inr (1,⟨8,.stop 0⟩),.inr (0,⟨8,.stop 0⟩),.inl ⟨8,0,0⟩]
#guard (effects.replay [start,frame 1 []]).isNone
#guard ((controller.withLoops [] channelKey).replay held).any fun out =>
  out.signals == [.inl ⟨8,0,0⟩]

-- Each of three channels can be silent, playing key zero or playing key one.
private def bank : System Nat (Timed Nat Nat) Nat where
  initial := 0
  step _ f := some ⟨f.event,[7,8]⟩

private def keyAt (code c : Nat) : Option Nat :=
  match code / 3^c % 3 with
  | 0 => none
  | n+1 => some n

private def allChannels := bank.withLoops [2,0,2,1,0] keyAt
#guard (List.range 27).all fun src => (List.range 27).all fun dst =>
  (allChannels.runFrom src [⟨5,dst⟩]).any fun out =>
    let changed := [2,0,1].filter fun c => keyAt src c != keyAt dst c
    let commands := fun n (op : Nat → LoopCommand Nat) =>
      changed.filterMap fun c => (keyAt n c).map fun k =>
        Sum.inr (α := Nat) (c,Timed.mk (5 : Nat) (op k))
    out.state == dst &&
      out.signals == commands src .stop ++ [.inl 7,.inl 8] ++ commands dst .start &&
      [0,1,2].all fun c =>
        out.signals.filterMap (LoopCommand.select c) ==
          LoopCommand.between 5 (keyAt src c) (keyAt dst c)

#guard ((bank.withLoops [1] keyAt).replay [⟨0,1⟩,⟨1,2⟩]).any fun out =>
  (out.signals.filterMap (LoopCommand.select 0)).isEmpty &&
    out.signals.filterMap Sum.getLeft? == [7,8,7,8]
