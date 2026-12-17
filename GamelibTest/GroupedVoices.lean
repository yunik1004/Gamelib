import Gamelib.Time.VoiceStealing.Grouped

namespace GamelibTest.GroupedVoices
open Gamelib Gamelib.VoicePool

private def policy (total even odd : Nat) : Grouped Nat Bool where
  pool := ⟨total,fun _ old => if old.task == 3 then none else some old.task⟩
  group task := task % 2 == 0
  limit group := if group then even else odd

private def voice (i task : Nat) : Voice Nat := ⟨i,task,⟨0,5,by decide⟩⟩
private def active := [voice 0 0,voice 1 1]
private def next := voice 2 3

#guard (policy 3 2 1).count active true == 1
#guard (policy 3 2 1).count active false == 1
#guard (policy 3 2 1).admit active next == ([voice 0 0,next],some (voice 1 1))
#guard (policy 2 2 1).admit active next == ([voice 0 0,next],some (voice 1 1))
#guard (policy 2 2 2).admit active next == ([voice 1 1,next],some (voice 0 0))
#guard (policy 3 2 2).admit active next == (active ++ [next],none)
#guard (policy 2 2 0).admit [voice 0 0] next == ([voice 0 0],some next)
#guard (policy 0 2 2).admit [] next == ([],some next)

-- A protected incumbent cannot force a victim from another group.
private def protectedPair := [voice 0 0,voice 1 3]
#guard (policy 2 2 1).admit protectedPair next == (protectedPair,some next)
#guard (policy 3 2 1).admit protectedPair next == (protectedPair,some next)

-- Equal scores in different groups must not remove the wrong voice.
private def tied : Grouped Nat Bool := { policy 2 2 1 with pool := ⟨2,fun _ _ => some 0⟩ }
#guard tied.admit active next == ([voice 0 0,next],some (voice 1 1))

private def clip (task : Nat) : Booking Bool Nat := ⟨true,task,⟨0,5,by decide⟩⟩
private def sounds : List (Booking Bool Nat) :=
  [⟨true,1,⟨5,8,by decide⟩⟩,clip 1,⟨false,3,⟨0,8,by decide⟩⟩,clip 1,clip 3,clip 1,clip 0]
private def trace := (policy 2 1 1).frames (prepare true sounds)

#guard trace.map (fun f => f.lost.map Voice.index) == [[1,3,5],[]]
#guard (snapshot trace 4).map Voice.index == [4,6]
#guard (snapshot trace 5).map Voice.index == [0]
#guard (snapshot trace 8).isEmpty
#guard ((policy 2 1 1).durations true sounds).map (fun (v,n) => (v.index,n)) ==
  [(0,3),(1,0),(3,0),(4,5),(5,0),(6,5)]
#guard ((policy 2 0 0).durations true sounds).map Prod.snd == [0,0,0,0,0,0]

private def missing (need : Voice Nat → Nat) :=
  ((policy 2 1 1).shortfalls true sounds need).map (fun (v,n) => (v.index,n))

-- Booking 0 starts last and plays for exactly three ticks. Booking 5 is
-- rejected at its start because the protected voice already owns its group.
#guard missing (fun _ => 0) == []
#guard missing (fun v => if v.index == 5 then 1 else 0) == [(5,0)]
#guard missing (fun _ => 3) == [(1,0),(3,0),(5,0)]
#guard missing (fun _ => 4) == [(0,3),(1,0),(3,0),(5,0)]

-- A local eviction ends one clip early. Its replacement expires exactly
-- when the next request from the same group arrives.
private def staggered : List (Booking Bool Nat) :=
  [clip 0,clip 1,⟨true,3,⟨2,4,by decide⟩⟩,⟨true,1,⟨4,7,by decide⟩⟩]
#guard ((policy 3 2 1).durations true staggered).map Prod.snd == [5,2,2,3]
#guard ((policy 3 2 1).frames (prepare false staggered)).isEmpty

private def gap := (policy 1 1 1).frames (prepare true
  [clip 3,⟨true,1,⟨8,10,by decide⟩⟩])
#guard (snapshot gap 4).map Voice.index == [0]
#guard (snapshot gap 6).isEmpty
#guard (snapshot gap 8).map Voice.index == [1]

-- All arrivals share a tick. Track original indices directly and use a stable
-- score sort to select the oldest eligible victim, keeping duplicate tasks.
private def check (tasks : List Nat) (total even odd : Nat) : Bool := Id.run do
  let mut playing : List (Nat × Nat) := []
  let mut lost := []
  for (task,i) in tasks.zipIdx do
    let same := playing.filter fun (t,_) => t % 2 == task % 2
    let cap := if task % 2 == 0 then even else odd
    if same.length < cap && playing.length < total then
      playing := playing ++ [(task,i)]
    else
      let pool := if same.length == cap then same else playing
      let eligible := pool.filter (fun (t,_) => t != 3)
      match (eligible.mergeSort (fun a b => a.1 ≤ b.1)).head? with
      | none => lost := lost ++ [i]
      | some (_,j) =>
        lost := lost ++ [j]
        playing := (playing.filter (fun (_,k) => k != j)) ++ [(task,i)]
  let frames := (policy total even odd).frames (prepare true (tasks.map clip))
  return frames.map (fun f => (f.playing.map Voice.index,f.lost.map Voice.index)) ==
    [(playing.map Prod.snd,lost)]

private def enumerate (tasks : List Nat) : Nat → Bool
  | 0 => (List.range 4).all fun total =>
    (List.range 3).all fun even => (List.range 3).all (check tasks total even)
  | n+1 => (List.range 4).all fun t => enumerate (t :: tasks) n

#guard enumerate [] 4

end GamelibTest.GroupedVoices
