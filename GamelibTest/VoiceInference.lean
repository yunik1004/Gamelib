import Gamelib.Time.Voices.Inference

namespace GamelibTest.VoiceInference
open Gamelib VoicePool

private def clips : List (Booking Unit Nat) :=
  [⟨(),1,⟨0,4,by decide⟩⟩,⟨(),1,⟨0,4,by decide⟩⟩,⟨(),2,⟨1,3,by decide⟩⟩]
private def a : Voice Nat := ⟨0,1,⟨0,4,by decide⟩⟩
private def b : Voice Nat := ⟨1,1,⟨0,4,by decide⟩⟩
private def c : Voice Nat := ⟨2,2,⟨1,3,by decide⟩⟩
private def ranked : VoicePool.Allocation Nat := .priority id
private def replace : VoicePool.Allocation Nat := .stealing fun _ _ => some 0
private def protect : VoicePool.Allocation Nat := .stealing fun _ _ => none
private def first : Frame Nat := ⟨0,[a],[b]⟩
private def cut : Frame Nat := ⟨1,[c],[a]⟩

#guard (ranked.inferCapacity () clips [first,cut]).toOption == some (.exact 1)
#guard (ranked.inferCapacity () clips [⟨0,[],[a,b]⟩,⟨1,[],[c]⟩]).toOption == some (.exact 0)
#guard (ranked.inferCapacity () [] []).toOption == some (.atLeast 0)
#guard (replace.inferCapacity () clips [⟨0,[b,a],[]⟩,⟨1,[a,b,c],[]⟩]).toOption == some (.atLeast 3)
#guard (protect.inferCapacity () clips [first,⟨1,[a],[c]⟩]).toOption == some (.exact 1)

private def mismatch (rule : VoicePool.Allocation Nat) (trace : List (Frame Nat)) :=
  match rule.inferCapacity () clips trace with
  | .error issue => some issue
  | .ok _ => none

#guard mismatch protect [first,cut] == some (.selection 1 [0] [2])
#guard mismatch ranked [first] == some (.trace (.missingFrame 1))
#guard mismatch ranked [first,⟨1,[a,c],[]⟩] == some (.playingCount 0 2 1)

-- Include missing, repeated and resurrected occurrences as well as valid recordings.
private def frame (t bits : Nat) : Frame Nat :=
  let all := [c,b,a]
  ⟨t,all.filter fun v => bits.testBit (2*v.index),
    all.filter fun v => bits.testBit (2*v.index+1)⟩

private def signature (f : Frame Nat) :=
  (f.tick,(f.playing.map Voice.index).mergeSort,(f.lost.map Voice.index).mergeSort)

private def check (rule : VoicePool.Allocation Nat) : Bool :=
  let simulations := [0,1,2,3,4,1000000].map fun k =>
    (k,(rule.frames (prepare () clips) k).map signature)
  (List.range 64).all fun x => (List.range 64).all fun y =>
    let trace := [frame 0 x,frame 1 y]
    let actual := trace.map signature
    let result := (rule.inferCapacity () clips trace).toOption
    simulations.all fun (k,expected) => result.any (·.accepts k) == (actual == expected)

example : [ranked,replace,protect].all check = true := by native_decide

-- Each scene may use a different admission rule and schedule.
example {S I T : Type} [DecidableEq I] [DecidableEq T] (scenes : List S)
    (policy : S → VoicePool.Allocation T) (bus : S → I)
    (bookings : S → List (Booking I T)) (recording : S → List (Frame T)) (k : Nat) :
    let infer := fun s => (policy s).inferCapacity (bus s) (bookings s) (recording s)
    (CapacityMatch.shared infer scenes).toOption.any (·.accepts k) ↔
      ∀ s ∈ scenes, SameAllocation ((policy s).frames (prepare (bus s) (bookings s)) k)
        (recording s) := by
  simp only [CapacityMatch.shared_accepts,VoicePool.Allocation.inferCapacity_accepts]

end GamelibTest.VoiceInference
