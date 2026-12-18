import Gamelib.Presentation.CuePlayback
import Gamelib.Time.VoiceStealing.Grouped

namespace GamelibTest.CuePlayback
open Gamelib VoicePool

abbrev Task := CuePlayback.Request Nat String String
def requestsIn : Timeline Nat (Cue Nat String String) :=
  [⟨3,⟨3,"hud","ready"⟩⟩,⟨3,⟨3,"audio","return"⟩⟩,
   ⟨6,⟨6,"hud","ready"⟩⟩,⟨6,⟨6,"audio","return"⟩⟩]

def clips := CuePlayback.bookings "audio" (fun _ => ⟨4,by decide⟩) requestsIn
def policy : Grouped Task Unit := ⟨⟨1,fun _ _ => none⟩,fun _ => (),fun _ => 2⟩
def trace := policy.frames (prepare () clips)
def rows (xs : List (Frame Task)) (minimum : Nat := 1) :=
  (CuePlayback.shortfalls clips xs (fun _ => minimum)).toOption.map
    (List.map fun (v,n) => (v.task.row,v.task.cue.cause,v.task.cue.asset,n))

#guard clips.map (·.task.row) == [1,3]
#guard rows trace == some [(3,6,"return",0)]
#guard rows ((policy.withCapacity 2).frames (prepare () clips)) 4 == some []
#guard rows ((policy.withCapacity 2).frames (prepare () clips)) 5 ==
  some [(1,3,"return",4),(3,6,"return",4)]
#guard CuePlayback.shortfalls clips [] (fun _ => 1) matches .error (.missingFrame 3)
#guard CuePlayback.shortfalls clips (trace.take 1) (fun _ => 0) matches .error (.missingFrame 6)
#guard CuePlayback.shortfalls clips [⟨3,[],[]⟩] (fun _ => 0) matches .error (.accounting 3)

def replace : Stealing Task := ⟨1,fun _ _ => some 0⟩
#guard rows (replace.frames (prepare () clips)) 4 == some [(1,3,"return",3)]

def repeated := CuePlayback.bookings "audio" (fun _ => ⟨4,by decide⟩)
  (requestsIn ++ requestsIn)
#guard repeated.map (·.task.row) == [1,3,5,7]

end GamelibTest.CuePlayback
