import Gamelib.Presentation.RoomAudio

namespace GamelibTest.RoomAudio
open Gamelib

def hall : Acoustics Unit := ⟨{inner := 4,outer := 5},{speed := 2},fun _ => []⟩
def chamber : Acoustics Unit :=
  {hall with travel := {speed := 1}, barriers := fun _ =>
    [{bounds := ⟨⟨4,0,0⟩,⟨4,2,2⟩⟩,transmission := 1/2}]}

def source : Vector3 := ⟨0,0,0⟩
def route : List (RoomAudio.Leg Unit) :=
  [{room := hall,destination := ⟨3,0,0⟩,retention := 1/2},
   {room := hall,destination := ⟨3,1,0⟩},
   {room := chamber,destination := ⟨5,1,0⟩,retention := 1/3},
   {room := chamber,destination := ⟨5,1,1⟩}]
#guard RoomAudio.path () source [] == (source,⟨0,1,by decide⟩)
#guard RoomAudio.path () source route == (⟨5,1,1⟩,⟨6,1/12,by decide +kernel⟩)
#guard (RoomAudio.path () source (route ++ [{room := hall,destination := source}])).2.gain == 0
#guard (RoomAudio.path () source [{room := hall,destination := source,retention := 0}]).2.gain == 0

def shift := RoomAudio.doppler? hall.travel
#guard shift 0 0 == some 1
#guard shift (1/2) 1 == some 2
#guard shift (-1) (-1) == some (1/3)
#guard shift 1 (-1) == some 1
#guard [2,-2,3,-3].all fun v => (shift v 0).isNone && (shift 0 v).isNone

end GamelibTest.RoomAudio
