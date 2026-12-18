import Gamelib.Presentation.EchoSearch

namespace GamelibTest.EchoSearch
open Gamelib Gamelib.RoomAudio

def room : Acoustics Unit :=
  ⟨{inner := 10,outer := 11},{speed := 1},fun _ => []⟩
def left : Reflector :=
  {point := ⟨0,0,0⟩,normal := {axis := ⟨2,0,0⟩},
   bounds := ⟨⟨0,0,0⟩,⟨0,4,0⟩⟩,retention := 1/2}
def right : Reflector :=
  {point := ⟨4,0,0⟩,normal := {axis := ⟨-1,0,0⟩},
   bounds := ⟨⟨4,0,0⟩,⟨4,4,0⟩⟩,retention := 1/3}
def source : Vector3 := ⟨1,0,0⟩
def listener : Vector3 := ⟨3,4,0⟩
def find := firstEcho? room () source listener
#guard left.image source == ⟨-1,0,0⟩
#guard find [left,right] 0 == none
#guard find [] 3 == none
#guard find [left,right] 2 == some ⟨[⟨0,1,0⟩],⟨7,1/2,by decide +kernel⟩⟩
#guard find [right,left] 2 == some ⟨[⟨4,3,0⟩],⟨7,1/3,by decide +kernel⟩⟩
#guard (echoes room () source listener [left,right] 2).map (·.tap.delay) == [7,7,9,13]
#guard echo? room () source listener [left,right] ==
  some ⟨[⟨0,2/3,0⟩,⟨4,10/3,0⟩],⟨9,1/6,by decide +kernel⟩⟩
#guard echo? room () source listener [left,left] == none
#guard echo? room () source listener [] == none
#guard find [{left with bounds := ⟨⟨0,2,0⟩,⟨0,4,0⟩⟩}] 1 == none
#guard find [{left with retention := 0,valid := by decide}] 1 == none
#guard echo? room () left.point listener [left] == none
#guard echo? room () source ⟨-1,1,0⟩ [left] == none

def muffled : Acoustics Unit :=
  {room with barriers := fun _ => [{bounds := ⟨⟨1,0,0⟩,⟨1,0,0⟩⟩,transmission := 0}]}
#guard firstEcho? muffled () source listener [left,right] 2 == none

end GamelibTest.EchoSearch
