import Gamelib.Presentation.Lifecycle
import Gamelib.Verification.Search

namespace GamelibTest.Lifecycle
open Gamelib
private def model : Assembly Nat Nat (Visual Unit Nat Nat) :=
  [⟨⟨0,"",⟨(),1,2⟩⟩,[⟨5,1⟩]⟩,⟨⟨1,"",⟨(),3,4⟩⟩,[]⟩]
#guard model.appearance 0 [5] 3 4
#guard !model.appearance 0 [5] 3 2
#guard !model.appearance 0 [6] 3 4

inductive Channel where
  | music | particles | animation
  deriving DecidableEq
private def showScene : Presentation Bool Unit Channel Nat where
  catalog := ⟨[(0,[.music]),(1,[.particles]),(2,[.animation]),(3,[.music])]⟩
  active := fun s => if s then [⟨.music,3⟩] else [⟨.music,0⟩,⟨.particles,1⟩]
  cues := fun s _ t => if s != t then [⟨.animation,2⟩] else []
private def events : List (Playback Channel Nat) :=
  [.stop ⟨.music,0⟩,.stop ⟨.particles,1⟩,.start ⟨.music,3⟩,.once ⟨.animation,2⟩]
private def rule := showScene.contract "exit"
#guard rule.test false () ⟨true,events⟩
#guard !rule.test false () ⟨true,events.tail⟩
#guard !rule.test false () ⟨true,events.dropLast⟩
#guard rule.test true () ⟨true,[]⟩
#guard !({ showScene with catalog := ⟨[]⟩ } : Presentation Bool Unit Channel Nat).ready false () true
private def edges : Transitions Bool Unit := [⟨true,(),true⟩,⟨true,(),false⟩]
#guard (showScene.missingCues edges (fun _ => [.animation])).map Prod.snd == [[.animation]]
#guard (showScene.missingCues edges (fun e =>
  if e.source == e.target then [] else [.animation])).isEmpty
private def bad : Gamelib.System Bool Unit (Playback Channel Nat) :=
  ⟨false,fun _ _ => some ⟨true,events.tail⟩⟩
#guard (bad.breach [()] 1 [rule]).map (fun (xs,f) => (xs,f.violations)) == some ([()],["exit"])
end GamelibTest.Lifecycle
