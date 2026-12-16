import Gamelib.Interaction.Rhythm

namespace GamelibTest.Rhythm
open Gamelib

-- The full import supports input judgment and resource planning on the same clock.
private def song : Tempo := {bpm := 120, ticksPerMinute := 60000}
private def chart := song.toMap.change 4 60
private def bars : BeatGrid := {step := 4}
private def allow := TransitionRule.all []
private def phases : TransitionRule.Resources Unit := {playing := [()],playTicks := 1}

#guard match phases.planOnGrid? () [] ⟨1,fun _ => 1⟩ allow allow ⟨0,0,by decide⟩
    bars chart 2001 6000 0, chart.prompt? true (Tempo.around 8 1) (Tempo.around 8 0) with
  | some plan, some prompt => plan.cut == 6000 && prompt.target.first == plan.cut
  | _, _ => false

end GamelibTest.Rhythm
