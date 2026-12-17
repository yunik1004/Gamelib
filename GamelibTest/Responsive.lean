import Gamelib.Interaction.Responsive

namespace GamelibTest.Responsive
open Gamelib

private def wide : Breakpoint FrameSpec :=
  {minWidth := 600, minHeight := 300, value := {horizontal := .trailing 240}}
private def compact : Breakpoint FrameSpec :=
  {value := {vertical := .leading 80}}
private def screen : Rect := ⟨20,10,600,300⟩
private def rules := [wide,compact]

#guard Breakpoint.select? rules screen == some wide.value
#guard Breakpoint.select? [compact,wide] screen == some compact.value
#guard Breakpoint.select? [wide] {screen with height := 299} == none
#guard Breakpoint.select? [] screen == (none : Option String)
#guard Breakpoint.place rules screen == some ⟨380,10,240,300⟩
#guard Breakpoint.place rules {screen with width := 599} == some ⟨20,10,599,80⟩
#guard Breakpoint.place rules {screen with height := 299} == some ⟨20,10,600,80⟩
#guard ((screen.inset {left := 10}).bind (Breakpoint.place rules)) == some ⟨30,10,590,80⟩
#guard Breakpoint.place rules {screen with height := 0} == none

-- A bad frame in the first matching rule must surface even when the next rule fits.
#guard Breakpoint.place ({value := {horizontal := .center 601}} :: rules) screen == none

private def hidden : VisualState := {frame := ⟨-1,0,9,10⟩, opacity := 0}
private def shown : VisualState := {frame := .ofRect ⟨0,2,12,14⟩}
private def middle : VisualState := {frame := ⟨-1/2,1,21/2,13⟩, opacity := 1/2}

#guard hidden.transition shown 4 0 == hidden
#guard hidden.transition shown 4 2 == middle
#guard hidden.transition shown 4 4 == shown
#guard hidden.transition shown 4 100 == shown
#guard hidden.transition shown 0 0 == shown
#guard shown.transition hidden 0 1 == hidden
#guard middle.transition hidden 2 0 == middle
#guard middle.transition hidden 2 1 == {frame := ⟨-3/4,1/2,39/4,23/2⟩, opacity := 1/4}

end GamelibTest.Responsive
