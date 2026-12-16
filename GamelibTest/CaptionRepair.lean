import Gamelib.Presentation.CaptionRepair

namespace GamelibTest.CaptionRepair
open Gamelib

private def clips : List (Booking Unit Nat) :=
  [⟨(),1,⟨0,8,by decide⟩⟩,⟨(),2,⟨4,6,by decide⟩⟩]
private def pool : VoicePool Nat := ⟨1,id⟩
private def intro : Caption Unit := ⟨0,(),⟨0,2,by decide⟩⟩
private def ending : Caption Unit := ⟨0,(),⟨2,4,by decide⟩⟩
private def bell : Caption Unit := ⟨1,(),⟨4,6,by decide⟩⟩
private def late : Caption Unit := ⟨0,(),⟨2,5,by decide⟩⟩
private def bundles : Nat → List (Caption Unit)
  | 0 => [late,bell]
  | 1 => [ending]
  | 2 => [bell]
  | 3 => [ending,bell]
  | _ => [ending,bell,⟨2,(),⟨4,6,by decide⟩⟩]

private def buy (rows : List (Caption Unit)) (ids : List Nat) (budget : Nat)
    (linger : Nat := 0) :=
  Caption.completePlayback? pool () clips (fun _ => true) 0 linger rows bundles id ids budget

#guard buy [intro] [0,1,2,4] 3 == some [1,2]
#guard buy [intro] [0,1,2,4] 2 == none
#guard buy [intro] [0,1,2,4] 0 1 == some [0]
#guard buy [intro] [1,2,3] 3 == some [3]
#guard buy [intro] [4] 4 == none
#guard buy [intro,late] [1,2] 3 == none
#guard buy [intro,ending,bell] [] 0 == some []
#guard buy [] [0,1,2,3] 10 1 == none

-- Only the joint bundle or both individual bundles can fill the two gaps.
-- The late bundle fails even when it is free.
private def comparePrices (n : Nat) :=
  let price := fun i : Nat => n / 4^i % 4
  let best := min (price 3) (price 1 + price 2)
  (List.range 4).all fun budget =>
    let chosen := Caption.completePlayback? pool () clips (fun _ => true) 0 0
      [intro] bundles price [0,1,2,3] budget
    match chosen with
    | none => budget < best
    | some ids => (ids == [3] || ids == [1,2]) &&
        (ids.map price).sum == best && best ≤ budget

#guard (List.range 256).all comparePrices

private def simultaneous : List (Booking Unit Nat) :=
  [⟨(),1,⟨0,4,by decide⟩⟩,⟨(),2,⟨0,4,by decide⟩⟩]

private def panel : Caption.Panel Nat Unit where
  limit := 2
  tokens n := List.replicate n ()
  measure := List.length

private def slow := {panel with ticks := fun n => 2*n}
private def fixed : Caption Nat := ⟨0,1,⟨0,4,by decide⟩⟩
private def options (i : Nat) : List (Caption Nat) :=
  [⟨1,4-i,⟨0,4,by decide⟩⟩]
private def select (screens : List (Caption.Panel Nat Unit × Nat)) (budget : Nat) :=
  Caption.completePanels? ⟨2,id⟩ () simultaneous (fun _ => true) 0 0
    screens [fixed] options id [0,1,2] budget

#guard select [] 0 == some [0]
#guard select [(panel,4)] 0 == some [0]
#guard select [(panel,3)] 1 == some [1]
#guard select [(panel,3),(slow,4)] 1 == none
#guard select [(panel,3),(slow,4)] 2 == some [2]
#guard select [(panel,0)] 2 == none
#guard select [({panel with limit := 1},4)] 2 == none

-- Each active row needs a line. The fixed row uses one. At most one
-- candidate fits, and its token count must fit both width and reading time.
private def comparePanels (code : Nat) :=
  let width := code % 6
  let speed := code / 6 % 5
  let budget := code / 30
  let p := {panel with ticks := fun n => n*speed}
  let expected := [0,1,2].find? fun i =>
    i ≤ budget && 4-i ≤ width && (4-i)*speed ≤ 4
  select [(p,width)] budget == expected.map (fun i => [i])

#guard (List.range 90).all comparePanels

-- Each short addition fits alone. Together they overlap for one tick,
-- so only the more expensive whole line works on the two-line panel.
private def splitRows : Nat → List (Caption Nat)
  | 0 => [⟨1,1,⟨0,3,by decide⟩⟩]
  | 1 => [⟨1,1,⟨2,4,by decide⟩⟩]
  | _ => [⟨1,1,⟨0,4,by decide⟩⟩]

private def overlap (limit : Nat) :=
  Caption.completePanels? ⟨2,id⟩ () simultaneous (fun _ => true) 0 0
    [({panel with limit},1)] [fixed] splitRows id [0,1,2] 2

#guard overlap 2 == some [2]
#guard overlap 3 == some [0,1]

end GamelibTest.CaptionRepair
