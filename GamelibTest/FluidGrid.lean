import Gamelib.Presentation.FluidGrid

namespace GamelibTest.FluidGrid
open Gamelib.FluidGrid

#guard (project? 0 1 #[]).isNone
#guard (project? 2 1 #[{}]).isNone
#guard project? 2 1 #[{u := 1},{}] == some #[{u := 1/2},{u := 1/2}]
#guard project? 1 2 #[{v := 1},{}] == some #[{v := 1/2},{v := 1/2}]
#guard step? 2 1 1 #[{u := 1,dye := 1},{u := 1}] == some #[{u := 1},{u := 1,dye := 1}]
#guard step? 1 3 1 #[{v := -1,dye := 1},{v := -1},{v := -1}] ==
  some #[{v := -1},{v := -1},{v := -1,dye := 1}]
#guard (step? 1 1 (-1) #[{}]).isNone
#guard (step? 1 1 1 #[{}] (-1)).isNone
#guard (step? 1 1 1 #[{dye := -1}]).isNone
#guard (step? 2 1 (11/10) #[{u := 1},{u := 1}]).isNone
#guard (step? 1 2 1 #[{},{}] (1/3)).isNone
#guard step? 1 2 (1/2) #[{u := 1},{}] (1/4) == some #[{u := 3/4},{u := 1/4}]

-- Vertical flow transports a horizontal shear layer by half a row.
#guard step? 1 2 1 #[{u := 0,v := 1},{u := -1,v := 1}] == none
#guard step? 1 2 (1/2) #[{u := 0,v := 1},{u := -1,v := 1}] ==
  some #[{u := -1/2,v := 1},{u := -1/2,v := 1}]

private def plume : Array Cell :=
  #[{u := 1,v := -1,dye := 2},{},{},{},{},{dye := 1},{},{},{}]

#guard !solenoidal 3 3 plume
#guard (project? 3 3 plume).any fun b =>
  solenoidal 3 3 b && project? 3 3 b == some b && b.any (·.u != 0)
#guard (step? 3 3 (1/4) plume (1/10)).any fun b =>
  valid 3 3 plume b && total b == 3 && b[0]!.dye < 2 && some b != project? 3 3 plume

end GamelibTest.FluidGrid
