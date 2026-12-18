import Gamelib.Presentation.FreeIK

namespace GamelibTest.FreeIK
open Gamelib.Animation.FreeIK

#guard solve? [] 3 == some ⟨0,3,[]⟩
#guard solve? [1] 0 == some ⟨1,1,[⟨1,0⟩]⟩
#guard (solve? [1,-1] 2).isNone
#guard (solve? [0] (-1)).isNone
#guard (solve? [0,0,0] 0).any fun p => p.steps == List.replicate 3 ⟨0,0⟩
#guard (solve? [1,1,1] 0).any fun p =>
  p.reach == 0 && p.error == 0 && p.steps == [⟨1,0⟩,⟨1/2,3/4⟩,⟨1,0⟩]
#guard (solve? [1,6,1] 2).any fun p => p.reach == 4 && p.error == 2
#guard (solve? [1,6,1] 9).any fun p => p.reach == 8 && p.error == 1
#guard (solve? [1,6,1] 4).any fun p => p.error == 0
#guard (solve? [1,6,1] 8).any fun p => p.error == 0
#guard (solve? [1,1,1,1,1] (3/2)).any fun p =>
  p.error == 0 && p.steps.length == 5 && p.steps.all (fun z => (z.bounds? 100).isSome)
#guard (solve? (List.replicate 100000 1) 3).any fun p =>
  p.error == 0 && p.steps.length == 100000 && p.steps.all (fun z => z.along*z.along + z.acrossSq == 1)

end GamelibTest.FreeIK
