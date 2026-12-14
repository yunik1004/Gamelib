import Gamelib.Verification.Generation

namespace GamelibTest.Generation
open Gamelib
private def layout (n : Nat) : Model Nat := ⟨[0,1,2],fun s =>
  if s == 0 then (if n == 0 then [1,2] else [1]) else []⟩
private def rules : List (Check Nat) :=
  [⟨"no trap",fun n => (layout n).playable 0 (· == 1)⟩]
private def samples := Distribution.percent [(0,20),(1,20),(2,20),(3,40),(4,0)]
#guard samples.audit rules (· % 2) == ⟨[(0,["no trap"])],4/5,2,3/8⟩
#guard samples.passing rules |>.any fun d => d.probability (· == 3) == 1/2
#guard (Distribution.certain 0).audit rules id == ⟨[(0,["no trap"])],0,0,0⟩

end GamelibTest.Generation
