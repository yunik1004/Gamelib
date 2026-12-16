import Gamelib.Presentation.Assembly
import Gamelib.Verification.VariantPlan

open Gamelib
namespace VariantPlanTest

abbrev Look := Visual String Unit Nat
abbrev Rule := VisualRule Nat String Unit Nat
def outfit (s : Nat) : Assembly Nat Nat Look :=
  [⟨⟨0,"",⟨"body",(),0⟩⟩,[⟨1,1⟩]⟩,⟨⟨1,"",⟨"scarf",(),s⟩⟩,[]⟩]

def spec (v : Nat) (_ : Unit) : MountSpec Nat Nat Rule :=
  ⟨0,[1],[.geometry "scarf",.palette [v,(v+1)%3]],some []⟩

def themes (s : Nat) :=
  (outfit s).viableVariants VisualRule.accepts [0,1,2] spec [()]
def game : System Nat Nat Nat :=
  ⟨0,fun s a => if a > 1 then none else some ⟨(s+1)%3,[a]⟩⟩
def plan : VariantPlan Nat Nat Nat Nat :=
  ⟨themes,fun _ a out u v => u == v || (a == 1 && out.signals == [1])⟩

#guard themes 0 == [0,2]
#guard themes 1 == [0,1]
#guard themes 2 == [1,2]
#guard ((outfit 0 ++ outfit 1).viableVariants VisualRule.accepts [0] spec [()]).isEmpty
#guard plan.survivors game [0] == some [0]
#guard plan.survivors game [0,0] == some []
#guard plan.survivors game [0,0,1] == some []
#guard plan.survivors game [0,1] == some [1,2]
#guard plan.survivors game [1,0] == some [1]
#guard plan.survivors game [2] == none
#guard plan.findConflict game [0,1,2] 1 == .cutoff
#guard plan.findConflict game [0,1,2] 2 == .found [0,0]
#guard plan.findConflict game [1,2] 5 == .unreachable
#guard ({ plan with available := fun _ => [] }).findConflict game [] 0 == .found []

-- A single game state may have several different sets of surviving variants.
def loopGame : System Unit Unit Unit := ⟨(),fun _ _ => some ⟨(),[]⟩⟩
def chain : VariantPlan Unit Unit Unit Nat :=
  ⟨fun _ => [0,1,2],fun _ _ _ u v => v == u+1⟩
#guard chain.findConflict loopGame [()] 3 == .found [(),(),()]

-- Enumerate all directed relations on three variants and all four-state runs.
def compare (mask : Nat) :=
  let edge := fun u v => mask.testBit (3*u+v)
  let p : VariantPlan Unit Unit Unit Nat :=
    ⟨fun _ => [0,1,2],fun _ _ _ => edge⟩
  let vals := [0,1,2]
  let expected := vals.filter fun d => vals.any fun a => vals.any fun b =>
    vals.any fun c => edge a b && edge b c && edge c d
  p.survivors loopGame [(),(),()] == some expected
#guard (List.range 512).all compare

end VariantPlanTest
