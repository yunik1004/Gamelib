import Gamelib.Simulation.Population

namespace GamelibTest.Population
open Gamelib

private def p : Population := ⟨10,by decide⟩
private def toggle : MetaDynamics Bool := ⟨fun _ v => .certain (!v)⟩
private def recruit : MetaDynamics Bool :=
  ⟨fun _ _ => ⟨[(true,1),(false,2)],by decide⟩⟩

#guard (p.count? 0).map Fin.val == some 0
#guard (p.count? 10).map Fin.val == some 10
#guard (p.count? 11).isNone
#guard p.expected recruit 7 == 10/3
#guard (p.step recruit 7).val == 3
#guard (p.step toggle 10).val == 0
#guard (p.step toggle 0).val == 10
#guard (p.forecast toggle 3 1).get? 1 matches some (.ok ⟨7,_⟩)
#guard ((p.forecast toggle 3 1).get? 2).isNone
#guard ((p.forecast toggle 3 0).get? 1).isNone
#guard (p.forecast toggle 3 2).get? (10^30+1) matches some (.ok ⟨7,_⟩)
#guard (p.forecast recruit 0 2).get? (10^30) matches some (.ok ⟨3,_⟩)
#guard (p.forecast toggle 5 1).get? (10^30) matches some (.ok ⟨5,_⟩)

end GamelibTest.Population
