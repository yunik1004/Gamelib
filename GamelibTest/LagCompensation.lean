import Gamelib.Simulation.LagCompensation

namespace GamelibTest.LagCompensation
open Gamelib Gamelib.LagCompensation

private def ordered : LagCompensation := ⟨3,.ordered⟩
private def latest : LagCompensation := ⟨3,.latest⟩
private def history (t : Nat) := if t == 8 then none else some (t * 2)
private def shoot (position aim : Nat) := if aim > 20 then none else some (position == aim)
private def fire (p : LagCompensation) (serial tick aim : Nat) :=
  p.receive history shoot 10 3 ⟨serial,tick,aim⟩

-- The target moved between tick 7 and tick 10. The same aim now misses.
#guard fire ordered 3 7 14 matches .ok (4,true)
#guard fire ordered 3 10 14 matches .ok (4,false)
#guard fire ordered 3 6 12 matches .error .expired
#guard fire ordered 3 8 16 matches .error .missing
#guard fire ordered 3 11 22 matches .error .future
#guard fire ordered 3 9 22 matches .error .rejected
#guard fire ordered 4 7 14 matches .error .gap
#guard fire latest 4 7 14 matches .ok (5,true)
#guard fire latest 2 8 16 matches .error .stale
#guard fire ordered 2 11 22 matches .error .stale
#guard fire ordered 4 6 12 matches .error .gap
#guard ({ordered with rewind := 0}).receive history shoot 0 0 ⟨0,0,0⟩ matches .ok (1,true)
#guard fire {latest with rewind := 0} 4 9 18 matches .error .expired

private def retry : Bool :=
  let corrected : Packet Nat := ⟨3,9,18⟩
  match ordered.receive history shoot 10 3 {corrected with action := 22} with
  | .error .rejected =>
    match ordered.receive history shoot 10 3 corrected with
    | .ok (next,true) => (ordered.receive history shoot 11 next corrected matches .error .stale)
    | _ => false
  | _ => false

#guard retry

end GamelibTest.LagCompensation
