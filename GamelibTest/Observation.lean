import Gamelib.Verification.Observation

namespace GamelibTest.Observation
open Gamelib

private def old : Gamelib.System Bool Bool Bool :=
  ⟨false,fun _ a => some ⟨a,[a]⟩⟩
private def newer : Gamelib.System Nat Bool String :=
  ⟨0,fun _ a => some ⟨a.toNat,["tick",if a then "on" else "off"]⟩⟩

private def original : Observation Bool Bool Bool Bool := ⟨id,fun e => [e]⟩
private def current : Observation Nat String Bool Bool :=
  ⟨(· == 1),fun e => if e == "tick" then [] else [e == "on"]⟩

#guard original.findDifference current old newer [false,true] 1 == .unreachable
#guard original.findDifference current old {newer with initial := 1} [] 0 == .found []
#guard original.findDifference current old {newer with step := fun _ _ => none} [true] 0 ==
  .cutoff
#guard original.findDifference current old {newer with step := fun _ _ => none} [true] 1 ==
  .found [true]

-- Equal final states and flattened event lists can hide a difference in timing.
private def early : Gamelib.System Bool Unit Bool :=
  ⟨false,fun s _ => some ⟨!s,if s then [] else [true]⟩⟩
private def late : Gamelib.System Bool Unit Bool :=
  ⟨false,fun s _ => some ⟨!s,if s then [true] else []⟩⟩
#guard (early.replay [(),()]).map Change.signals == (late.replay [(),()]).map Change.signals
#guard original.record early [(),()] != original.record late [(),()]
#guard original.findDifference original early late [()] 2 == .found [()]

-- A rejected input ends both recordings even if a later input would have differed.
private def stopped : Gamelib.System Bool Bool Bool :=
  ⟨false,fun _ a => if a then some ⟨true,[]⟩ else none⟩
#guard original.record stopped [false,true] == (false,[])
#guard original.record stopped [true] == (false,[(true,[])])

#guard original.diagnose current old {newer with initial := 1} [] == some (.initial false true)
#guard original.diagnose original stopped old [false,true] ==
  some (.step 1 false none (some (false,[false])))
#guard original.diagnose original old stopped [false,true] ==
  some (.step 1 false (some (false,[false])) none)
#guard (original.diagnose original stopped {stopped with step := fun _ _ => none}
  [false,true]).isNone
#guard original.diagnose original early late [(),()] ==
  some (.step 1 () (some (true,[true])) (some (true,[])))
#guard original.diagnose original old {old with step := fun _ a => some ⟨false,[a]⟩}
  [false,false,true,false] == some (.step 3 true (some (true,[true])) (some (false,[true])))
#guard original.diagnose original
  {old with step := fun _ a => some ⟨a,[true,false]⟩}
  {old with step := fun _ a => some ⟨a,[false,true]⟩} [true] ==
  some (.step 1 true (some (true,[true,false])) (some (true,[false,true])))
#guard (original.diagnose current old newer (List.replicate 10000 true)).isNone

private def graph (code : Nat) : Gamelib.System Bool Bool Bool where
  initial := false
  step s a :=
    match code / 3 ^ (s.toNat * 2 + a.toNat) % 3 with
    | 0 => none
    | n => some ⟨n == 2,[s]⟩

private def hidden : Observation Bool Bool Unit Bool := ⟨fun _ => (),fun e => [e]⟩
private def paths : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (paths n).flatMap fun xs => [false :: xs,true :: xs]

-- Four state pairs suffice before the first differing event or rejection.
private def samples := (List.range 5).flatMap paths
private def agrees (i j : Nat) : Bool :=
  let first := graph i
  let second := graph j
  let differs := fun xs => hidden.record first xs != hidden.record second xs
  let expected := samples.find? differs
  let positions := samples.all fun xs =>
    let index := (List.range (xs.length + 1)).find? fun k => differs (xs.take k)
    (hidden.diagnose hidden first second xs).map Observation.Difference.index == index
  positions && match hidden.findDifference hidden first second [false,true] 4 with
  | .found path => differs path && expected.map List.length == some path.length
  | .unreachable => expected.isNone
  | _ => false

example : ((List.range 81).all fun i => (List.range 81).all (agrees i)) = true := by
  native_decide

end GamelibTest.Observation
