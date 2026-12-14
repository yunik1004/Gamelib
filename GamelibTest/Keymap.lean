import Gamelib.Interaction.Keymap

namespace GamelibTest.Keymap
open Gamelib Gamelib.Keymap

private def menu : Gamelib.System Bool Bool String where
  initial := false
  step openMenu action :=
    if openMenu == action then some ⟨!openMenu,[if openMenu then "close" else "open"]⟩
    else none

private def pad : Binding Bool String Bool :=
  binding [⟨[false],"A",false⟩,⟨[true],"A",true⟩,⟨[true],"B",false⟩]

private def keyboard : Binding Bool Nat Bool :=
  binding [⟨[false],1,false⟩,⟨[true],2,true⟩,⟨[true],3,true⟩]

#guard (pad.remap keyboard menu id [3,1,2] ["A","A","A"]).toOption == some [1,3,1]
#guard (pad.remap keyboard menu id [1,2,3] ["A","A"]).toOption == some [1,2]
#guard (Binding.direct.remap keyboard menu id [1,2] [false,true]).toOption == some [1,2]
#guard (pad.remap keyboard menu id [] []).toOption == some []
#guard match (keyboard.controller menu id).replay [1,3,1] with
  | some out => out.state && out.signals == ["open","close","open"]
  | none => false

#guard match pad.remap keyboard menu id [1,2] ["A","X"] with
  | .error (.unmapped 2 true "X") => true
  | _ => false
#guard match pad.remap keyboard menu id [1] ["A","B"] with
  | .error (.disabled 2 true false) => true
  | _ => false
#guard match pad.remap keyboard menu id [1] ["A","A","X"] with
  | .error (.unavailable 2 true true) => true
  | _ => false

-- Equal state and signals do not make two different actions interchangeable.
private def quiet : Gamelib.System Unit Bool Unit := ⟨(),fun _ _ => some ⟨(),[]⟩⟩
#guard match Binding.direct.remap Binding.direct quiet id [true] [false] with
  | .error (.unavailable 1 () false) => true
  | _ => false

private def menuSlots : List (Slot Bool Nat Bool) :=
  [⟨[false],false,[1,2]⟩,⟨[true],true,[1,2]⟩]

example {entries missed total}
    (assigned : rebind menuSlots [] [] = .assigned entries missed total)
    {xs : List String} {out : Change Bool String}
    (run : (pad.controller menu id).replay xs = some out) :
    ∃ ys, pad.remap (binding entries) menu id (entries.map Entry.key) xs = .ok ys ∧
      ((binding entries).controller menu id).replay ys = some out := by
  apply pad.remap_of_covers _ _ _ _ _ run
  apply rebind_covers assigned
  intro s _ a result step
  cases s <;> cases a <;> simp [menu,menuSlots] at step ⊢

#guard ((pad.remap keyboard menu id [1,2] (List.replicate 10000 "A")).toOption.map
  List.length) == some 10000

#guard pad.findGap keyboard menu id [1] ["A","B","X"] 1 == .cutoff
#guard pad.findGap keyboard menu id [1] ["A","B","X"] 2 == .found ["A","A"]
#guard pad.findGap keyboard menu id [1,2] ["A","B","X"] 1 == .unreachable
#guard pad.findGap keyboard menu id [] ["A"] 1 == .found ["A"]
#guard pad.findGap keyboard menu id [] ["B","X"] 1 == .unreachable
#guard Binding.direct.findGap keyboard menu id [1] [false,true] 2 == .found [false,true]
#guard Binding.direct.findGap keyboard menu id [1] [false] 2 == .unreachable
#guard Binding.direct.findGap Binding.direct quiet id [true] [false,true] 1 == .found [false]

example : keyboard.Covers menu id [1,2] := by
  apply Binding.findGap_covers keyboard menu id [1,2] (inputs := [false,true]) (limit := 2)
  · native_decide
  · intro _ _ a _ _
    cases a <;> simp

-- Each state/action pair is disabled or leads to one of two states.
private def machine (code : Nat) : Gamelib.System Bool Bool Unit where
  initial := false
  step s a :=
    match code / 3 ^ (2 * s.toNat + a.toNat) % 3 with
    | 0 => none
    | n => some ⟨n == 2,[]⟩

private def layout (mask : Nat) : Binding Bool Bool Bool :=
  ⟨fun s a => if mask.testBit (2 * s.toNat + a.toNat) then some a else none⟩

-- A shortest missing action visits at most two distinct states before the final input.
private def compareSearch (code mask : Nat) : Bool := Id.run do
  let g := machine code
  let dest := layout mask
  let paths := [[false],[true],[false,false],[false,true],[true,false],[true,true]]
  let fails := fun xs => (g.replay xs).isSome &&
    (Binding.direct.remap dest g id [false,true] xs).toOption.isNone
  let first := paths.find? fails
  for limit in [0,1,2] do
    match Binding.direct.findGap dest g id [false,true] [false,true] limit with
    | .found path =>
      unless path.length ≤ limit && fails path && first.map List.length == some path.length do
        return false
    | .cutoff =>
      if limit == 2 || first.any (fun p => p.length ≤ limit) then return false
    | .unreachable => if first.isSome then return false
    | .invalidCertificate => return false
  return true

example : ((List.range 81).all fun g => (List.range 16).all (compareSearch g)) = true := by
  native_decide

#guard match compact menuSlots [] [1] (fun _ => 1) with
  | some (entries,keys,total) =>
    total == 1 && keys == [1] &&
      (pad.remap (binding entries) menu id keys ["A","A"]).toOption == some [1,1]
  | none => false

example {entries keys total}
    (hit : compact menuSlots [] [1] (fun _ => 1) = some (entries,keys,total))
    {xs : List String} {out : Change Bool String}
    (run : (pad.controller menu id).replay xs = some out) :
    ∃ ys, pad.remap (binding entries) menu id keys xs = .ok ys ∧
      ((binding entries).controller menu id).replay ys = some out := by
  apply pad.remap_of_covers _ _ _ _ _ run
  apply compact_covers hit
  intro s _ a result step
  cases s <;> cases a <;> simp [menu,menuSlots] at step ⊢

end GamelibTest.Keymap
