import Gamelib.Interaction.DoubleTap

namespace DoubleTapTest
open Gamelib

private def config (_ : Nat) : Hold := {delay := 4,period := some ⟨2,by decide⟩}
private def gap : Nat → Option Nat
  | 0 => some 3
  | 1 => some 1
  | _ => none

private def down (t k : Nat) : Timed Nat (Hold.Input Nat) := ⟨t,.key ⟨k,true⟩⟩
private def up (t k : Nat) : Timed Nat (Hold.Input Nat) := ⟨t,.key ⟨k,false⟩⟩
private def tap (t k : Nat) := [down t k,up t k]
private def read (xs : Timeline Nat (Hold.Input Nat)) :=
  ((DoubleTap.system config gap).replay xs).map fun out =>
    (out.state.2.map (fun p => (p.atTime,p.event)),out.signals.map fun e => (e.atTime,e.event))

#guard read (tap 0 0) == some ([(4,0)],[])
#guard read (tap 0 0 ++ [⟨3,.tick⟩]) == some ([(4,0)],[])
#guard read (tap 0 0 ++ [⟨4,.tick⟩]) == some ([],[(4,0,.single)])
#guard read (tap 0 0 ++ tap 3 0) == some ([],[(3,0,.double)])
#guard read (tap 0 0 ++ tap 4 0) == some ([(8,0)],[(4,0,.single)])
#guard read (tap 0 0 ++ [down 2 0,up 5 0]) == some ([(9,0)],[(4,0,.single)])
#guard read (tap 0 0 ++ tap 1 0 ++ tap 2 0 ++ [⟨6,.tick⟩]) ==
  some ([],[(1,0,.double),(6,0,.single)])
#guard read (tap 0 0 ++ tap 1 1 ++ tap 2 2 ++ [⟨8,.tick⟩]) ==
  some ([],[(2,2,.single),(3,1,.single),(4,0,.single)])
#guard read (tap 0 0 ++ tap 1 1 ++ tap 2 0 ++ tap 2 1) ==
  some ([],[(2,0,.double),(2,1,.double)])
#guard read (tap 0 0 ++ tap 2 1 ++ [⟨4,.tick⟩]) ==
  some ([],[(4,0,.single),(4,1,.single)])
#guard read (tap 0 0 ++ [down 0 0,up 8 0]) ==
  some ([],[(4,0,.single),(4,0,.hold),(6,0,.again),(8,0,.again)])
#guard read ([down 0 0] ++ tap 3 1 ++ [⟨8,.tick⟩]) ==
  some ([],[(4,0,.hold),(5,1,.single),(6,0,.again),(8,0,.again)])
#guard read (tap 0 0 ++ [down 1 1,⟨10,.cancel⟩,up 11 1] ++ tap 12 0) ==
  some ([(16,0)],[])
#guard read (tap 5 0 ++ [⟨4,.cancel⟩]) == none

private def compare (n x y z : Nat) :=
  let sys := DoubleTap.system config (fun _ => some n)
  let a := x
  let b := a+y
  let c := b+z
  let deadline := fun t => t+n+1
  let expected : List (Nat × DoubleTap.Gesture) :=
    if x ≤ n then
      if z ≤ n then [(a,.double),(c,.double)]
      else [(a,.double),(deadline b,.single),(deadline c,.single)]
    else if y ≤ n then [(deadline 0,.single),(b,.double),(deadline c,.single)]
    else if z ≤ n then [(deadline 0,.single),(deadline a,.single),(c,.double)]
    else [(deadline 0,.single),(deadline a,.single),(deadline b,.single),(deadline c,.single)]
  let check := fun (dense : Bool) =>
    let inputs := [0,a,b,c].flatMap fun t =>
      if dense then tap t 0 ++ [⟨t,.tick⟩] else tap t 0
    (sys.replay (inputs ++ [⟨deadline c,.tick⟩])).any fun out =>
      out.state.2.isEmpty && out.signals.map (fun e => (e.atTime,e.event.2)) == expected
  check false && check true

example : ((List.range 6).all fun n => (List.range 8).all fun x =>
    (List.range 8).all fun y => (List.range 8).all (compare n x y)) = true := by native_decide

end DoubleTapTest
