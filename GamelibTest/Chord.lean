import Gamelib.Interaction.Chord

namespace GamelibTest.Chord
open Gamelib Gamelib.Keymap

private inductive Key where
  | fire | shift | alt
  deriving DecidableEq

private def fire : Chord Key := { trigger := .fire }
private def burst : Chord Key := { fire with required := [.shift] }
private def single : Chord Key := { fire with forbidden := [.shift] }
private def aim : Chord Key := { fire with required := [.alt,.alt] }

#guard fire.overlap? burst == some (.fire,[.shift])
#guard burst.overlap? aim == some (.fire,[.shift,.alt])
#guard single.overlap? burst == none
#guard burst.overlap? { aim with forbidden := [.shift] } == none
#guard burst.overlap? { burst with trigger := .alt } == none
#guard fire.overlap? { fire with required := [.fire] } == none
#guard fire.overlap? { burst with forbidden := [.shift] } == none
#guard !burst.accepts (.fire,[.shift,.fire])
#guard burst.accepts (.fire,[.alt,.shift,.shift])

private abbrev Slot := Entry Bool (Chord Key) Nat
private def one : Slot := ⟨[true],single,1⟩
private def three : Slot := ⟨[true],burst,3⟩
private def altMode : Slot := ⟨[false],fire,2⟩
private def slots := [one,three,altMode]
private def controls := Chord.binding slots
#guard controls.resolve true (.fire,[.alt]) == some 1
#guard controls.resolve true (.fire,[.shift,.alt]) == some 3
#guard controls.resolve false (.fire,[.shift]) == some 2
#guard controls.resolve false (.shift,[]) == none
#guard (Chord.binding [one,one]).resolve true (.fire,[]) == none
#guard (Chord.binding [three,{altMode with contexts := [true,false]}]).resolve true
  (.fire,[.shift]) == none
#guard Chord.compatible three altMode && !Chord.compatible three {altMode with contexts := [true]}
example : ∀ c input, (Chord.owners slots c input).length ≤ 1 :=
  (Chord.compatible_iff slots).mp (by decide)

-- Input 0 repeats a press. Input 4 releases fire before input 5 at the same tick.
private def changes : Timeline Nat (KeyChange Key) :=
  [⟨2,.fire,true⟩,⟨1,.shift,true⟩,⟨1,.fire,true⟩,⟨2,.shift,false⟩,
   ⟨2,.fire,false⟩,⟨2,.fire,true⟩]

#guard Chord.edges changes ==
  [(⟨1,.shift,1⟩,[]),(⟨2,.fire,1⟩,[.shift]),(⟨5,.fire,2⟩,[])]
#guard (Chord.edges changes).filterMap (fun (p,held) => controls.resolve true (p.key,held)) ==
  [3,1]
#guard Chord.edges changes [.fire,.fire,.shift] == [(⟨5,.fire,2⟩,[])]
#guard Chord.edges [(⟨0,.fire,true⟩ : Timed Nat (KeyChange Key)),⟨0,.shift,true⟩] ==
  [(⟨0,.fire,0⟩,[]),(⟨1,.shift,0⟩,[.fire])]
#guard Chord.edges ([] : Timeline Nat (KeyChange Key)) [.fire] == []

-- Exhaust all pairs of two-key rules and all trigger and held-key combinations.
private def subsets : List (List Bool) := [[],[false],[true],[false,true]]
private def allRules : List (Chord Bool) :=
  [false,true].flatMap fun t => subsets.flatMap fun yes => subsets.map fun no => ⟨t,yes,no⟩

#guard allRules.length == 32 && allRules.all fun x => allRules.all fun y =>
  (x.overlap? y).isSome == [false,true].any fun t => subsets.any fun held =>
    x.accepts (t,held) && y.accepts (t,held)

private def invalid : Chord Key := { burst with forbidden := [.shift] }
private def backup : Chord Key := { trigger := .alt }
private def loadout : List (Keymap.Slot Bool (Chord Key) Nat) :=
  [⟨[true],1,[invalid,fire,single]⟩,⟨[true],3,[burst,backup]⟩,⟨[false],2,[fire]⟩]
private def keepFire : Request (Chord Key) := ⟨0,fire,2⟩
private def keepBurst : Request (Chord Key) := ⟨1,burst,5⟩

-- Both preferences are satisfiable separately. Keeping the heavier one costs two.
#guard Chord.rebind loadout [] [keepFire,keepBurst] == .assigned slots [keepFire] 2
#guard Chord.rebind loadout [keepFire] [keepBurst] ==
  .assigned [{one with key := fire},{three with key := backup},altMode] [keepBurst] 5
#guard Chord.rebind loadout [keepFire,keepBurst] [] == .impossible
#guard Chord.rebind loadout [⟨0,invalid,0⟩] [] == .impossible
#guard Chord.rebind loadout [] [⟨3,fire,0⟩] == .invalidRow ⟨3,fire,0⟩
#guard Chord.rebind (loadout.take 0) [] [] == .assigned [] [] 0

-- A declaration with repeated modifiers accepts the same input but is a distinct lock.
private def only (key : Chord Key) : List (Keymap.Slot Bool (Chord Key) Nat) :=
  [⟨[true],1,[key]⟩]
#guard Chord.rebind (only invalid) [] [] == .impossible
#guard Chord.rebind (only {fire with required := [.fire]}) [] [] == .impossible
#guard Chord.rebind (only aim) [⟨0,{aim with required := [.alt]},1⟩] [] == .impossible
#guard Chord.rebind (only aim) [⟨0,aim,1⟩] [] == .assigned [{one with key := aim}] [] 0

end GamelibTest.Chord
