import Gamelib.Simulation.Combat.Sequence

namespace GamelibTest.CombatSequence
open Gamelib Gamelib.Combat

private def assets : Catalog Nat Bool := ⟨[(7,[true]),(8,[false])]⟩
private abbrev Move := Activation assets Nat Nat
private def strike : Action := ⟨1,3,1,[⟨2,3,by decide⟩]⟩
private def sample (tick target : Nat) : Timed Nat (Contact Nat) :=
  ⟨tick,target,⟨0,0,2,2⟩,⟨1,1,3,3⟩⟩
private def first : Move where
  start := 10
  action := strike
  samples := [sample 3 3,sample 2 1,sample 1 1,sample 0 4]
  binding :=
    { update := fun s hit => 10*s + hit.atTime
      responses := fun _ => [.on true {id := 7} 2] }
private def second : Move where
  start := 11
  action := strike
  samples := [sample 1 1,sample 2 3]
  binding :=
    { update := fun s hit => 10*s + 2*hit.event.target
      responses := fun _ => [.on false {id := 8} 1,.on false {id := 8} 1] }
  cancel := some 2

-- Processing the first action in full before the second would give 132.
private def report := Activation.feedback [first,second] 0
#guard report.state == 123
#guard report.hud == [⟨11,(0,1),1⟩,⟨12,(1,1),12⟩,⟨13,(0,3),123⟩]
#guard report.cues == [⟨13,(0,1),true,7⟩,⟨13,(1,1),false,8⟩,
  ⟨13,(1,1),false,8⟩,⟨15,(0,3),true,7⟩]
#guard (Activation.feedback [second,first] 0).state == 123
#guard (Activation.feedback [second,first] 0).cues.head? == some ⟨13,(1,1),true,7⟩

-- Same tick, same target, separate activations. Unsuccessful actions still consume indices.
private def tied := {second with start := 10}
private def missed := {first with samples := [sample 4 1]}
#guard (Activation.feedback [missed,first,tied] 0).hud ==
  [⟨11,(1,1),1⟩,⟨11,(2,1),12⟩,⟨13,(1,3),123⟩]
#guard (Activation.feedback [tied,first] 0).state == 213
#guard (Activation.feedback [first,first] 0).state == 1133
#guard Activation.feedback ([] : List Move) 9 == ⟨9,[],[]⟩
#guard Activation.feedback [missed] 9 == ⟨9,[],[]⟩

-- Scan absolute ticks directly. Each local list already uses the verified hit selector.
private def check (xs : List Move) : Bool :=
  let expected := (List.range 16).foldl (fun value t =>
    xs.foldl (fun state a =>
      (a.action.hits a.samples a.cancel).foldl (fun n h =>
        if a.start + h.atTime == t then a.binding.update n h else n) state) value) 5
  (Activation.feedback xs 5).state == expected

private def choices : List Move := [first,second,tied,missed,{second with cancel := none}]
#guard choices.all fun a => choices.all fun b => choices.all fun c => check [a,b,c]

private def single : Move := {second with binding := {update := fun n _ => n+1}}
#guard (Activation.feedback (List.replicate 20000 single) 0).state == 20000

end GamelibTest.CombatSequence
