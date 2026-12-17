import Gamelib.Simulation.Combat.Feedback

namespace GamelibTest.CombatFeedback
open Gamelib Gamelib.Combat

private inductive Channel where
  | pose | effect | sound
  deriving DecidableEq, Repr

private def bank : Catalog Nat Channel :=
  ⟨[(1,[.pose]),(2,[.effect]),(3,[.sound]),(4,[.effect]),(4,[.pose])]⟩
private def other : Catalog Nat Channel := ⟨[(1,[.pose])]⟩
private def flinch : SlotRef bank .pose := {id := 1}

example : True := by
  fail_if_success let _ : Response bank := .on .sound flinch
  fail_if_success let _ : Response other := .on .pose flinch
  fail_if_success let _ : Response bank := .on .effect {id := 4}
  fail_if_success let _ : Response bank := .on .sound {id := 7}
  trivial

private def binding : HitFeedback bank Nat Nat where
  update score hit := 10*score + hit.event.target
  responses hit :=
    [.on .pose flinch,.on .sound {id := 3} (if hit.event.target == 1 then 1 else 0),
     .on .effect {id := 2},.on .effect {id := 2}]

private def strike : Action := ⟨1,2,0,[⟨1,3,by decide⟩]⟩
private def pair (tick target : Nat) : Timed Nat (Contact Nat) :=
  ⟨tick,target,⟨0,0,2,2⟩,⟨1,1,1,1⟩⟩
private def rows := [pair 2 2,pair 2 1,pair 1 1,pair 0 3,pair 3 4,pair 1 1]
private def expected : Timeline Nat (Cue Nat Channel Nat) :=
  [⟨1,1,.pose,1⟩,⟨1,1,.effect,2⟩,⟨1,1,.effect,2⟩,⟨2,1,.sound,3⟩,
   ⟨2,2,.pose,1⟩,⟨2,2,.sound,3⟩,⟨2,2,.effect,2⟩,⟨2,2,.effect,2⟩]

#guard strike.feedback rows binding 9 == ⟨912,[⟨1,1,91⟩,⟨2,2,912⟩],expected⟩
#guard strike.feedback rows binding 9 (some 2) == ⟨91,[⟨1,1,91⟩],expected.take 4⟩
#guard strike.feedback rows binding 9 (some 1) == ⟨9,[],[]⟩
#guard strike.feedback rows binding 9 (some 0) == strike.feedback rows binding 9
#guard strike.feedback [] binding 9 == ⟨9,[],[]⟩

private def quiet : HitFeedback bank Nat Nat := {update := fun h _ => h+1}
#guard strike.feedback [pair 1 4,pair 1 1] quiet 0 ==
  ⟨2,[⟨1,4,1⟩,⟨1,1,2⟩],[]⟩

-- Runtime slots keep the same catalog proof as a literal reference.
private def fromRequests (requests : List (Nat × Channel)) := do
  let slots ← (bank.bindSlots requests).toOption
  let active := {quiet with responses := fun _ => slots.map fun slot => {slot}}
  return (strike.feedback [pair 2 1] active 0).cues

#guard fromRequests [(3,.sound),(1,.pose)] == some [⟨2,1,.sound,3⟩,⟨2,1,.pose,1⟩]
#guard fromRequests [(3,.pose)] == none

-- Repeated contacts at the same tick must not advance the HUD a second time.
private def wave := (List.range 20000).map (pair 1)
private def loud : HitFeedback bank Nat Nat := {quiet with responses := fun _ => [.on .sound {id := 3} 4]}
#guard (strike.feedback (wave ++ wave) loud 0 (some 2)).state == 20000
#guard (strike.feedback (wave ++ wave) loud 0 (some 2)).cues ==
  (List.range 20000).map fun target => ⟨5,target,.sound,3⟩

-- Simultaneous swings against one target need distinct causes even at the same tick.
private def early := strike.feedback rows binding 9 (some 2)
private def placed := early.atStart 10 "left"
#guard placed.state == 91
#guard placed.hud == [⟨11,("left",1),91⟩]
#guard placed.cues ==
  [⟨11,("left",1),.pose,1⟩,⟨11,("left",1),.effect,2⟩,⟨11,("left",1),.effect,2⟩,
   ⟨12,("left",1),.sound,3⟩]
#guard (early.atStart 10 "right").cues.all fun x =>
  placed.cues.all fun y => x.event.cause != y.event.cause
#guard ((strike.feedback [] binding 9).atStart 0 7) == ⟨9,[],[]⟩
#guard ((strike.feedback [pair 1 2,pair 1 1] quiet 4).atStart 100 3).hud ==
  [⟨101,(3,2),5⟩,⟨101,(3,1),6⟩]

example {c : Timed Nat (Cue (String × Nat) Channel Nat)} (mem : c ∈ placed.cues) :
    bank.issue c.event.asset c.event.channel = none :=
  early.atStart_bound 10 "left"
    (fun _ h => strike.feedback_bound rows binding 9 (some 2) h) mem

end GamelibTest.CombatFeedback
