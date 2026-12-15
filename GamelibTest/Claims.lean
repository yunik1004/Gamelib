import Gamelib.Simulation.Claims
import Gamelib.Simulation.Milestone

namespace GamelibTest.Claims
open Gamelib

private def inventory : Gamelib.System (Nat × Nat) (Nat ⊕ Bool) Nat where
  initial := (0,2)
  step s
    | .inl 0 => some ⟨(s.1,0),[]⟩
    | .inl 1 => some ⟨(2,s.2),[]⟩
    | .inl 2 => some ⟨(0,s.2),[]⟩
    | .inl _ => none
    | .inr key =>
      let amount := if key then 2 else 1
      if s.2 + amount ≤ 2 then some ⟨(s.1,s.2 + amount),[amount]⟩ else none

private def goals : Milestone (Nat × Nat) Bool :=
  ⟨[true,false],fun s _ => s.1 ≥ 2⟩

private def plan : Claims ((Nat × Nat) × List Bool) Nat Bool (Milestone.Event Nat Bool) :=
  ⟨goals.system inventory,fun s k => s.2.contains k⟩

#guard ((plan.system []).replay [.inl 3]).isNone
#guard match (plan.system []).replay
    [.inr true,.inl 1,.inr true,.inl 2,.inl 0,.inr true,.inr true] with
  | none => false
  | some c => c.state == (((0,2),[true,false]),[true]) &&
    c.signals == [.denied true .locked,.source (.first true),.source (.first false),
      .denied true .blocked,.source (.lost true),.source (.lost false),
      .source (.source 2),.granted true,.denied true .paid]

#guard ((plan.system [true,true]).replay [.inr true]).map Change.signals ==
  some [.denied true .paid]

-- A grant adds inventory only on the first successful request for its key.
private def check (n : Nat) : Bool :=
  let choices : List (Nat ⊕ Bool) := [.inl 0,.inl 1,.inl 2,.inr true,.inr false]
  let path := (List.range 5).map fun i => choices[n / 5^i % 5]?.getD (.inl 3)
  let (_,count,paid) := path.foldl (fun (unlocked,count,paid) a =>
    match a with
    | .inl 0 => (unlocked,0,paid)
    | .inl 1 => (true,count,paid)
    | .inl _ => (unlocked,count,paid)
    | .inr k =>
      let total := count + if k then 2 else 1
      if unlocked && !paid.contains k && total ≤ 2 then (true,total,paid ++ [k])
      else (unlocked,count,paid)) (false,2,([] : List Bool))
  match (plan.system []).replay path with
  | none => false
  | some c => c.state.1.1.2 == count && c.state.2 == paid &&
      c.signals.filterMap Claims.Event.receipt == paid

#guard (List.range 3125).all check

end GamelibTest.Claims
