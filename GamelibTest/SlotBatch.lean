import Gamelib.Presentation.SlotBatch

namespace GamelibTest.SlotBatch
open Gamelib

private def catalog : Catalog Nat Bool :=
  ⟨[(1,[true,false]),(2,[false]),(3,[true]),(3,[false]),(4,[])]⟩

#guard ((catalog.bindSlot 1 true).toOption.map (·.id)) == some 1
#guard (catalog.bindSlot 2 true).toOption.isNone
#guard (catalog.bindSlot 3 false).toOption.isNone
#guard (catalog.bindSlot 5 true).toOption.isNone

private abbrev Request := Nat × Bool
private abbrev Result := Sum (Catalog.SlotError Nat Bool) (List Request)

private def check (xs : List Request) : Result :=
  match catalog.bindSlots xs with
  | .ok refs => .inr (refs.map Catalog.BoundSlot.request)
  | .error err => .inl err

#guard check [] == .inr []
#guard check [(1,true),(1,false),(1,true)] == .inr [(1,true),(1,false),(1,true)]
#guard check [(1,true),(3,false),(5,true)] == .inl ⟨1,3,false,.ambiguous⟩
#guard check [(2,false),(2,false),(2,true)] == .inl ⟨2,2,true,.wrongChannel⟩
#guard check [(4,true)] == .inl ⟨0,4,true,.wrongChannel⟩
#guard check [(5,false),(2,true)] == .inl ⟨0,5,false,.missing⟩

private def reference (xs : List Request) : Result := Id.run do
  for (row,i) in xs.zipIdx do
    if let some reason := catalog.issue row.1 row.2 then
      return .inl ⟨i,row.1,row.2,reason⟩
  return .inr xs

private def referenceErrors (xs : List Request) : List (Catalog.SlotError Nat Bool) := Id.run do
  let mut issues := #[]
  for (row,i) in xs.zipIdx do
    if let some reason := catalog.issue row.1 row.2 then
      issues := issues.push ⟨i,row.1,row.2,reason⟩
  return issues.toList

private def mixed := [(1,true),(2,true),(3,false),(1,false),(5,true),(2,true)]
#guard catalog.slotErrors [] == []
#guard catalog.slotErrors [(1,false),(1,true)] == []
#guard catalog.slotErrors mixed ==
  [⟨1,2,true,.wrongChannel⟩,⟨2,3,false,.ambiguous⟩,⟨4,5,true,.missing⟩,⟨5,2,true,.wrongChannel⟩]
#guard catalog.prepare.slotErrors mixed == catalog.slotErrors mixed

private def compare (seed : Nat) : Bool :=
  let xs := (List.range 4).map fun i =>
    let digit := seed / 10^i % 10
    (1 + digit / 2, digit % 2 == 1)
  let allErrors := catalog.slotErrors xs
  check xs == reference xs && allErrors == referenceErrors xs &&
    match check xs with
    | .inl err => allErrors.head? == some err
    | .inr _ => allErrors.isEmpty

#guard (List.range 10000).all compare

private def bulk (n : Nat) : Bool :=
  let ids := List.range n
  let assets : Catalog Nat Bool := ⟨ids.map fun i => (i,[i % 2 == 1])⟩
  let rows := ids.reverse.map fun i => (i,i % 2 == 1)
  match assets.bindSlots rows with
  | .error _ => false
  | .ok refs => refs.map Catalog.BoundSlot.request == rows

#guard bulk 50000
#guard catalog.slotErrors (List.replicate 100000 (2,false) ++ [(3,true)]) ==
  [⟨100000,3,true,.ambiguous⟩]
#guard (catalog.slotErrors (List.replicate 100000 (3,true))).length == 100000

end GamelibTest.SlotBatch
