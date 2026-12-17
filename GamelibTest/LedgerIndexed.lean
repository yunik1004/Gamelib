import Gamelib.Verification.Ledger.Indexed

namespace GamelibTest.LedgerIndexed
open Gamelib

private inductive Item where
  | ore | coal | bar
  deriving DecidableEq

private instance : Hashable Item := ⟨fun _ => 0⟩

private def audit (before after : List Item) (steps : List (Exchange Item)) :=
  Exchange.discrepancyIndexed? before after steps

example (items : List Item) :
    Exchange.readStock (fun _ => 0) (Exchange.inventoryCounts items) = Exchange.inventory items :=
  Exchange.inventoryCounts_eq items

example (before after : List Item) (steps : List (Exchange Item)) :
    audit before after steps = none ↔
      Exchange.run (Exchange.inventory before) steps = some (Exchange.inventory after) := by
  rw [audit, Exchange.discrepancyIndexed_eq, Exchange.discrepancy_none]

private def smelt : Exchange Item :=
  ⟨[(.ore,1),(.coal,0),(.ore,1)],[(.bar,1),(.coal,1),(.bar,2)]⟩

#guard
  let totals := Exchange.inventoryCounts [Item.ore,.coal,.ore]
  [Item.bar,.ore,.coal].map (Exchange.readStock (fun _ => 0) totals) == [0,2,1]
#guard audit [] [] [] == none
#guard audit [.ore,.coal,.ore] [.coal,.ore,.ore] [] == none
#guard audit [.ore,.ore] [.coal,.bar,.bar,.bar] [smelt] == none

-- A failed debit takes priority over any count mismatch or later payout.
#guard audit [.ore,.ore] [.ore] [smelt,smelt,⟨[],[(.ore,2)]⟩] == some (.unfunded 1)
#guard audit [] [] [⟨[(.ore,1)],[(.ore,1)]⟩] == some (.unfunded 0)

-- Check the first mismatch in opening order, then closing order, then row order.
#guard audit [.coal,.ore,.coal] [.bar] [] == some (.count .coal 2 0)
#guard audit [.ore,.ore] [.bar,.coal,.bar] [smelt] == some (.count .bar 3 2)
#guard audit [.ore,.ore] [] [smelt] == some (.count .coal 1 0)
#guard audit [] [] [⟨[],[(.bar,1),(.ore,1),(.bar,2)]⟩,⟨[(.ore,0)],[]⟩] ==
  some (.count .bar 3 0)

-- Keep individual items. Remove units one at a time, then append each payout.
private def replay (before after : List Item) (steps : List (Exchange Item)) :
    Option (LedgerIssue Item) := Id.run do
  let mut items := before
  let mut order := before ++ after
  for step in steps, i in [:steps.length] do
    for (k,n) in step.costs do
      order := order ++ [k]
      for _ in [:n] do
        if !items.contains k then return some (.unfunded i)
        items := items.erase k
    for (k,n) in step.outputs do
      order := order ++ [k]
      items := items ++ List.replicate n k
  for k in order do
    let expected := (items.filter (· == k)).length
    let actual := (after.filter (· == k)).length
    if expected != actual then return some (.count k expected actual)
  return none

private def inventories : List (List Item) :=
  [[],[.ore],[.coal],[.ore,.ore],[.ore,.coal],[.coal,.ore],[.coal,.coal]]

private def trades : List (Exchange Item) :=
  [⟨[],[]⟩,smelt,⟨[],[(.ore,2)]⟩,⟨[(.bar,1)],[(.ore,1)]⟩,
   ⟨[(.ore,1)],[(.ore,1)]⟩,⟨[(.coal,1)],[]⟩,⟨[(.coal,0)],[(.ore,1),(.coal,1)]⟩,
   ⟨[(.ore,1),(.coal,1)],[(.bar,1)]⟩]

#guard inventories.all fun before => inventories.all fun after =>
  trades.all fun a => trades.all fun b =>
    let steps := [a,b]
    let expected := replay before after steps
    audit before after steps == expected && Exchange.discrepancy? before after steps == expected

private def distinct (n : Nat) : Bool :=
  let keys := List.range n
  let totals := Exchange.inventoryCounts keys
  let counts := Exchange.readStock (fun _ => 0) totals
  let payout : Exchange Nat := ⟨[],keys.map (fun k => (k,1))⟩
  keys.all (fun k => counts k == 1) && counts n == 0 &&
    Exchange.discrepancyIndexed? keys keys.reverse [] == none &&
    Exchange.discrepancyIndexed? [] (keys.take (n-1)) [payout] == some (.count (n-1) 1 0)

#guard distinct 30000

#guard
  let ore := List.replicate 50000 Item.ore
  let reordered := ore ++ [.coal]
  audit (.coal :: ore) reordered [] == none &&
    Exchange.discrepancy? (.coal :: ore) reordered [] == none &&
    audit ore (ore ++ [.ore]) [] == some (.count .ore 50000 50001) &&
    Exchange.discrepancy? ore (ore ++ [.ore]) [] == some (.count .ore 50000 50001)

end GamelibTest.LedgerIndexed
