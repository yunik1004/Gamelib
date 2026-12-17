import Gamelib.Core.FirstHit.Rewards

namespace GamelibTest.FirstHitRewards
open Gamelib

open FirstHit.Streak

private def gem (item : Nat) := item != 0
private def gems : Guaranteed gem :=
  ⟨⟨[(1,1),(2,2),(1,1),(0,0)],by decide⟩,by decide⟩
private def pool : List (Distribution Nat) := [⟨[(0,1),(1,1)],by decide⟩]
private def keep (bag : List Nat) (a : Nat) := a :: bag

#guard (Guaranteed.check gem gems.table).isSome
#guard (Guaranteed.check gem (Distribution.certain 0)).isNone
#guard (Guaranteed.check gem ⟨[(1,3),(0,1)],by decide⟩).isNone
#guard (rewards gem pool gems keep [7] 0 0).entries == [((⟨0,0⟩,[7]),1)]
#guard (rewards gem pool gems keep [] 0 2).probability (fun x => x.2 == [2,0]) == 1/4
#guard (rewards gem pool gems keep [] 0 2).probability (fun x => x.2 == [0,1]) == 1/4
#guard (rewards gem pool gems keep [] 1 2).probability (fun x => x.2 == [2,0]) == 0
#guard (rewards gem [] gems keep [] 99 2).probability (fun x => x.2 == [2,2]) == 1/4
#guard (advanceRewards gem pool gems keep (⟨4,1⟩,[7]) 1).probability
  (fun x => x == (⟨5,0⟩,[2,7])) == 1/2

-- The final ordinary draw is a coin flip. A miss forces a reward, while
-- a hit resets the schedule and makes the following draw a certain miss.
private def latePool := List.replicate 12000 (Distribution.certain 0) ++ pool
#guard (advance gem latePool ⟨3,0⟩ 12002).entries == [(⟨4,0⟩,1),(⟨4,1⟩,1)]
#guard (advanceRewards gem latePool gems Nat.add (⟨3,0⟩,7) 12002).entries ==
  [((⟨4,0⟩,8),1),((⟨4,0⟩,9),1),((⟨4,1⟩,8),2)]
#guard chance gem latePool 0 12001 1 == 1/2
#guard chance gem latePool 25000 2 2 == 0
#guard (outcomes gem latePool 25000 0).entries == [(⟨0,12001⟩,1)]

private def manyCycles : Nat := 10^30
#guard chance gem latePool 0 manyCycles 0 == 1
#guard chance gem latePool 0 manyCycles (manyCycles + 1) == 0
#guard chance gem latePool 12001 (manyCycles * 12002 - 12001) manyCycles == 1

example (carry n : Nat) :
    ∀ x ∈ (rewards gem pool gems keep [] carry n).entries.map Prod.fst,
      x.2.length = n ∧ x.2.countP gem = x.1.hits := by
  apply rewards_preserves gem pool gems keep [] carry n
    (fun i s xs => xs.length = i ∧ xs.countP gem = s.hits)
  · simp
  · intro i s xs ih a
    cases h : gem a <;> simp [keep,ih,h]

-- Compare all two-ticket ordinary tables on three item IDs with direct
-- enumeration. A forced draw uses either of the two nonzero IDs.
private def verifyItems (a b carry n : Nat) : Bool := Id.run do
  let tables : List (Distribution Nat) := [⟨[(a,1),(b,1)],by simp⟩]
  let actual := rewards gem tables gems keep [] carry n
  if actual.entries != (rewardsIndexed gem tables gems keep [] carry n).entries then return false
  let runs := (List.range (2^n)).map fun bits =>
    (List.range n).foldl (fun (x : FirstHit.Streak × List Nat) j =>
      let item := if x.1.misses == 1 then 1 + (bits.testBit j).toNat
        else if bits.testBit j then a else b
      let next := if item == 0 then FirstHit.Streak.mk x.1.hits 1 else ⟨x.1.hits+1,0⟩
      (next,item::x.2)) (⟨0,min carry 1⟩,[])
  for x in runs.eraseDups do
    if actual.probability (· == x) != (runs.count x : Rat) / runs.length then return false
  return true

example : ((List.range 3).all fun a => (List.range 3).all fun b =>
    (List.range 3).all fun c => (List.range 6).all (verifyItems a b c)) = true := by native_decide

-- A player receives gem 1 once, then gem 2. After gem 1 the first
-- ordinary draw of each cycle always misses.
private def collection (limit : Nat) : RewardPolicy gem (List Nat) where
  limit := limit
  ordinary bag i :=
    if 1 ∈ bag then
      if i.val == 0 then .certain 0 else ⟨[(0,1),(2,1)],by decide⟩
    else ⟨[(0,1),(1,1)],by decide⟩
  forced bag :=
    if 1 ∈ bag then ⟨⟨[(0,0),(2,1)],by decide⟩,by decide⟩
    else ⟨.certain 1,by decide⟩
  record := keep

#guard ((collection 0).outcomes [] 99 2).entries == [((⟨2,0⟩,[2,1]),1)]
#guard ((collection 1).outcomes [] 0 2).probability (fun x => x.1.hits == 2) == 0
#guard ((collection 2).outcomes [1] 1 1).probability (fun x => x.2 == [2,1]) == 1/2
#guard ((collection 2).outcomes [1] 3 0).entries == [((⟨0,2⟩,[1]),1)]

-- Only the policy drops zero-weight rows before determining item order.
private def weightedGems : Guaranteed gem :=
  ⟨⟨[(2,0),(1,2),(2,6),(0,0)],by decide⟩,by decide⟩
private def forcedOnly : RewardPolicy gem (List Nat) :=
  { collection 0 with forced := fun _ => weightedGems }
#guard (advanceRewardsIndexed gem pool weightedGems keep (⟨3,1⟩,[7]) 1).entries ==
  [((⟨4,0⟩,[2,7]),3),((⟨4,0⟩,[1,7]),1)]
#guard (forcedOnly.outcomesIndexed [7] 99 1).entries ==
  [((⟨1,0⟩,[1,7]),1),((⟨1,0⟩,[2,7]),3)]

-- Encode 8,192 distinct histories as binary numbers in draw order.
private def binaryGems : Guaranteed gem := ⟨⟨[(1,1),(2,1)],by decide⟩,by decide⟩
#guard (rewardsIndexed gem [] binaryGems (fun n a => 2*n + (a-1)) 0 0 13).entries ==
  (List.range 8192).map fun n => ((⟨13,0⟩,n),1)

private def ownsOne (bag : List Nat) := decide (1 ∈ bag)
private def acquire (owned : Bool) (a : Nat) := owned || decide (1 = a)
private theorem acquire_keep (bag : List Nat) (a : Nat) :
    ownsOne (keep bag a) = acquire (ownsOne bag) a := by
  simp [ownsOne, keep, acquire, Bool.or_comm]

private def ownership (limit : Nat) : RewardPolicy gem Bool where
  limit := limit
  ordinary owned i :=
    if owned then
      if i.val == 0 then .certain 0 else ⟨[(0,1),(2,1)],by decide⟩
    else ⟨[(0,1),(1,1)],by decide⟩
  forced owned :=
    if owned then ⟨⟨[(0,0),(2,1)],by decide⟩,by decide⟩
    else ⟨.certain 1,by decide⟩
  record := acquire

private theorem ownership_table (limit : Nat) (s : FirstHit.Streak) (bag : List Nat) :
    (collection limit).table s bag = (ownership limit).table s (ownsOne bag) := by
  simp [RewardPolicy.table, collection, ownership, ownsOne]

example (bag : List Nat) (carry n : Nat) (event : FirstHit.Streak × Bool → Bool) :
    (rewards gem pool gems keep bag carry n).probability (fun x => event (x.1,ownsOne x.2)) =
      (rewards gem pool gems acquire (ownsOne bag) carry n).probability event :=
  rewards_probability_project gem pool gems keep ownsOne acquire acquire_keep bag carry n event

example (limit carry n : Nat) (bag : List Nat) (score : FirstHit.Streak × Bool → Rat) :
    ((collection limit).outcomes bag carry n).expectation (fun x => score (x.1,ownsOne x.2)) =
      ((ownership limit).outcomes (ownsOne bag) carry n).expectation score :=
  (collection limit).outcomes_expectation_project (ownership limit) ownsOne
    (ownership_table limit) acquire_keep bag carry n rfl score

private def sameStats (full : Distribution (FirstHit.Streak × List Nat))
    (small : Distribution (FirstHit.Streak × Bool)) : Bool :=
  let project := fun x : FirstHit.Streak × List Nat => (x.1, ownsOne x.2)
  let event := fun x : FirstHit.Streak × Bool => x.2 && x.1.misses == 0
  let score := fun x : FirstHit.Streak × Bool => if x.2 then (x.1.hits : Rat) / 3 else 0
  full.probability (event ∘ project) == small.probability event &&
    full.expectation (score ∘ project) == small.expectation score

#guard (List.range 6).all fun n => (List.range 3).all fun carry =>
  sameStats (rewards gem pool gems keep [] carry n)
    (rewards gem pool gems acquire false carry n)

-- The inventory flag replaces 2^1000 distinct item histories.
#guard (rewards gem [] binaryGems acquire false 0 1000).probability Prod.snd == 1 - 1/2^1000

-- Forgetting ownership changes the next ordinary draw.
#guard ((collection 1).outcomes [1] 0 1).probability (fun x => x.1.hits == 1) == 0
#guard ((ownership 1).outcomes false 0 1).probability (fun x => x.1.hits == 1) == 1/2

-- Identical tables still expose different carry caps until the first hit.
private def alwaysHit (limit : Nat) : RewardPolicy gem (List Nat) where
  limit := limit
  ordinary _ _ := .certain 1
  forced _ := ⟨.certain 1,by decide⟩
  record := keep
#guard ((alwaysHit 1).outcomes [] 2 0).entries == [((⟨0,1⟩,[]),1)]
#guard ((alwaysHit 3).outcomes [] 2 0).entries == [((⟨0,2⟩,[]),1)]
#guard ((alwaysHit 1).outcomes [] 2 1).entries == ((alwaysHit 3).outcomes [] 2 1).entries

example (limit carry n : Nat) :
    ∀ x ∈ ((collection limit).outcomes [] carry n).entries.map Prod.fst,
      x.2.count 1 ≤ 1 := by
  apply (collection limit).preserves [] carry n (fun _ _ bag => bag.count 1 ≤ 1)
  · decide
  · intro i s bag ih a w row pos
    simp only [RewardPolicy.table,collection] at row
    simp only [collection,keep,List.count_cons]
    by_cases owned : 1 ∈ bag
    · simp [owned,apply_ite] at row
      split at row <;> simp_all [Distribution.certain] <;> grind
    · simp [List.count_eq_zero_of_not_mem owned]
      split <;> decide

private def verifyCollection (limit carry n : Nat) (bag : List Nat) : Bool := Id.run do
  let actual := (collection limit).outcomes bag carry n
  if !sameStats actual ((ownership limit).outcomes (ownsOne bag) carry n) then return false
  if actual.entries != ((collection limit).outcomesIndexed bag carry n).entries then return false
  let runs := (List.range (2^n)).map fun bits =>
    (List.range n).foldl (fun (x : FirstHit.Streak × List Nat) j =>
      let owned := x.2.contains 1
      let success := x.1.misses == limit ||
        (bits.testBit j && (!owned || x.1.misses > 0))
      if success then (⟨x.1.hits+1,0⟩,(if owned then 2 else 1)::x.2)
      else (⟨x.1.hits,x.1.misses+1⟩,0::x.2)) (⟨0,min carry limit⟩,bag)
  for x in runs.eraseDups do
    if actual.probability (· == x) != (runs.count x : Rat) / runs.length then return false
  return true

example : ((List.range 3).all fun limit => (List.range 4).all fun carry =>
    (List.range 6).all fun n => [[],[1]].all (verifyCollection limit carry n)) = true := by
  native_decide

end GamelibTest.FirstHitRewards
