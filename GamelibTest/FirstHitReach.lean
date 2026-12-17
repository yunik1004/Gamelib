import Gamelib.Core.FirstHit.Reach

namespace GamelibTest.FirstHitReach
open Gamelib

private def manyCycles : Nat := 10^30

-- An impossible exit does not invalidate persistence.
private def stable (s : Bool) : Distribution Bool :=
  if s then ⟨[(true,1),(false,0)],by decide⟩ else .percent [(true,25),(false,75)]
example (start : Bool) (n : Nat) :
    FirstHit.reached stable id start n = ((Distribution.certain start).evolve stable n).probability id := by
  apply FirstHit.reached_eq_evolve
  intro s hs t w entry pos
  simp at hs
  simp [stable,hs] at entry
  grind
#guard FirstHit.reached stable id false 2 == 7/16

private def toggle (b : Bool) := Distribution.certain (!b)
-- A transient goal distinguishes a visit from the final state.
#guard FirstHit.reached toggle id false 2 == 1
#guard ((Distribution.certain false).evolve toggle 2).probability id == 0
#guard (FirstHit.runUntil toggle id true 5).entries == [((0,true),1)]
#guard (FirstHit.runUntil toggle id false 0).entries == [((0,false),1)]
#guard (FirstHit.runUntil toggle id false 2).entries == [((1,true),1)]
#guard FirstHit.minimumDeadline toggle id false 1 0 == none
#guard FirstHit.minimumDeadline toggle id false 1 1 == some 1
#guard FirstHit.minimumDeadline toggle id true 1 0 == some 0
#guard FirstHit.minimumDeadline toggle id false 0 0 == some 0
#guard FirstHit.minimumDeadline toggle id true (5/4) 5 == none

private def retryGem (_ : Bool) : Distribution Bool := ⟨[(true,1),(false,3)],by decide⟩
#guard (FirstHit.runUntil retryGem id false 2).probability (· == (2,true)) == 3/16
#guard (FirstHit.runUntil retryGem id false 2).probability (· == (2,false)) == 9/16
#guard (FirstHit.runUntil retryGem id false 2).expectation (fun x => x.1) == 7/4
#guard FirstHit.expectedSteps retryGem id false 0 == 0
#guard FirstHit.expectedSteps retryGem id true 10 == 0
#guard FirstHit.expectedSteps retryGem id false 2 == 7/4
#guard FirstHit.expectedSteps toggle (fun _ => false) false 10 == 10
#guard FirstHit.expectedSteps toggle id false 1000000 == 1
#guard FirstHit.atStep retryGem id true 0 == 1
#guard FirstHit.atStep retryGem id true 1 == 0
#guard FirstHit.atStep retryGem id false 0 == 0
#guard FirstHit.atStep retryGem id false 2 == 3/16
#guard FirstHit.reached retryGem id false 2 == 7/16
#guard FirstHit.atStep toggle id false 3 == 0
#guard FirstHit.minimumDeadline retryGem id false (7/16) 12 == some 2
#guard FirstHit.minimumDeadline retryGem id false (1/2) 12 == some 3

-- A third of runs reach the exit on step one. The rest wait in place,
-- alternate between two rooms, or follow the corridor from room 4 to room 9.
private def rooms (start : Nat) : Nat → Distribution Nat
  | 0 => ⟨[(9,1),(start,2)],by simp⟩
  | 1 => .certain 1
  | 2 => .certain 3
  | 3 => .certain 2
  | n => .certain (n+1)

private def exitRoom (n : Nat) := n == 9

private def checkWaiting (limit : Nat) : Bool :=
  [1,2].all fun start =>
    FirstHit.expectedSteps (rooms start) exitRoom 0 limit == (2 * (limit : Rat) + 1) / 3 &&
    FirstHit.minimumDeadline (rooms start) exitRoom 0 (1/3) limit == some 1 &&
    FirstHit.minimumDeadline (rooms start) exitRoom 0 (1/2) limit == none

#guard checkWaiting manyCycles
#guard FirstHit.expectedSteps toggle (fun _ => false) false manyCycles == manyCycles
#guard FirstHit.minimumDeadline toggle (fun _ => false) false 1 manyCycles == none
#guard FirstHit.minimumDeadline (fun n => .certain (n+1)) exitRoom 10 (3/2) manyCycles == none

-- Equal visit probabilities through step five conceal a changing pending state.
#guard FirstHit.reached (rooms 4) exitRoom 0 5 == 1/3
#guard FirstHit.minimumDeadline (rooms 4) exitRoom 0 1 5 == none
#guard FirstHit.minimumDeadline (rooms 4) exitRoom 0 1 6 == some 6
#guard FirstHit.expectedSteps (rooms 4) exitRoom 0 manyCycles == 13/3

-- The newest entry records whether the key is held. The next turn spends
-- it, but the compact model keeps it because the search stops at pickup.
private def held (log : List Bool) := log.head?.getD false
private def pickup (log : List Bool) : Distribution (List Bool) :=
  if held log then .certain (false :: log)
  else (retryGem false).map (· :: log)
private def flag (b : Bool) := if b then Distribution.certain true else retryGem false

private theorem pickup_before (log : List Bool) (pending : held log = false) (f : Bool → Rat) :
    (pickup log).expectation (fun x => f (held x)) = (flag (held log)).expectation f := by
  simp [pickup, flag, pending, Distribution.expectation_map]
  rfl

example (log : List Bool) (n : Nat) (rate : Rat) :
    FirstHit.reached pickup held log n = FirstHit.reached flag id (held log) n ∧
    FirstHit.atStep pickup held log n = FirstHit.atStep flag id (held log) n ∧
    FirstHit.expectedSteps pickup held log n = FirstHit.expectedSteps flag id (held log) n ∧
    FirstHit.minimumDeadline pickup held log rate n =
      FirstHit.minimumDeadline flag id (held log) rate n :=
  ⟨FirstHit.reached_project pickup held held flag id (fun _ => rfl) pickup_before log n,
   FirstHit.atStep_project pickup held held flag id (fun _ => rfl) pickup_before log n,
   FirstHit.expectedSteps_project pickup held held flag id (fun _ => rfl) pickup_before log n,
   FirstHit.minimumDeadline_project pickup held held flag id (fun _ => rfl) pickup_before log rate n⟩

example (log : List Bool) (n : Nat) (score : Nat × Bool → Rat) :
    (FirstHit.runUntil pickup held log n).expectation (fun x => score (x.1,held x.2)) =
      (FirstHit.runUntil flag id (held log) n).expectation score :=
  FirstHit.runUntil_expectation_project pickup held held flag id (fun _ => rfl)
    pickup_before log n score

example (log : List Bool) (n : Nat) (event : Nat × Bool → Bool) :
    (FirstHit.runUntil pickup held log n).probability (fun x => event (x.1,held x.2)) =
      (FirstHit.runUntil flag id (held log) n).probability event :=
  FirstHit.runUntil_probability_project pickup held held flag id (fun _ => rfl)
    pickup_before log n event

#guard (pickup [true]).probability held == 0
#guard (flag true).probability id == 1
#guard FirstHit.atStep pickup held [true] 0 == 1
#guard FirstHit.atStep pickup (fun _ => false) [true] 0 == 0
#guard FirstHit.minimumDeadline pickup held [] (1/2) 2 == none
#guard FirstHit.minimumDeadline pickup held [] (1/2) 3 == some 3
#guard FirstHit.reached pickup held [] 2 == 7/16
#guard FirstHit.atStep pickup held [] 2 == 3/16
#guard FirstHit.expectedSteps pickup held [] 2 == 7/4
#guard [[],[true],[false,true]].all fun log => (List.range 6).all fun n =>
  let full := FirstHit.runUntil pickup held log n
  let small := FirstHit.runUntil flag id (held log) n
  (full.map fun x => (x.1,held x.2)).entries == small.entries

-- Generate full paths even after success. Locate the first matching state
-- independently of the absorbing transition used by runUntil.
private def checkStop (code mask : Nat) (start : Bool) (n : Nat) : Bool := Id.run do
  let goal := fun (x : Bool) => mask.testBit x.toNat
  let next := fun (x coin : Bool) => code.testBit (2*x.toNat + coin.toNat)
  let step := fun x => (⟨[(next x false,1),(next x true,1)],by simp⟩ : Distribution Bool)
  let paths := (List.range (2^n)).map fun bits =>
    let states := (List.range n).scanl (fun x i => next x (bits.testBit i)) start
    let i := min n (states.findIdx goal)
    (i,states[i]!)
  let byTime := fun k : Nat =>
    ((paths.countP (fun x => x.1 ≤ k && goal x.2)) : Rat) / paths.length
  if FirstHit.reached step goal start n != byTime n then return false
  let mean := ((paths.map Prod.fst).sum : Rat) / paths.length
  if FirstHit.expectedSteps step goal start n != mean then return false
  let exactHits := paths.countP fun x => x.1 == n && goal x.2
  if FirstHit.atStep step goal start n != (exactHits : Rat) / paths.length then return false
  for rate in [(-1/4 : Rat),0,1/4,1/2,3/4,1,5/4] do
    let expected := (List.range (n+1)).find? fun k => rate ≤ byTime k
    if FirstHit.minimumDeadline step goal start rate n != expected then return false
  let result := FirstHit.runUntil step goal start n
  for x in paths.eraseDups do
    if result.probability (· == x) != (paths.count x : Rat) / paths.length then return false
  return true

example : ((List.range 16).all fun code => (List.range 4).all fun mask =>
    [false,true].all fun start => (List.range 5).all (checkStop code mask start)) = true := by
  native_decide

-- Every win has a distinct state and time. A miss increments the counter.
private def chase (s : Nat × Bool) : Distribution (Nat × Bool) :=
  ⟨[((s.1,true),1),((s.1+1,false),99),((0,true),0)],by simp⟩

example : FirstHit.expectedSteps chase Prod.snd (0,false) 1000 =
    100 * (1 - (99/100 : Rat)^1000) := by native_decide

example : FirstHit.atStep chase Prod.snd (0,false) 1000 = (99/100 : Rat)^999 / 100 := by
  native_decide

example : FirstHit.reached chase Prod.snd (0,false) 1000 = 1 - (99/100 : Rat)^1000 := by
  native_decide

example : FirstHit.minimumDeadline chase Prod.snd (0,false)
    (1 - (99/100 : Rat)^1000) 1000 = some 1000 := by native_decide

example : FirstHit.minimumDeadline chase Prod.snd (0,false)
    (1 - (99/100 : Rat)^1000) 999 = none := by native_decide

end GamelibTest.FirstHitReach
