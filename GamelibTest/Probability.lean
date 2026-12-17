import Gamelib.Core.Probability

namespace GamelibTest.Probability
open Gamelib

-- Keep the original denominator visible to proofs that unfold rates.
example (d : Distribution Nat) (k : Nat) (h : (d.compact.entries.map Prod.snd).sum = k) :
    d.rates = d.compact.entries.map (fun (a,n) => (a, (n : Rat) / k)) := by
  simp [Distribution.rates, h]

private def coin : Distribution Bool := ⟨[(true,1),(false,1)],by decide⟩
private def mix := coin.bind fun a => if a then .certain true else
  ⟨[(true,1),(false,2),(true,0)],by decide⟩
#guard mix.probability id == 2/3
#guard mix.variance (fun x => if x then 1 else 0) == 2/9
#guard (mix.given id).map (·.probability id) == some 1
#guard (mix.given fun _ => false).isNone
#guard mix.compact.entries == [(true,2),(false,1)]
#guard (coin.evolve (fun _ => coin) 1000).entries == coin.entries
#guard ((Distribution.certain false).evolve (fun x => if x then .certain true else coin) 10).probability id == 1023/1024

-- Keep only whether a key has appeared. The second field counts every key.
private def collectKey (s : Bool × Nat) :=
  coin.map fun key => (s.1 || key, s.2 + key.toNat)

private def rememberKey (seen : Bool) := coin.map fun key => seen || key

private theorem keyStep (s : Bool × Nat) (f : Bool → Rat) :
    (collectKey s).expectation (fun x => f x.1) = (rememberKey s.1).expectation f := by
  simp only [collectKey, rememberKey, Distribution.expectation_map]

example (d : Distribution (Bool × Nat)) (n : Nat) (f : Bool → Rat) :
    (d.evolve collectKey n).expectation (fun x => f x.1) =
      ((d.map Prod.fst).evolve rememberKey n).expectation f :=
  d.expectation_evolve_project collectKey Prod.fst rememberKey keyStep n f

example (d : Distribution (Bool × Nat)) (n : Nat) :
    (d.evolve collectKey n).probability Prod.fst =
      ((d.map Prod.fst).evolve rememberKey n).probability id :=
  d.probability_evolve_project collectKey Prod.fst rememberKey keyStep n id

private def bags : Distribution (Bool × Nat) :=
  ⟨[((true,1),0),((false,0),3),((true,2),1),((true,1),2)],by decide⟩

#guard (List.range 12).all fun n =>
  let full := bags.evolve collectKey n
  let flags := (bags.map Prod.fst).evolve rememberKey n
  full.probability Prod.fst == flags.probability id &&
    flags.probability id == 1 - 1 / 2^(n+1)
-- The flag cannot determine whether the player owns two keys.
#guard (bags.evolve collectKey 0).probability (fun x => x.2 ≥ 2) == 1/6
#guard ((bags.map Prod.fst).evolve rememberKey 0).probability id == 1/2

private def repeats : Distribution Nat :=
  ⟨[(1,0),(2,6),(1,4),(2,2),(3,0)],by decide⟩

#guard Distribution.weightedSum repeats.entries (fun x => if x == 1 then -1 else 1/4) == -2
#guard repeats.probability (· == 3) == 0
#guard repeats.probability (· != 3) == 1
#guard repeats.probability (· != 2) == 1/3
#guard repeats.compact.entries == [(1,1),(2,2)]
#guard repeats.draw ⟨0,by decide⟩ == 2
#guard repeats.compact.draw ⟨0,by decide⟩ == 1
#guard repeats.compact.expectation (fun x => if x == 1 then -1 else 1/2) == 0
#guard repeats.compact.variance (fun x => if x == 1 then -1 else 1/2) == 1/2
#guard repeats.compact.probability (· == 3) == 0
#guard repeats.compact.compact.entries == repeats.compact.entries

private def weights : Distribution Nat := ⟨[(2,3),(3,2),(5,1)],by decide⟩
private def roll (n : Nat) : Distribution Bool := ⟨[(true,1),(false,n)],by simp; omega⟩
#guard (weights.bind roll).entries ==
  [(true,72),(false,144),(true,36),(false,108),(true,12),(false,60)]

#guard (weights.bind roll).probability id == 5/18
#guard (weights.bind roll).probability id == weights.expectation (fun n => (roll n).probability id)
#guard (repeats.bind roll).probability id == 7/18
#guard (coin.productWith mix (· && ·)).probability id == 1/3
#guard (coin.productWith mix (· && ·)).entries.map Prod.snd == [3,1,2,0,3,1,2,0]

private def flip (x : Bool) := if x then roll 2 else roll 1
#guard (coin.evolve flip 0).probability id == 1/2
#guard (coin.evolve flip 2).probability id == 31/72

-- Equal support or equal probabilities do not guarantee equal ticket rows.
private def reversedCoin : Distribution Bool := ⟨[(false,1),(true,1)],by decide⟩
private def splitCoin : Distribution Bool := ⟨[(true,0),(false,2),(true,1),(true,1)],by decide⟩
private def toggle (x : Bool) := Distribution.certain (!x)

#guard (coin.evolve toggle 5).entries == reversedCoin.entries
#guard (coin.evolve toggle 6).entries == coin.entries
#guard (coin.evolve (fun _ => roll 2) 2).entries == [(true,1),(false,2)]
#guard (splitCoin.evolve Distribution.certain 0).entries == splitCoin.entries
#guard (splitCoin.evolve Distribution.certain 1).entries == coin.entries

private def tables : List (Distribution Bool) :=
  [.certain false,.certain true,coin,reversedCoin,roll 2,splitCoin]

-- Use a common denominator for all branches, including zero-weight rows.
private def checkBind (start onFalse onTrue : Distribution Bool) : Bool :=
  let branch := fun x : Bool => if x then onTrue else onFalse
  let total := fun x => ((branch x).entries.map Prod.snd).sum
  let denominator := (start.entries.map fun row => total row.1).prod
  let expected := start.entries.flatMap fun (x,w) =>
    (branch x).entries.map fun (y,v) => (y, w * v * (denominator / total x))
  (start.bind branch).entries == expected

#guard tables.all fun start => tables.all fun onFalse => tables.all (checkBind start onFalse)

-- Distinct outcomes expose any change to the order of the 100,000 branches.
private def unitRows (n : Nat) : Distribution Nat :=
  ⟨(n,1) :: (List.range n).map (fun i => (i,1)), by simp; omega⟩

#guard let d := unitRows 99999
  (d.bind Distribution.certain).entries == d.entries
#guard let d := unitRows 99999
  ((Distribution.certain ()).bind fun _ => d).entries == d.entries

#guard tables.all fun start => tables.all fun onFalse => tables.all fun onTrue =>
  let step := fun x : Bool => if x then onTrue else onFalse
  (List.range 7).all fun ticks =>
    let reference := Nat.repeat (fun d : Distribution Bool => (d.bind step).compact) ticks start
    (start.evolve step ticks).entries == reference.entries

example : (coin.bind (fun _ => coin)).compact.entries = coin.entries := by decide +kernel
example (extra : Nat) :
    (splitCoin.evolve Distribution.certain 1).evolve Distribution.certain extra =
      splitCoin.evolve Distribution.certain 1 := by
  rw [← Distribution.evolve_add]
  exact splitCoin.evolve_add_of_stable Distribution.certain 1 extra (by decide +kernel)

#guard (coin.evolve (fun _ => coin) (10^30)).entries == coin.entries
#guard (splitCoin.evolve Distribution.certain (10^30)).entries == coin.entries

-- Equal probabilities alternate between two ticket orders.
#guard (coin.evolve toggle (10^30)).entries == coin.entries
#guard (coin.evolve toggle (10^30+1)).entries == reversedCoin.entries

private def loopAfter (lead period x : Nat) : Distribution Nat :=
  .certain (if x+1 == lead+period then lead else x+1)

-- Both rows enter the 5 → 6 → 7 loop. Check all phases with unequal weights.
private def staggered : Distribution Nat := ⟨[(0,2),(1,1)],by decide⟩
#guard (staggered.evolve (loopAfter 5 3) (10^30)).entries == [(7,2),(5,1)]
#guard (staggered.evolve (loopAfter 5 3) (10^30+1)).entries == [(5,2),(6,1)]
#guard (staggered.evolve (loopAfter 5 3) (10^30+2)).entries == [(6,2),(7,1)]

example (extra : Nat) :
    staggered.evolve (loopAfter 5 3) (5+extra) =
      staggered.evolve (loopAfter 5 3) (5+extra%3) :=
  staggered.evolve_add_of_periodic (loopAfter 5 3) 5 3 extra (by decide) (by decide +kernel)

-- Compare the exact tick with modular arithmetic, including both sides of each doubling.
#guard (List.range 10).all fun lead => (List.range 9).all fun offset =>
  let period := offset+1
  (List.range 36 ++ [63,64,65]).all fun ticks =>
    let expected := if ticks < lead then ticks else lead + (ticks-lead) % period
    ((Distribution.certain 0).evolve (loopAfter lead period) ticks).entries == [(expected,1)]

private def history : Distribution Nat :=
  ⟨[(1,0),(2,3),(0,5),(1,2),(3,0),(2,1)],by decide⟩

private def score (x : Nat) : Rat := (x : Rat) - 3/2
private def keep (x : Nat) := x != 0

#guard (history.given keep).map (·.entries) == some [(1,0),(2,3),(1,2),(3,0),(2,1)]
#guard (history.given keep).map (·.expectation score) == some (1/6)
#guard (history.given keep).map (·.probability (· == 1)) == some (1/3)
#guard (history.given (· == 3)).isNone
#guard (history.given (· == 4)).isNone
#guard ((history.given keep).bind (·.given (· == 0))).isNone

private def agreesWithTickets (mask : Nat) :=
  let p := fun k => mask.testBit k
  let picked := ((List.range 11).filterMap history.draw?).filter p
  match history.given p with
  | none => picked.isEmpty
  | some sub =>
    sub.expectation score == (picked.map score).sum / (picked.length : Rat) &&
      (List.range 13).all fun i =>
        sub.draw? i == picked[i]? &&
        sub.draw? i == (history.ticketFor p i).bind history.draw?

#guard (List.range 16).all agreesWithTickets

end GamelibTest.Probability
