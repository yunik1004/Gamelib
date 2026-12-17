import Gamelib.Verification.Matching

namespace GamelibTest.Matching
open Gamelib

private def one : Interval Nat := ⟨1,1,by decide⟩
private def optional : Interval Nat := ⟨0,1,by decide⟩

-- Both phases must be able to displace an earlier choice.
#guard (Gamelib.Matching.mk [[0,1],[0]] [one,one]).solve == .assigned [1,0]
#guard (Gamelib.Matching.mk [[0,1],[0]] [optional,optional]).solve == .assigned [1,0]
#guard (Gamelib.Matching.mk [[0,1],[1,2],[0]] [one,optional,optional]).solve == .assigned [1,2,0]
#guard (Gamelib.Matching.mk [[0,1]] [one,one]).solve == .shortage [0,1]
#guard (Gamelib.Matching.mk [[0,0],[0]] [one]).solve == .overload [0]
#guard (Gamelib.Matching.mk [[]] []).solve == .overload []
#guard (Gamelib.Matching.mk [] []).solve == .assigned []
#guard (Gamelib.Matching.mk [[1]] [one]).solve == .invalidInput
#guard (Gamelib.Matching.mk [] []).solveCounts? == some []
#guard (Gamelib.Matching.mk [[1]] [one]).solveCounts? == none
#guard (Gamelib.Matching.mk [[0,0],[0]] [one]).solveCounts? == none
#guard (Gamelib.Matching.mk [[0,1],[0]] [one,one]).solveCounts? == some [1,0]

#guard !(Gamelib.Matching.mk [[0]] [one]).shortage [0,0]
#guard !(Gamelib.Matching.mk [[0]] [one]).accepts [0,0]
#guard !(Gamelib.Matching.mk [[0]] [one]).accepts []

private def exactCount (n : Nat) : Interval Nat := ⟨n,n,Nat.le_refl _⟩

-- Take the free item before moving a previous owner.
#guard (Matching.mk [[0,1],[1,1],[0],[0,1]] [exactCount 2,exactCount 2]).solve ==
  .assigned [0,1,0,1]
#guard (Matching.mk [[0,1],[0,2]] [optional,optional,optional]).solve == .assigned [0,2]

-- Once direct choices run out, both exchanges need the original edges.
private def exchanges := [[0,0,1],[1,0],[1,1],[0],[0]]
#guard (Matching.mk exchanges [exactCount 2,exactCount 3]).solve == .assigned [1,1,1,0,0]
#guard (Matching.mk exchanges [exactCount 2,exactCount 4]).solve == .shortage [1]
#guard (Matching.mk exchanges.dropLast [exactCount 2,exactCount 3]).solve == .shortage [0,1]

private def concentrated (n : Nat) : Bool :=
  let full := exactCount n
  let rows := List.replicate n [0,0]
  let minimum := (Matching.mk rows [full]).solve
  let optionalBins := List.replicate 2 (Interval.mk 0 n (Nat.zero_le n))
  let maximum := (Matching.mk (rows ++ List.replicate n [0,1]) optionalBins).solve
  match minimum, maximum with
  | .assigned xs, .assigned ys =>
    xs == List.replicate n 0 && ys == xs ++ List.replicate n 1
  | _, _ => false

#guard concentrated 50000

private def ranges : List (Interval Nat) := [
  ⟨0,0,by decide⟩,optional,⟨0,2,by decide⟩,one,⟨1,2,by decide⟩,⟨2,2,by decide⟩]

-- An invalid row can leave a true count inequality for other bins.
-- Only an invalid-input report is admissible for the whole problem.
#guard
  let bad := Matching.mk [[1],[]] [one]
  bad.shortage [0] && bad.overload [] && bad.checkResult .invalidInput &&
    !bad.checkResult (.shortage [0]) && !bad.checkResult (.overload []) &&
    !bad.checkResult .invalidCertificate
#guard !(Matching.mk [[0,1]] [one]).checkResult (.assigned [0])
#guard (Matching.mk [] []).checkResult (.assigned [])
#guard (Matching.mk [[]] []).checkResult (.overload [])
#guard !(Matching.mk [] []).checkResult .invalidCertificate
#guard !(Matching.mk [] []).checkResult .invalidInput
#guard !(Matching.mk [[0],[1]] [one,one]).checkResult (.assigned [1,0])
#guard !(Matching.mk [[0],[1]] [one,optional]).checkResult (.assigned [0])
#guard !(Matching.mk [] [one]).checkResult (.shortage [0,0])
#guard !(Matching.mk [[0],[0]] [one]).checkResult (.overload [0,1])

-- Check all assignments and bin subsets against the original eligibility bits.
private def certificates (mask : Nat) (a b : Interval Nat) : Bool :=
  let items := List.range 3
  let allowed := fun i j => mask.testBit (2*i+j)
  let m := Matching.mk (items.map fun i => [0,1].filter (allowed i)) [a,b]
  let assignments := (List.range 8).all fun bits =>
    let owner := fun i => (bits.testBit i).toNat
    let zeros := items.countP fun i => owner i == 0
    let ok := items.all (fun i => allowed i (owner i)) &&
      decide (a.contains zeros) && decide (b.contains (3-zeros))
    m.checkResult (.assigned (items.map owner)) == ok
  assignments && [[],[0],[1],[0,1],[1,0]].all fun bins =>
    let sum := fun (f : Interval Nat → Nat) =>
      (if bins.contains 0 then f a else 0) + (if bins.contains 1 then f b else 0)
    let touch := items.countP fun i => bins.any (allowed i)
    let forced := items.countP fun i => [0,1].all fun j => !allowed i j || bins.contains j
    m.checkResult (.shortage bins) == decide (touch < sum Interval.first) &&
      m.checkResult (.overload bins) == decide (sum Interval.last < forced)

#guard (List.range 64).all fun mask => ranges.all fun a => ranges.all (certificates mask a)

-- Enumerate all eight assignments independently of the solver.
private def agrees (mask : Nat) (a b : Interval Nat) : Bool :=
  let allowed := fun i j => mask.testBit (i*2+j)
  let m : Gamelib.Matching := ⟨(List.range 3).map fun i => [0,1].filter (allowed i),[a,b]⟩
  let possible := (List.range 8).any fun bits =>
    let owner := fun i => if bits.testBit i then 1 else 0
    let n := (List.range 3).countP (fun i => owner i == 0)
    (List.range 3).all (fun i => allowed i (owner i)) &&
      decide (a.contains n) && decide (b.contains (3-n))
  m.solveCounts?.isSome == possible &&
  m.solveCounts? == m.solvePairs (fun _ _ => true) &&
  match m.solve with
  | .assigned xs => possible && m.accepts xs
  | .shortage bins => !possible && m.shortage bins
  | .overload bins => !possible && m.overload bins
  | _ => false

#guard (List.range 64).all fun mask => ranges.all fun a => ranges.all (agrees mask a)

private def pairsAgree (mask : Nat) (a b : Interval Nat) (pairs : Nat) : Bool :=
  let allowed := fun i j => mask.testBit (i*2+j)
  let m : Gamelib.Matching := ⟨(List.range 3).map fun i => [0,1].filter (allowed i),[a,b]⟩
  let ok := fun i j => pairs.testBit (i*2+j)
  let link : Gamelib.Matching.PairCheck := fun x y =>
    x.2 + 1 != y.2 || ok x.1 y.1
  let possible := (List.range 8).any fun bits =>
    let owner := fun i => if bits.testBit i then 1 else 0
    let n := (List.range 3).countP (fun i => owner i == 0)
    (List.range 3).all (fun i => allowed i (owner i)) &&
      decide (a.contains n) && decide (b.contains (3-n)) &&
      ok (owner 0) (owner 1) && ok (owner 1) (owner 2)
  let cost := fun xs : List Nat => xs.count 1
  let candidates := (List.range 8).map fun bits =>
    (List.range 3).map fun i => if bits.testBit i then 1 else 0
  let best := ((candidates.filter (m.acceptsPairs link)).map cost).min?
  let reference := m.minimizePairs link cost
  let pruned := m.minimizePairsWith link cost cost (by
    intro pre rest
    simp [cost,List.count_append])
  let optimal := match reference with
    | none => !possible && best.isNone
    | some (xs,n) => possible && m.acceptsPairs link xs && cost xs == n && best == some n
  optimal && reference == pruned &&
  match m.solvePairs link with
  | some xs => possible && m.accepts xs && ok xs[0]! xs[1]! && ok xs[1]! xs[2]!
  | none => !possible

example : ((List.range 64).all fun mask => ranges.all fun a => ranges.all fun b =>
    (List.range 16).all (pairsAgree mask a b)) = true := by native_decide

private def anyPair : Gamelib.Matching.PairCheck := fun _ _ => true
#guard (Gamelib.Matching.mk [[1]] [one]).minimizePairs anyPair List.length == none
#guard (Gamelib.Matching.mk [] []).minimizePairs anyPair (fun _ => 3) == some ([],3)
#guard (Gamelib.Matching.mk [[1,0],[0,1]] [one,one]).minimizePairs anyPair
    (fun _ => 4) == some ([1,0],4)

-- Check both certificate directions after moving one owner to the last bin.
private def largeAssignment (n : Nat) : Bool :=
  let ids := List.range n
  let bounds := List.replicate n one
  let m : Matching := ⟨ids.map (fun i => [i]), bounds⟩
  let shifted : Matching := ⟨[n-1] :: m.choices.tail, bounds⟩
  let bins := ids.reverse
  m.accepts ids && !m.shortage bins && !m.overload bins &&
    !m.accepts (ids ++ [0]) && !shifted.accepts ((n-1)::ids.tail) &&
    shifted.shortage bins.tail && shifted.overload ids.tail &&
    !shifted.overload (1::ids.tail) && !shifted.shortage (n::bins.tail)

#guard largeAssignment 100000

end GamelibTest.Matching
