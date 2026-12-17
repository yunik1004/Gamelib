import Gamelib.Core.Distribution

namespace GamelibTest.Distribution
open Gamelib

private def score (x : Nat) : Rat := if x == 1 then -5/3 else 7/4
private def event (x : Nat) := x == 1

private def compare (code : Nat) : Bool :=
  let rows := (List.range 5).map fun i => (i % 2, (code / 4^i) % 4)
  let total := (rows.map Prod.snd).sum
  let hits := ((rows.filter fun p => event p.1).map Prod.snd).sum
  let points := (rows.map fun p => score p.1 * (p.2 : Rat)).sum
  Distribution.totalWeight rows == total &&
    (Distribution.ofEntries? rows).map (·.entries) == (if total == 0 then none else some rows) &&
    Distribution.weightedSum rows score == points &&
    Distribution.countTickets rows event == hits &&
    if h : 0 < total then
      let d : Distribution Nat := ⟨rows,h⟩
      d.matchingTickets event == hits && d.probability event == (hits : Rat) / total &&
        d.expectation score == points / total &&
        d.expectationGiven? event score == (d.given event).map (·.expectation score) &&
        d.probabilityGiven? event (!event ·) == (d.given event).map (·.probability (!event ·))
    else true

#guard (List.range 1024).all compare
#guard Distribution.weightedSum [] score == 0
#guard Distribution.countTickets [] event == 0

private def huge : Distribution Nat :=
  ⟨[(1,10^80),(0,3*10^80),(2,0)],by decide⟩
#guard huge.probability event == 1/4
#guard huge.expectation score == 43/48
#guard huge.draw ⟨10^80-1,by decide⟩ == 1
#guard huge.draw ⟨10^80,by decide⟩ == 0

#guard Distribution.countTickets (List.replicate 100000 (1,7)) event == 700000
#guard Distribution.weightedSum (List.replicate 100000 (1,0)) score == 0

#guard huge.probabilityGiven? (· == 2) event == none
#guard huge.expectationGiven? (· == 2) score == none
#guard huge.probabilityGiven? (· == 0) event == some 0
#guard huge.probabilityGiven? (· < 2) event == some (1/4)
#guard huge.expectationGiven? (· < 2) score == some (43/48)

private def retained (n : Nat) : Bool :=
  let zeros := List.replicate n (1, 0)
  let rows := zeros ++ [(2, 4), (1, 7), (1, 8)]
  (Distribution.ofEntries? zeros).isNone &&
    (Distribution.ofEntries? rows).any fun d =>
      d.matchingTickets event == 15 &&
      (d.given event).map (·.entries) == some (zeros ++ [(1, 7), (1, 8)]) &&
      (d.given (· == 3)).isNone

#guard (Distribution.ofEntries? ([] : List (Nat × Nat))).isNone
#guard retained 100000

end GamelibTest.Distribution
