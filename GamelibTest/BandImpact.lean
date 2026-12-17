import Gamelib.Logic.BandImpact

namespace GamelibTest.BandImpact
open Gamelib

#guard
  let changes : List (Band.Impact Nat) := (List.range 100000).map fun n =>
    ⟨⟨toString n,n,some (n+1),(some n,some (n+1))⟩,1/100000⟩
  Band.affectedShare changes (fun a _ => a.getD 0 % 2 == 0) == 1/2

private def original : List (Band Nat) :=
  [⟨"starter",0,some 10,10⟩,⟨"regular",10,none,20⟩]
private def revised : List (Band Nat) :=
  [⟨"intro",0,some 5,10⟩,⟨"early",5,some 12,15⟩,⟨"regular",12,some 30,20⟩]
private def levels : Distribution Nat := ⟨[(2,2),(5,2),(5,1),(10,1),(10^40,1)],by decide⟩
private def report := Band.impact original revised levels
private def coins (n : Option Nat) : Rat := n.getD 0
private def loss (a b : Option Nat) := decide (coins b < coins a)

#guard report.map (·.share) == [3/7,1/7,1/7]
#guard Band.affectedShare report == 5/7
#guard Band.affectedShare report loss == 2/7
#guard Band.affectedShare report (fun _ b => b.isNone) == 1/7
#guard Band.meanChange report coins == -10/7
#guard Band.meanAmong? report coins == some (-2)
#guard Band.meanAmong? report coins loss == some (-25/2)
#guard Band.meanAmong? report coins (fun a _ => a.isNone) == none
#guard Band.meanChange (Band.impact revised original levels) coins == 10/7

private def plan := Band.compensation original revised (·.getD 0) levels.entries
#guard Band.recipientShare report (·.getD 0) == 2/7
#guard Band.recipientShare report (·.getD 0) 5 == 1/7
#guard Band.meanPayment report (·.getD 0) == 25/7
#guard Band.meanPayment report (·.getD 0) 5 == 15/7
#guard Band.meanPayment report (·.getD 0) 20 == 0
#guard plan.cost (plan.payment 0) == 25
#guard plan.minimumLoss 16 == 5
#guard plan.payment 0 5 == 0
#guard plan.payment 0 10 == 5
#guard plan.payment 0 (10^40) == 20
private def fallback := Band.compensation original revised (·.getD 10) levels.entries
#guard fallback.cost (fallback.payment 0) == 15

-- A removed zero payout changes coverage but not the coin balance.
private def removed := Band.impact [Band.mk "zero" 0 none 0] [] levels
#guard Band.affectedShare removed == 1
#guard Band.meanAmong? removed coins == some 0
#guard Band.meanChange removed (fun x => if x.isNone then -1 else 0) == -1

private def sparse : Distribution Nat := ⟨[(2,1),(5,0),(30,0)],by decide⟩
#guard (Band.impact original revised sparse).map (·.share) == [0,0,0]
#guard Band.meanAmong? (Band.impact original revised sparse) coins == none
#guard (Band.impact original original levels).isEmpty

private def revision (mask : Nat) : List (Band Nat) :=
  [Band.mk "priority" 2 (some 7) 8,Band.mk "start" 0 (some 6) 1,
    Band.mk "end" 5 none 2,Band.mk "fallback" 0 none 0].zipIdx.filterMap fun (r,i) =>
      if mask.testBit i then some r else none

private def compareAt (a b : List (Band Nat)) (pop : Distribution Nat) :=
  let old := (Band.table a).run
  let new := (Band.table b).run
  let rows := Band.impact a b pop
  let delta := fun n => coins (new n) - coins (old n)
  let losers := pop.given fun n => loss (old n) (new n)
  let c := Band.compensation a b (·.getD 0) pop.entries
  let count := (pop.entries.map Prod.snd).sum
  ((List.range 10).all fun limit =>
    Band.recipientShare rows (·.getD 0) limit * count == (c.recipients limit : Rat) &&
    Band.meanPayment rows (·.getD 0) limit * count == (c.cost (c.payment limit) : Rat)) &&
    Band.affectedShare rows == pop.probability (fun n => old n != new n) &&
    Band.meanChange rows coins == pop.expectation delta &&
    Band.meanAmong? rows coins loss == losers.map (fun d => d.expectation delta)

#guard (List.range 16).all fun i => (List.range 16).all fun j =>
  [levels,sparse].all fun p => compareAt (revision i) (revision j) p

end GamelibTest.BandImpact
