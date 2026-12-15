import Gamelib.Verification.Residency

namespace GamelibTest.Residency
open Gamelib

private def pool : Capacity Nat := ⟨7,(· + 1)⟩
private def spans : List (Booking Bool Nat) :=
  [⟨true,3,⟨9,14,by decide⟩⟩,⟨true,3,⟨1,4,by decide⟩⟩,⟨true,3,⟨2,6,by decide⟩⟩,
   ⟨true,2,⟨4,9,by decide⟩⟩,⟨true,2,⟨10,12,by decide⟩⟩,⟨false,99,⟨0,100,by decide⟩⟩]

#guard Capacity.peakBy true spans pool.sharedLoad == 7
#guard Capacity.peakTimeBy true spans pool.sharedLoad == 4
#guard Capacity.peakBy false spans pool.sharedLoad == 100
#guard Capacity.peakTimeBy true [] pool.sharedLoad == 0
#guard Capacity.peakBy true [] pool.sharedLoad == 0
#guard Capacity.peakTimeBy true spans (fun _ => 0) == 0
-- A custom score can peak on release rather than on acquisition.
#guard Capacity.peakTimeBy true spans (fun xs => if xs == [2] then 1 else 0) == 6

private def distant : List (Booking Bool Nat) :=
  [⟨true,4,⟨0,10^30,by decide⟩⟩,⟨true,5,⟨10^30,10^30+1,by decide⟩⟩]
#guard Capacity.peakTimeBy true distant pool.sharedLoad == 10^30
#guard Capacity.peakBy true distant pool.sharedLoad == 6

private def report (limit : Nat) (bs : List (Booking Bool Nat)) :=
  (({pool with limit} : Capacity Nat).sharedOverloadWindows true bs).map fun (p : Window × List Nat) =>
    (p.1.start,p.1.stop,p.2)

-- Two references to key 3 cost four units together during [2,4).
#guard report 7 spans == []
#guard report 6 spans == [(4,6,[3,2]),(10,12,[3,2])]
#guard report 3 spans == [(1,2,[3]),(2,4,[3]),(4,6,[3,2]),
  (9,10,[3]),(10,12,[3,2]),(12,14,[3])]
#guard report 5 distant == [(10^30,10^30+1,[5])]
#guard report 0 [] == []

private def schedule (a : Nat × Nat) : List (Booking Bool Nat) :=
  [⟨true,a.2,⟨a.1,a.1+2,by omega⟩⟩,⟨true,3,⟨a.2,a.2+1,by omega⟩⟩,
   ⟨false,100,⟨0,10,by decide⟩⟩]

private def objective := Assignment.Objective.peakShared true schedule pool.cost

-- Scan every tick, checking each key independently across the three slots.
private def load (choices : List (Nat × Nat)) (t : Nat) :=
  let used := fun k => choices.any fun (s,i) =>
    (k == i && s ≤ t && t < s+2) || (k == 3 && i == t)
  (((List.range 4).filter used).map (· + 1)).sum

private def compareAll (mask : Nat) :=
  let slots := List.range 3
  let allowed := fun s => slots.filter fun i => mask.testBit (3*s+i)
  let triples := (allowed 0).flatMap fun i => (allowed 1).flatMap fun j =>
    (allowed 2).map fun k => [(0,i),(1,j),(2,k)]
  let valid := triples.filter fun xs => xs[0]!.2 != xs[1]!.2
  let scored := valid.map fun xs => (xs,((List.range 5).map (load xs)).max?.getD 0)
  let expected := (scored.mergeSort (fun a b => a.2 ≤ b.2)).head?
  let rows := slots.map fun s => (allowed s).map (s,·)
  let result := Assignment.minimizeWith
    (fun a b => a.1 != 0 || b.1 != 1 || a.2 != b.2) rows [] objective
  let priced := Assignment.Objective.additive (fun x : Nat × Nat => 2-x.2)
  let best := fun (limit : Nat) =>
    let feasible := scored.filter (fun x => x.2 ≤ limit && (x.1.map Prod.snd).sum ≤ 4)
    let costs := feasible.map fun (xs,_) => (xs,6-(xs.map Prod.snd).sum)
    let cheapest := (costs.mergeSort (fun a b => a.2 ≤ b.2)).head?
    let found := Assignment.minimizeWithin
      (fun a b => a.1 != 0 || b.1 != 1 || a.2 != b.2) rows []
      [⟨objective,limit⟩,⟨.additive Prod.snd,4⟩] priced
    cheapest == found
  expected == result && [5,7,9,10].all best

example : (List.range 512).all compareAll = true := by native_decide

end GamelibTest.Residency
