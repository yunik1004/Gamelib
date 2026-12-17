import Gamelib.Time.VoiceLimits.Repair
import Gamelib.Verification.Assignment.Prefix

namespace GamelibTest.VoiceConflict
open Gamelib.VoicePool

private def a : Limits := ⟨#[true,true],false⟩
private def b : Limits := ⟨#[false,true],true⟩
private def c : Limits := ⟨#[true,false],true⟩
private def anySize : Limits := ⟨#[],true⟩
private def impossible : Limits := ⟨#[],false⟩

-- Every pair shares a size. Each capacity fails exactly one of the three checks.
#guard Limits.feasible? [a,b] == some 1
#guard Limits.feasible? [b,c] == some 2
#guard Limits.feasible? [a,c] == some 0
#guard Limits.feasible? [a,b,c] == none
#guard Limits.conflict? [a,b,c] == some [0,1,2]
#guard Limits.singleRepairs? [a,b,c] == some [0,1,2]
#guard Limits.bestRepair [a,b,c] == (0,[1])
#guard Limits.bestRepair [a,b,c] (.atLeast 1) == (1,[2])

-- A later independent failure cannot change the first conflicting prefix.
private def many := [anySize,a,anySize,b,c,impossible]
#guard Limits.conflict? many == some [1,3,4]
#guard Limits.singleRepairs? many == some []
#guard Limits.bestRepair many == (0,[3,5])
#guard Limits.singleRepairs? [a,b,c,a] == some [1,2]
#guard Limits.bestRepair [a,b,b,c,c] == (2,[0])
#guard Limits.singleRepairs? [a,b,b,c,c] == some [0]
#guard Limits.conflict? [anySize,impossible,b] == some [1]
#guard Limits.singleRepairs? [impossible] == some [0]
#guard Limits.bestRepair [impossible] == (0,[0])

private def delayed : Limits := ⟨#[false,false,false,false,true],false⟩
#guard Limits.bestRepair [a,delayed,delayed] == (4,[0])
#guard Limits.bestRepair [delayed,a,delayed] (.atLeast 5) == (5,[0,1,2])

private def huge := 10^80
#guard Limits.failedAt [a,b,a,c] huge == [0,2]
#guard Limits.failedAt [] huge == []
#guard Limits.feasible? [b,c] (.atLeast huge) == some huge
#guard Limits.conflict? [b,a,c] (.exact huge) == some [1]
#guard Limits.singleRepairs? [b,a,c] (.atLeast huge) == some [1]
#guard Limits.bestRepair [a,b,a,c] (.exact huge) == (huge,[0,2])
#guard Limits.bestRepair [a,b,a,c] (.atLeast huge) == (huge,[0,2])
#guard Limits.feasible? [] == some 0
#guard Limits.conflict? [] == none
#guard Limits.singleRepairs? [] == none
#guard Limits.bestRepair [] (.exact huge) == (huge,[])

-- Mandatory checks constrain the capacity and never occupy a repair index.
#guard Limits.bestRepairKeeping [] impossible == none
#guard Limits.bestRepairKeeping [] delayed == some (4,[])
#guard Limits.bestRepairKeeping [a,b,a] delayed == some (4,[0,2])
#guard Limits.bestRepairKeeping [a,b,c] delayed (.exact 3) == none
#guard Limits.bestRepairKeeping [] (Limits.shared [a,b,c]) == none
#guard Limits.bestRepairKeeping [a,c,a] (Limits.shared [b,c]) == some (2,[0,2])
#guard Limits.bestRepairKeeping [a,b,c] b == some (1,[2])
#guard Limits.bestRepairKeeping [a,b,c] c (.exact 2) == some (2,[0])
#guard Limits.bestRepairKeeping [a,b,c] c (.exact huge) == some (huge,[0])
#guard Limits.bestRepairKeeping [a,b,c] b (.atLeast huge) == some (huge,[0])
#guard Limits.bestRepairKeeping [a,b,c] a (.atLeast huge) == none

-- The optional check passes at four, but the mandatory table ends at two.
#guard Limits.bestRepairKeeping [delayed] a (.atLeast 1) == some (1,[0])
#guard Limits.bestRepairKeeping [delayed] a (.atLeast 2) == none
#guard Limits.bestRepairKeeping [delayed] a (.atLeast 4) == none

-- Each three-bit mask describes capacities zero, one, and all larger sizes.
private def profile (mask : Nat) : Limits := ⟨#[mask.testBit 0,mask.testBit 1],mask.testBit 2⟩

private def compare (masks : List Nat) (recorded : CapacityMatch) : Bool := Id.run do
  let checks := masks.map profile
  let ids := List.range masks.length
  let sizes := (List.range 6).filter recorded.accepts
  let fits := fun (keep : List Nat) (k : Nat) =>
    keep.all fun i => (masks[i]?.getD 0).testBit (min k 2)
  let least := fun keep => sizes.find? (fits keep)
  let feasible := least ids
  for k in sizes do
    let failed := ids.filter fun i => !fits [i] k
    if Limits.failedAt checks k != failed then return false
  for hard in [:8] do
    let allowed := sizes.filter fun k => hard.testBit (min k 2)
    let choices := allowed.map fun k => (k,ids.filter fun i => !fits [i] k)
    let expected := (choices.mergeSort (fun x y => x.2.length ≤ y.2.length)).head?
    if Limits.bestRepairKeeping checks (profile hard) recorded != expected then return false
  if Limits.feasible? checks recorded != feasible then return false
  let repairs := ids.filter fun i => (least (ids.erase i)).isSome
  if Limits.singleRepairs? checks recorded != (if feasible.isSome then none else some repairs) then
    return false
  match Limits.conflict? checks recorded with
  | none => if feasible.isNone then return false
  | some core =>
    let some n := (List.range (ids.length+1)).find? (fun n => (least (ids.take n)).isNone)
      | return false
    if !core.isSublist (ids.take n) || (least core).isSome then return false
    if !core.all (fun i => (least (core.erase i)).isSome) then return false
  -- Enumerate deletions by count, then candidate capacity, then subset.
  for count in [:ids.length+1] do
    for k in sizes do
      for mask in [:2^ids.length] do
        let removed := ids.filter mask.testBit
        if removed.length == count && fits (ids.filter (fun i => !mask.testBit i)) k then
          return Limits.bestRepair checks recorded == (k,removed)
  return false

private def recordings : List CapacityMatch :=
  [.atLeast 0,.atLeast 1,.atLeast 4,.exact 0,.exact 1,.exact 2,.exact 4]
#guard (List.range 8).all fun x => (List.range 8).all fun y => (List.range 8).all fun z =>
  recordings.all (compare [x,y,z])

-- Check the exact conflict chosen when several irreducible subsets exist.
private def compareAssignment (checks : List Limits) : Bool :=
  recordings.all fun recorded =>
    let solve := fun cs => Limits.feasible? cs recorded
    Limits.conflict? checks recorded == Gamelib.Assignment.prefixConflict? solve checks &&
      Limits.singleRepairs? checks recorded == Gamelib.Assignment.singleRepairs? solve checks

private def compareLists (checks : List Limits) : Nat → Bool
  | 0 => compareAssignment checks
  | n+1 => compareAssignment checks &&
    (List.range 8).all fun bits => compareLists (profile bits :: checks) n

#guard compareLists [] 3
#guard compareAssignment [a,a,b,b,c,c]
#guard Limits.conflict? [a,a,b,b,c,c] == some [1,3,4]
#guard Limits.singleRepairs? [a,a,b,b,c,c] == some []

-- The last scene completes the first incompatible prefix. Earlier copies
-- drop out of the conflict, so only deleting the final scene fixes the list.
private def late := List.replicate 1999 a ++ List.replicate 2000 b ++ [c]
#guard Limits.conflict? late == some [1998,3998,3999]
#guard Limits.singleRepairs? late == some [3999]

-- Materialize the old candidate list and compare the exact winning indices.
private def listedRepair (checks : List Limits) (required : Limits) (recorded : CapacityMatch) :=
  let peak := ((required :: checks).map (·.below.size)).max?.getD 0
  let sizes := match recorded with
    | .exact k => [k]
    | .atLeast n => List.range' n (peak - n + 1)
  let allowed := sizes.filter required.passes
  let best := allowed.minOn? fun k => [(Limits.failedAt checks k).length,k]
  best.map fun k => (k,Limits.failedAt checks k)

private def sparse : Limits :=
  ⟨((List.range 8192).map fun k => k == 17 || k == 8191).toArray,true⟩
private def finalOnly : Limits := ⟨Array.replicate 8192 false,true⟩
private def tied : List Limits := [anySize,impossible]
private def finalBest : List Limits := [finalOnly,impossible,finalOnly]

#guard Limits.bestRepairKeeping tied sparse == some (17,[1])
#guard Limits.bestRepairKeeping tied sparse (.atLeast 18) == some (8191,[1])
#guard Limits.bestRepairKeeping finalBest sparse == some (8192,[1])
#guard Limits.bestRepair finalBest == (8192,[1])
#guard [tied,finalBest,[a,b,c,sparse]].all fun checks =>
  [sparse,finalOnly,anySize].all fun required =>
    [CapacityMatch.atLeast 0,.atLeast 18,.atLeast 8191,.atLeast huge,.exact 8190,.exact 8192].all
      fun recorded => Limits.bestRepairKeeping checks required recorded ==
        listedRepair checks required recorded

-- Keep the original positions across long stretches of passing checks.
private def manyScenes := (List.range 100000).map fun i =>
  if i == 0 || i == 34567 || i == 99999 then a else anySize

#guard Limits.failedAt manyScenes 1 == []
#guard Limits.failedAt manyScenes huge == [0,34567,99999]

end GamelibTest.VoiceConflict
