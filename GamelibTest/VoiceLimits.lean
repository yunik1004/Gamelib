import Gamelib.Time.VoiceLimits

namespace GamelibTest.VoiceLimits
open Gamelib VoicePool

-- The first passing size and the first permanently safe size can differ.
private def a : Limits := ⟨#[false,true,false],true⟩
private def b : Limits := ⟨#[false,false],true⟩
private def c : Limits := ⟨#[false,false,true],false⟩

#guard a.minimum == some 1
#guard a.safeFrom == some 3
#guard c.minimum == some 2
#guard c.safeFrom == none
#guard (Limits.shared [a,b]).minimum == some 3
#guard (Limits.shared [a,c]).minimum == none
#guard (Limits.shared []).safeFrom == some 0
#guard (Limits.shared [a,b]).passes (10^80)
#guard !(Limits.shared [a,b,c]).passes (10^80)

private def profiles (n : Nat) :=
  (List.range (2^(n+1))).map fun mask =>
    (⟨((List.range n).map mask.testBit).toArray,mask.testBit n⟩ : Limits)

-- Check every pair of profiles with peaks through four. Include capacities
-- above both peaks in the reference scan.
private def compare (x y : Limits) :=
  let profile := Limits.shared [x,y]
  let good := fun k => x.passes k && y.passes k
  let sizes := List.range 8
  sizes.all (fun k => profile.passes k == good k) &&
    profile.minimum == sizes.find? good &&
    profile.safeFrom == sizes.find? fun n => sizes.all fun k => k < n || good k

private def casesToCheck := (List.range 5).flatMap profiles
#guard casesToCheck.all fun x => casesToCheck.all (compare x)

private def row (i : Nat) : Booking Unit Nat := ⟨(),i,⟨0,1,by decide⟩⟩
private def policy : Allocation Nat := .stealing (fun _ _ => some 0)

-- Any subset of sizes through peak demand can be selected by a duration test.
private def checkMask (n bits : Nat) :=
  let count := fun ds : List (Voice Nat × Nat) => (ds.map Prod.snd).sum
  let profile := policy.limits () ((List.range n).map row) (fun ds => bits.testBit (count ds))
  profile.below.size == n &&
    (List.range (n+3)).all fun k => profile.passes k == bits.testBit (min k n)

#guard (List.range 8).all fun n => (List.range (2^(n+1))).all (checkMask n)

end GamelibTest.VoiceLimits
