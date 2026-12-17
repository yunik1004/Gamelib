import Gamelib.Verification.MountWaivers
import Gamelib.Verification.Mounts.Replay

namespace GamelibTest.MountWaivers
open Gamelib

private abbrev Plan := MountPlan Nat Unit Unit Nat Nat Nat Nat Unit
private abbrev Waiver := MountWaiver Nat Nat Nat

private def plan : Plan where
  parts s := [⟨⟨0,"signal",s⟩,[]⟩]
  accept r a := a.content == r
  rules s := [⟨0,[],[if s == 2 then 1 else 0],none⟩]
  compare _ a b := a.content == b.content
  changes _ _ _ := [⟨⟨0,[]⟩,⟨0,[]⟩,[()]⟩]

private def game : Gamelib.System Nat Unit Unit :=
  ⟨0,fun s _ => some ⟨min (s+1) 2,[]⟩⟩
private def zero : Waiver := ⟨0,⟨0,[]⟩,0⟩
private def one : Waiver := ⟨0,⟨0,[]⟩,1⟩
private def unused : Waiver := ⟨0,⟨0,[]⟩,2⟩
private def all := [one,unused,zero,one]

#guard plan.reviewWaivers all [] == .reviewed [] []
#guard plan.reviewWaivers all [0,1,2] == .reviewed
  [(0,⟨[],[zero],[one,unused]⟩),(1,⟨[zero],[],[one,unused]⟩),(2,⟨[one],[],[unused,zero]⟩)]
  [one,zero]
#guard plan.reviewWaivers [zero] [1,1] ==
  .reviewed [(1,⟨[zero],[],[]⟩),(1,⟨[zero],[],[]⟩)] [zero]

private def needed : WaiverSurvey Nat Nat Nat Nat → List Waiver
  | .reviewed _ active => active
  | .blocked _ _ => []

#guard (plan.reviewReachable all game [] 0).map needed == .exact []
#guard (plan.reviewReachable all game [()] 0).map needed == .throughLimit []
#guard (plan.reviewReachable all game [()] 1).map needed == .throughLimit [zero]
#guard (plan.reviewReachable all game [()] 2).map needed == .exact [one,zero]
#guard (plan.withWaivers all).audit 1 == []
#guard (plan.withWaivers all).auditStep 0 () ⟨1,[]⟩ ==
  [.comparison (.rejected ⟨0,[]⟩ ⟨0,[]⟩ 0 0 ())]
#guard (plan.withWaivers [one,zero]).findIssue game [()] 2 == .found [()]

private def broken : Plan := {plan with
  rules := fun s => if s == 0 then plan.rules s else [⟨0,[s],[],none⟩]}
#guard plan.activeWaivers all [] == .active []
#guard plan.activeWaivers all [0,1,2] == .active [one,zero]
#guard plan.activeReachable all game [()] 1 == .throughLimit (.active [zero])
#guard plan.activeReachable all game [()] 2 == .exact (.active [one,zero])
#guard broken.activeWaivers [] [0,2,1] == .blocked 2 [.atPath 0 [2] (.missingSlot 0 2)]

#guard broken.reviewWaivers all [0,2,1] == .blocked 2 [.atPath 0 [2] (.missingSlot 0 2)]
#guard broken.reviewReachable all game [()] 1 ==
  .throughLimit (.blocked 1 [.atPath 0 [1] (.missingSlot 0 1)])

#guard plan.findWaiverUse game zero [()] 1 == .found [()]
#guard plan.findWaiverUse game one [()] 1 == .cutoff
#guard plan.findWaiverUse game one [()] 2 == .found [(),()]
#guard plan.findWaiverUse game unused [()] 2 == .unreachable
#guard plan.findWaiverUse game zero [] 1 == .unreachable
#guard plan.findWaiverUse ({game with initial := 1}) zero [()] 0 == .found []
#guard plan.findWaiverChange all game [zero] [()] 1 == .cutoff
#guard plan.findWaiverChange all game [zero] [()] 2 == .found [(),()]
#guard plan.findWaiverChange all game [zero,one] [()] 2 == .unreachable
#guard plan.findWaiverChange all game [zero,one,unused] [()] 0 == .unreachable
#guard plan.waiverChanges all [zero] 1 == []
#guard plan.waiverChanges all [zero] 2 == [one]

-- The first rejection persists under both lists, but the next two swap.
private def many := {plan with rules := fun _ => [⟨0,[],[9,1,2,1],none⟩]}
#guard many.waiverChanges [one,one] [unused] 0 == [one,unused]
#guard many.findWaiverChange [one] game [unused] [()] 0 == .found []
#guard broken.findWaiverUse game zero [()] 2 == .unreachable

-- Compare the search against a scan of all reachable states of this chain.
private def compareLists (mask : Nat) :=
  let select := fun offset => [zero,one,unused].zipIdx.filterMap fun (w,i) =>
    if mask.testBit (offset+i) then some w else none
  let old := select 0
  let new := select 3
  let first := [0,1,2].find? fun s =>
    (plan.withWaivers old).audit s != (plan.withWaivers new).audit s
  match first with
  | none => plan.findWaiverChange old game new [()] 2 == RouteResult.unreachable
  | some n =>
    plan.findWaiverChange old game new [()] 2 == RouteResult.found (List.replicate n ()) &&
      plan.findWaiverChange old game new [()] (n-1) == RouteResult.cutoff

example : (List.range 64).all compareLists = true := by native_decide

private def largeSurvey :=
  let states := List.range 8192
  let exceptions := List.replicate 256 zero ++ [one,unused]
  match plan.reviewWaivers exceptions states with
  | .reviewed rows active => rows.map Prod.fst == states && active == [zero,one]
  | .blocked _ _ => false

example : largeSurvey = true := by native_decide

example : broken.reviewWaivers all (List.replicate 8192 0 ++ [2,1]) =
    .blocked 2 [.atPath 0 [2] (.missingSlot 0 2)] := by native_decide

private def compareSummaries (code : Nat) :=
  let states := (List.range 4).map fun i => code / 3^i % 3
  let selected := [zero,one,unused].zipIdx.filterMap fun (w,i) =>
    if (code / 81).testBit i then some w else none
  [plan,broken].all fun p =>
    p.activeWaivers selected states == (p.reviewWaivers selected states).summary

example : (List.range 648).all compareSummaries = true := by native_decide
example : plan.activeWaivers all (List.range 8192) = .active [one,zero] := by native_decide

end GamelibTest.MountWaivers
