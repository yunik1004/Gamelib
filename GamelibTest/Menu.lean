import Gamelib.Verification.Observation.Availability
import Gamelib.Verification.Reachability.Menu
import Gamelib.Verification.Model.System

namespace GamelibTest.Menu
open Gamelib

private def rooms : Gamelib.System Nat Nat Unit :=
  ⟨0,fun s a => match s,a with
    | 0,1 | 0,2 => some ⟨1,[]⟩
    | 1,3 => some ⟨2,[]⟩
    | 2,4 | 2,5 => some ⟨3,[]⟩
    | _,_ => none⟩
private def shown : Nat → List Nat
  | 0 => [2,1]
  | 1 => [3]
  | _ => []

#guard rooms.missingInput? shown [0,5,5,4] 2 == some 5
#guard rooms.findMissingInput shown [0,5,4] 2 == .found [2,3] 2 5
#guard rooms.findMissingInput shown [0,4,5] 1 == .cutoff
#guard rooms.findMissingInput shown [0,1,2,3] 3 == .unreachable
#guard rooms.findMissingInputBy shown (fun s => [s+2]) 2 == .found [2,3] 2 4
#guard rooms.findMissingInput (fun _ => []) [9,1] 0 == .found [] 0 1

-- Apply the exhaustive result directly to a model certificate.
example {S E : Type} [DecidableEq S] [Hashable S] (m : Gamelib.System S Bool E)
    (menu : S → List Bool) (states : List S) (rule : Check S)
    (ok : m.certifiesBy states menu rule)
    (clear : m.findMissingInput menu [true,false] states.length = .unreachable)
    {s : S} (reach : m.Reachable s) : rule.test s :=
  m.certifiedBy states menu rule ok
    (m.findMissingInput_covers menu clear (by intro a; cases a <;> decide)) reach

-- Two states, two buttons. Each transition rejects or goes to either state.
private def game (code : Nat) : Gamelib.System Nat Nat Unit :=
  ⟨0,fun s a =>
    let t := code / 3^(2*s+a) % 3
    if t == 2 then none else some ⟨t,[]⟩⟩

private def checkMenus (code : Nat) :=
  let m := game code
  (List.range 16).all fun mask =>
    let menu := fun s => [0,1].filter fun a => mask.testBit (2*s+a)
    let issue := fun s => [0,1].find? fun a =>
      (m.step s a).isSome && !mask.testBit (2*s+a)
    -- An unrestricted shortest setup needs at most one step.
    let expected := [[],[0],[1]].findSome? fun xs => do
      let s ← m.endpoint 0 xs
      let a ← issue s
      return RouteReport.found xs s a
    m.findMissingInput menu [0,1] 2 == expected.getD .unreachable

#guard (List.range 81).all checkMenus

private def stale (s : Nat) := if s == 1 then [3,9,9] else shown s

#guard Gamelib.System.availabilityAttempts stale (fun _ => [9,2,2,1]) 1 == [3,9,2,1]
#guard rooms.diagnoseAvailability stale [] 1 == .cutoff
#guard rooms.diagnoseAvailability stale [] 2 ==
  .rejected [2] 1 9 (.unexpectedRejection 9)
#guard rooms.diagnoseAvailability shown [5,4] 2 == .cutoff
#guard rooms.diagnoseAvailability shown [5,4] 3 ==
  .failed [2,3] 2 5 3 [] (.unexpectedAcceptance 5)
#guard rooms.diagnoseAvailabilityBy shown (fun s => [s+2]) 3 ==
  .failed [2,3] 2 4 3 [] (.unexpectedAcceptance 4)
#guard rooms.diagnoseAvailability shown [] 4 == .unreachable

#guard
  letI : Hashable Nat := ⟨fun _ => 0⟩
  let extra := fun s : Nat => if s == 2 then [5,4,5] else [9,9]
  rooms.diagnoseAvailabilityByIndexed shown extra [0,2,0] 2 == .cutoff &&
    rooms.diagnoseAvailabilityByIndexed shown extra [1,1] 3 ==
      .failed [2,3] 2 5 3 [] (.unexpectedAcceptance 5) &&
    rooms.diagnoseAvailabilityByIndexed stale extra [0,1] 2 ==
      .rejected [2] 1 9 (.unexpectedRejection 9)

-- Both screens accept their displayed actions. Only the second has hidden shortcuts.
private def wide : Gamelib.System Nat Nat Nat :=
  ⟨0,fun s a =>
    if s == 0 && 1 ≤ a && a ≤ 1024 then some ⟨1,[a]⟩
    else if s == 1 && 2000 ≤ a && a < 3024 then some ⟨1,[]⟩
    else if s == 1 && (a == 3500 || a == 3501) then some ⟨2,[s,a]⟩
    else none⟩

#guard
  let menu := fun s : Nat => if s == 0 then 1024 :: List.range' 1 1024 else List.range' 2000 1024
  let extra := fun s : Nat => if s == 1 then [2000,3501,3500,3501] else []
  wide.diagnoseAvailabilityByIndexed menu extra [0,1,1] 2 ==
    .failed [1024] 1 3501 2 [1,3501] (.unexpectedAcceptance 3501)

-- Four and five combined entries must preserve the same first mismatch.
#guard [[5,4],[5,4,5]].all fun extra =>
  wide.diagnoseAvailabilityByIndexed (fun _ => [3,3]) (fun _ => extra) [0] 1 ==
    .failed [] 0 5 1 [5] (.unexpectedAcceptance 5) &&
  wide.diagnoseAvailabilityByIndexed (fun _ => [0,0]) (fun _ => extra) [0] 1 ==
    .rejected [] 0 0 (.unexpectedRejection 0)

private def panel : Gamelib.System Bool Bool Nat :=
  ⟨false,fun s a => if s == a then none else some ⟨a,if s then [2,3] else [1]⟩⟩

#guard panel.diagnoseAvailability (fun _ => []) [true,false] 0 == .cutoff
#guard panel.diagnoseAvailability (fun _ => [false]) [true] 1 ==
  .rejected [] false false (.unexpectedRejection false)
#guard panel.diagnoseAvailability (fun s => if s then [] else [true]) [false,true] 2 ==
  .failed [true] true false false [2,3] (.unexpectedAcceptance false)
#guard panel.diagnoseAvailability (fun s => [!s]) [true,false] 3 == .unreachable

-- Check both mismatch directions. Try displayed buttons before hidden inputs.
private def checkAgreement (code : Nat) :=
  let m := game code
  (List.range 16).all fun mask =>
    let shownAt := fun s a => mask.testBit (2*s+a)
    let menu := fun s => [0,1].filter (shownAt s)
    let expected := [[],[0],[1]].findSome? fun xs => do
      let s ← m.endpoint 0 xs
      if let some a := (menu s).find? fun a => (m.step s a).isNone then
        return InputReport.rejected xs s a (Gamelib.System.AvailabilityIssue.unexpectedRejection a)
      let a ← [0,1].find? fun a => !shownAt s a && (m.step s a).isSome
      let c ← m.step s a
      return .failed xs s a c.state c.signals (.unexpectedAcceptance a)
    let candidates := fun _ : Nat => [0,1]
    let actual := m.diagnoseAvailabilityBy menu candidates 3
    actual == expected.getD .unreachable && m.diagnoseAvailability menu [0,1] 3 == actual &&
      [[],[0],[1,1],[1,0,1]].all fun states =>
        m.diagnoseAvailabilityByIndexed menu candidates states 3 == actual

#guard (List.range 81).all checkAgreement

end GamelibTest.Menu
