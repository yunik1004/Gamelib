import Gamelib.Verification.Save.Loss
import Gamelib.Verification.Reachability.Path

namespace GamelibTest.SaveLoss
open Gamelib

private def game (code : Nat) : Gamelib.System Nat Nat Unit :=
  ⟨0,fun s a =>
    let t := (code >>> (2 * (2*s+a))) % 4
    if t == 3 then none else some ⟨t,[]⟩⟩

private def rooms : Gamelib.System Nat Nat Unit :=
  ⟨0,fun s a => if a == 0 then some ⟨min 2 (s+1),[]⟩ else some ⟨2,[]⟩⟩
private def menu (s : Nat) := if s == 0 then [0] else [1,0]
private def checkpoint (s : Nat) := s == 2
private def changed : SaveCodec Nat Nat := ⟨(· % 2),some⟩
private def broken : SaveCodec Nat Nat := ⟨id,fun _ => none⟩

#guard changed.diagnoseLoss rooms checkpoint [0,1] 1 == .found [1] 2 (.changed 0 0)
#guard changed.diagnoseLossBy rooms checkpoint menu 1 == .cutoff
#guard changed.diagnoseLossBy rooms checkpoint menu 2 == .found [0,1] 2 (.changed 0 0)
#guard changed.diagnoseLossBy rooms checkpoint (fun _ => []) 0 == .unreachable
#guard broken.diagnoseLoss rooms (fun _ => true) [] 0 == .found [] 0 (.unreadable 0)
#guard broken.diagnoseLossBy rooms checkpoint menu 2 == .found [0,1] 2 (.unreadable 2)
#guard broken.diagnoseLossBy rooms (fun _ => false) menu 3 == .unreachable

-- Check all partial transition tables on three states and two actions.
-- A shortest route has at most two inputs. List ties in menu order.
private def agrees (code : Nat) :=
  let m := game code
  let paths := [[],[0],[0,1],[0,0]]
  let first := paths.find? fun xs => (m.endpointBy menu 0 xs).any checkpoint
  let expected := fun (why : SaveCodec.Issue Nat Nat) =>
    match first with
    | some xs => RouteReport.found xs 2 why
    | none => .unreachable
  changed.diagnoseLossBy m checkpoint menu 3 == expected (.changed 0 0) &&
  broken.diagnoseLossBy m checkpoint menu 3 == expected (.unreadable 2)

#guard (List.range 4096).all agrees

end GamelibTest.SaveLoss
