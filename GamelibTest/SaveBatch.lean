import Gamelib.Verification.Save.Batch

namespace GamelibTest.SaveBatch
open Gamelib

private def source : SaveCodec Nat Nat :=
  ⟨id,fun n => if n = 0 then none else some n⟩
private def target : SaveCodec Nat Nat :=
  ⟨(· + 10),fun n => if n = 13 then none else if n = 14 then some 9 else some (n-10)⟩
private def migration : Migration Nat Unit Unit Nat Unit Unit :=
  ⟨fun n => if n = 1 then none else some n,List.singleton,List.singleton,fun n _ => n != 2⟩

private abbrev Issue := Migration.ConversionIssue Nat Nat Nat
private def batch := migration.checkedBatch source target
private def issues := migration.conversionIssues source target

#guard (batch []).toOption == some []
#guard (batch [6,5,6]).toOption == some [16,15,16]
#guard match batch [5,6,5,4,0] with
  | .error (3,.changedTarget 14 4 9) => true
  | _ => false
#guard issues [5,0,1,2,6,3,4,0] ==
  [(1,.unreadableSource),(2,.unsupported 1),(3,.progress 2 2),
   (5,.unreadableTarget 13),(6,.changedTarget 14 4 9),(7,.unreadableSource)]

private def records : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 =>
    let tails := records n
    (List.range 7).flatMap fun d => tails.map (d :: ·)

private def expected (n : Nat) : Option Issue :=
  match n with
  | 0 => some .unreadableSource
  | 1 => some (.unsupported 1)
  | 2 => some (.progress 2 2)
  | 3 => some (.unreadableTarget 13)
  | 4 => some (.changedTarget 14 4 9)
  | _ => none

private def compare (xs : List Nat) :=
  let failures := (List.range xs.length).filterMap fun i =>
    xs[i]?.bind fun d => (expected d).map (i,·)
  issues xs == failures &&
    match batch xs with
    | .ok ys => failures.isEmpty && ys == xs.map (· + 10)
    | .error hit => failures.head? == some hit

#guard ((List.range 5).flatMap records).all compare

private def many := List.replicate 100000 5
#guard (batch many).toOption.any fun ys => ys.length == 100000 && ys.all (· == 15)
#guard match batch (many ++ [3,1]) with
  | .error (100000,.unreadableTarget 13) => true
  | _ => false
#guard (issues (List.replicate 100000 2)).getLast? == some (99999,.progress 2 2)

end GamelibTest.SaveBatch
