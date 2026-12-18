import Gamelib.Verification.Reachability.Resume

namespace GamelibTest.ReachabilityResume
open Gamelib

private def graph (mask : Nat) : Gamelib.System Nat Nat Unit :=
  ⟨0,fun s a => if mask.testBit (3*s+a) then some ⟨a,[]⟩ else none⟩

-- Independent list queue, forward paths and linear visited-state checks.
private def reference (mask : Nat) (actions : List Nat) :
    Nat → List (Nat × List Nat) → List (Nat × List Nat)
  | 0, seen => seen
  | n+1, seen =>
    let prior := reference mask actions n seen
    match prior[n]? with
    | none => prior
    | some (s,path) =>
      actions.foldl (fun rows a =>
        if mask.testBit (3*s+a) && !rows.any (fun row => row.1 == a)
        then rows ++ [(a,path ++ [a])] else rows) prior

private def check (mask : Nat) (actions : List Nat) : Bool :=
  let game := graph mask
  let base := game.beginExplore actions
  (List.range 5).all fun a => (List.range 4).all fun b =>
    let got := (base.resume a).resume b
    let expected := reference mask actions (a+b) [(0,[])]
    got.discovered.toList == expected.map Prod.fst &&
    got.expanded == min (a+b) expected.length &&
    got.pending == expected.length - (a+b) &&
    got.complete == decide (expected.length ≤ a+b) &&
    [0,1,2,3].all fun s => got.route s == expected.lookup s

#guard (List.range 512).all fun mask => check mask [1,0,2,1] && check mask [2,1,0]

private def game : Gamelib.System Nat Nat Unit := ⟨0,fun _ a => some ⟨a,[]⟩⟩
private def exits : Nat → List Nat
  | 0 => [2,1,2]
  | 1 | 2 => [3,0]
  | _ => []

private def batch := (game.beginExploreBy exits).resume 2
#guard batch.discovered == #[0,2,1,3]
#guard batch.route 3 == some [2,3]
#guard !batch.complete && batch.pending == 2
#guard (batch.resume (10^30)).complete
#guard batch.snapshot.route 3 == (game.exploreBy exits 3).route 3

private def chain (n : Nat) :=
  let start := game.beginExploreBy (fun s => if s < n then [s,s+1,s+1] else [])
  let done := (List.range 1000).foldl (fun c _ => c.resume 100) start
  done.expanded == n && done.pending == 1 && done.discovered.size == n+1 &&
    (done.route n).map List.length == some n && (done.resume 1).complete
#guard chain 100000

private def wide :=
  let start := game.beginExploreBy (fun s => if s == 0 then List.range 100001 else [])
  let first := start.resume 1
  first.pending == 100000 && first.route 100000 == some [100000] &&
    (first.resume 100000).complete
#guard wide

end GamelibTest.ReachabilityResume
