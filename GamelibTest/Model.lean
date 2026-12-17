import Gamelib.Verification.Model

namespace GamelibTest.Model
open Gamelib

private def branch : Gamelib.Model Nat := ⟨[0,1,2],fun s =>
  if s == 0 then [0,1] else if s == 1 then [2] else []⟩
private def goal : CTL Nat := .atom (· == 2)
#guard branch.deadlocks (· == 2) == []
#guard branch.deadlocks (fun _ => false) == [2]
#guard branch.holds 0 (.ag (.ef goal)) == some true
#guard branch.holds 0 (.af goal) == some false
#guard branch.holds 0 (.eg (.neg goal)) == some true
#guard branch.holds 1 (.au (.atom (· == 1)) goal) == some true
#guard branch.holds 0 (.eu (.atom (· == 0)) goal) == some false
#guard branch.holds 2 (.ax goal) == some true
#guard branch.holds 3 goal == none
#guard ({branch with states := [0,1]}).holds 0 goal == none
#guard ({branch with states := [0,1,2,2]}).holds 0 goal == none
private def parallelEdges : Gamelib.Model Nat := ⟨[0,1,2,3],fun s =>
  if s == 0 then [1,1] else if s == 3 then [3] else [3,3]⟩
#guard parallelEdges.satisfying (.ef (.atom (· == 3))) == some [3,2,1,0]
#guard parallelEdges.satisfying (.eu (.atom (· != 1)) (.atom (· == 3))) == some [3,2]

private def run : Lasso Nat := ⟨[0,1],2,[]⟩
#guard run.follows branch
#guard !({run with rest := [1]}).follows branch
#guard run.holds (.eventually (.always (.atom (· == 2))))
#guard !run.holds (.always (.eventually (.atom (· == 1))))
private def cycle : Lasso Nat := ⟨[2],0,[1]⟩
#guard cycle.holds (.always (.implies (.atom (· == 1)) (.next (.atom (· == 0)))))
#guard cycle.weakFair (· == 1) (· == 2)
#guard !cycle.strongFair (· == 1) (· == 2)
#guard !cycle.weakFair (fun _ => true) (· == 2)

end GamelibTest.Model

namespace GamelibTest.Model
open Gamelib

-- Independent forward expansion for every relation on three states.
private def agreesWithForward (mask : Nat) : Bool :=
  let nodes := [0,1,2]
  let m : Gamelib.Model Nat :=
    ⟨nodes,fun s => nodes.filter fun t => mask.testBit (3*s+t)⟩
  [false,true].all fun universal =>
    let target := fun s : Nat => s == 2
    let p := if universal then CTL.af (.atom target) else CTL.ef (.atom target)
    let expand := fun (known : List Nat) => nodes.filter fun s =>
      target s || (if universal then (m.successors s).all known.contains
        else (m.successors s).any known.contains)
    let result := Nat.repeat expand 3 []
    (m.satisfying p).any fun actual =>
      nodes.all fun s => actual.contains s == result.contains s

#guard (List.range 512).all agreesWithForward
private def duplicate : Gamelib.Model Nat := ⟨[0,1],fun _ => [1,1]⟩
#guard duplicate.holds 0 (.af (.atom (· == 1))) == some true

example (s : Nat) (h : PathTo branch.next 0 s) : decide (s ≤ 2) = true :=
  branch.invariant (by decide) (by decide) h ⟨"bounded",fun i => decide (i ≤ 2)⟩ (by decide)

end GamelibTest.Model

namespace GamelibTest.Certificate
open Gamelib
private def meter : Gamelib.System Nat Bool Unit :=
  ⟨0,fun s a => some ⟨if a then min 2 (s+1) else s-1,[]⟩⟩
private def bounded : Check Nat := ⟨"cap",fun n => n ≤ 2⟩
#guard !meter.certifies [0,1] [false,true] bounded
example (s : Nat) (h : meter.Reachable s) : s ≤ 2 := by
  have ok := meter.certified [0,1,2] [false,true] bounded (by decide)
    (fun a => by cases a <;> decide) h
  exact of_decide_eq_true ok

private def door : Gamelib.System Bool Bool Nat :=
  ⟨false,fun s a => if s then none else some ⟨a,[1,2]⟩⟩

#guard (door.model [false,true] [true,true,false]).next false == [true,true,false]
#guard (door.model [false,true] [true,false]).next true == []
#guard (door.model [false,true] [false]).playable? false id == some false
#guard (door.model [false,true] [true]).playable? false id == some true
#guard (door.model [false] [true]).playable? false id == none
#guard door.replay [true,true] |>.isNone

example : PathTo (door.model [false] [true]).next false true :=
  (door.model_path_iff_run _ _ _ _).mpr ⟨[true],List.Subset.refl _,[1,2],rfl⟩

example (s : Bool) : door.Reachable s ↔
    PathTo (door.model [false,true] [false,true]).next false s :=
  door.reachable_iff_model_path _ _ (by intro a; cases a <;> decide) s

example (xs : List Bool) (c : Change Bool Nat) (h : door.replay xs = some c) :
    ∃ ys ⊆ [false,true], ∃ d, door.runFrom c.state ys = some d ∧ d.state = true := by
  have ok : (door.model [false,true] [false,true]).playable door.initial id := by
    apply (Model.playable_iff _ _ _).mpr
    refine ⟨by decide,by decide,?_⟩
    intro s _
    cases s with
    | false => exact ⟨true,.step (by decide) (.here _),rfl⟩
    | true => exact ⟨true,.here _,rfl⟩
  exact ((door.model_playable_iff _ _ _).mp ok).2.2 xs
    (by intro a _; cases a <;> decide) c h

private def ranked : Progress Nat := ⟨[0,1],fun n => [n-1],(· == 0),id⟩
example : ranked.model.playable 1 ranked.goal :=
  ranked.playable (ranked.checked (by decide)) (by decide) (by decide)

private def repeated := {ranked with states := [0,1,1]}
#guard repeated.faults.isEmpty
#guard repeated.model.playable? 1 repeated.goal == none

end GamelibTest.Certificate
