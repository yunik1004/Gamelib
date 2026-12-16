import Gamelib.Presentation.CueConflict

namespace GamelibTest.CueConflict
open Gamelib

private abbrev Rule := CueRule Unit Unit Nat
private abbrev Trace := Timeline Nat (Cue Unit Unit Nat)

private def rule (ids : List Nat) (low high : Nat) (le : low ≤ high := by decide) : Rule :=
  ⟨⟨0,()⟩,(),ids,⟨0,2,by decide⟩,⟨low,high,le⟩⟩
private def cue (t id : Nat) : Timed Nat (Cue Unit Unit Nat) := ⟨t,(),(),id⟩
private def plan (rs : List Rule) : CuePlan Unit Unit Nat :=
  ⟨⟨[(1,[()]),(2,[()]),(3,[()])]⟩,rs⟩

private def a := rule [1] 1 1
private def b := rule [2] 1 1
private def c := rule [3] 1 1
private def cap := rule [1,2] 0 1
private def p := plan [a,c,b,cap]
private def fixed := [cue 0 3]
private def core := [0,2,3]

#guard p.diagnoseCompletion 1 2 fixed == .conflict core
#guard p.completionWitness? 1 2 fixed core 0 == some [cue 1 2]
#guard p.completionWitness? 1 2 fixed core 2 == some [cue 1 1]
#guard p.completionWitness? 1 2 fixed core 3 == some [cue 1 1,cue 1 2]
#guard p.completionWitness? 1 2 fixed core 1 == none
#guard (p.selectRules core).relevant fixed == []
#guard (plan [a,a,b,cap]).diagnoseCompletion 0 2 [] == .conflict [1,2,3]
#guard (plan [a,b,cap]).diagnoseCompletion 1 2 [cue 0 1] == .conflict [1,2]
#guard (plan [a,b,cap]).diagnoseCompletion 1 2 [cue 0 1,cue 0 2] == .conflict [2]
#guard (plan [a,b]).diagnoseCompletion 3 2 [cue 0 1] == .conflict [1]
#guard (plan [a,cap]).diagnoseCompletion 1 2 [cue 0 1] == .completed []
#guard (plan [a,b]).diagnoseCompletion 1 2 [cue 0 1] == .completed [cue 1 2]
#guard (plan []).diagnoseCompletion 1 2 [] == .completed []
#guard (plan [a]).diagnoseCompletion 0 1 [] == .issues [.unfinished 0 2]
#guard (plan [a]).diagnoseCompletion 0 2 [cue 1 2] == .issues [.unexpected 0]
#guard (plan [a]).diagnoseCompletion 0 2 [cue 3 1] == .issues [.future 0,.unexpected 0]
#guard (plan [rule [4] 1 1]).diagnoseCompletion 0 2 [] == .issues [.variant 0 4 .missing]
#guard (plan [rule [] 1 1]).diagnoseCompletion 0 2 [] == .issues [.noVariants 0]
#guard (plan [rule [1] 0 0]).diagnoseCompletion 1 2 [cue 0 1] == .issues [.count 0 1]

private def check (q : CuePlan Unit Unit Nat) (xs : Trace) :=
  match q.diagnoseCompletion 1 2 xs with
  | .issues errors => !errors.isEmpty && !q.canComplete 1 2 xs
  | .completed ys => q.completion? 1 2 xs == some ys && q.accepts 2 (xs ++ ys)
  | .conflict group =>
    let selected := q.selectRules group
    !group.isEmpty && !selected.canComplete 1 2 (selected.relevant xs) &&
      group.all fun i =>
        let rest := q.selectRules (group.erase i)
        match q.completionWitness? 1 2 xs group i, q.rules[i]? with
        | some ys, some r =>
          rest.accepts 2 (rest.relevant xs ++ ys) && !r.satisfied (xs ++ ys) &&
            rest.rules.all (·.satisfied (xs ++ ys))
        | _,_ => false

private def pool := [a,b,c,cap,rule [1,3] 0 1,rule [2,3] 1 1]
#guard pool.all fun x => pool.all fun y => pool.all fun z =>
  [[],[cue 0 1],[cue 0 3],[cue 0 1,cue 0 2]].all (check (plan [x,y,z]))

end GamelibTest.CueConflict
