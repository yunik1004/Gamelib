import Gamelib.Logic.Bands
import Gamelib.Logic.Basic
import Gamelib.Logic.Decision
import Gamelib.Logic.Ranking
import Gamelib.Logic.Specification

namespace GamelibTest.Logic
open Gamelib

private def rows : Decision Nat Nat := [
  onValue "first" (· ≤ 1) 10,
  onValue "second" (· == 1) 20,
  onValue "first" (· == 2) 30]

private def audit := rows.audit [0,1,2,3]
#guard rows.explain 1 == some ("first", 10)
#guard rows.allOutputs 1 == [10,20]
#guard rows.run 3 == none
#guard audit.gaps == [3]
#guard audit.overlaps == [(1,["first","second"])]
#guard audit.duplicates == ["first"]
#guard audit.unused == ["second"]
#guard !audit.unique
#guard !(rows.audit [0,2]).unique
#guard (Decision.audit (rows.take 1) [0,1]).unique

private def graph : Graph Nat Nat Unit := ⟨[0,1], (· == ·), fun n _ m => n + 1 == m⟩
private def rule := requires (Rule.has 0) () (.has 1)
example : Valid graph rule := (valid_iff_no_violations graph rule).mpr (by decide)
#guard violations {graph with nodes := [0]} rule == [0]
#guard violations graph (.both (.has 0) (.has 1)) == [0,1]

private def positive : Requirement Nat := ⟨"positive", fun n => n > 0⟩
private def spec : Specification Nat := ⟨"bound", [positive], []⟩
example : spec.Valid 1 := by simp [spec, Specification.Valid, positive]
example : ¬spec.Valid 0 := by simp [spec, Specification.Valid, positive]
private def empty : Rulebook Nat Unit := ⟨fun _ _ => False, [], []⟩
example : ¬empty.Valid 0 := by simp [Rulebook.Valid, empty]

private def order := preferBy (T := Nat × Nat) [ascending Prod.fst, ascending Prod.snd]
#guard order (1,2) (1,3) && order (1,2) (1,2)
#guard !order (2,0) (1,3)

end GamelibTest.Logic

namespace GamelibTest.Bands
open Gamelib

private def bracket (stop : Nat) : List (Band Bool) :=
  [⟨"low",0,some stop,false⟩,⟨"high",1000000,none,true⟩]

#guard Band.partitioned (bracket 1000000)
#guard Band.resolve (bracket 1000000) (by decide) 1000000
#guard !Band.resolve (bracket 1000000) (by decide) 999999
#guard (Band.audit (bracket 999999)).gaps == [999999]
#guard (Band.audit (bracket 1000001)).overlaps == [(1000000,["low","high"])]
#guard !Band.partitioned ([] : List (Band Unit))
#guard !Band.partitioned [⟨"finite",0,some 4,true⟩]
#guard Band.partitioned [⟨"empty",9,some 9,0⟩,⟨"all",0,none,1⟩]
#guard (Band.audit [⟨"empty",9,some 9,0⟩,⟨"all",0,none,1⟩]).unused == ["empty"]

private def base : Band Bool := ⟨"base",2,none,true⟩
private def constraints : List (Band Nat) := [⟨"a",3,none,0⟩,⟨"b",1,some 4,1⟩]
#guard (base.common constraints).any fun b =>
  b.label == "base" && b.output && b.first == 3 && b.stop == some 4
#guard (base.common (bracket 1000000)).isNone
#guard (Band.conflict constraints).isNone
#guard (Band.conflict ([] : List (Band Nat))).isNone
#guard (Band.conflict (bracket 1000000)).any fun (a,b) => a.label == "high" && b.label == "low"
#guard (Band.conflict [⟨"empty",7,some 7,()⟩]).isSome

private def bounded : Band Unit := ⟨"bounded",2,some 7,()⟩
#guard bounded.closest? 0 == some 2
#guard bounded.closest? 5 == some 5
#guard bounded.closest? 7 == some 6
#guard (Band.closest? {bounded with first := 7} 8).isNone
#guard (Band.closest? {bounded with first := 0, stop := some 0} 0).isNone
#guard base.closest? 1000000000 == some 1000000000

#guard match Band.fit [(0,bounded),(1,{bounded with first := 3,stop := none})] (fun _ => 9) with
  | .ok f => f 0 == 6 && f 1 == 9 && f 2 == 9
  | _ => false
#guard match Band.fit [(0,bounded),(0,{bounded with first := 7,stop := none})] id with
  | .error (k,x,y) => k == 0 && x.first == 7 && y.stop == some 7
  | _ => false

end GamelibTest.Bands
