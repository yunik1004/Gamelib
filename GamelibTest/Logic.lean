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
