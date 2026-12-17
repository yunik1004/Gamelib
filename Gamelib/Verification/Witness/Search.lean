import Gamelib.Verification.Model.CTL
import Gamelib.Verification.Model.Lasso
import Std.Data.HashMap
import Std.Data.HashSet

/-! Search a finite model for one infinite path that avoids the goal.
An exit may still be available from states on that path. -/

namespace Gamelib
namespace Model
variable {S : Type} [DecidableEq S] (m : Model S) [Hashable S]

/-- Follow the first successor that can avoid the goal forever. A dead end repeats. -/
private def findLoop (start : S) (goal : S → Bool) : Option (Lasso S) := do
  let safe := Std.HashSet.ofList (← m.satisfying (.eg (.neg (.atom goal))))
  guard (safe.contains start)
  let mut seen : Std.HashMap S Nat := ∅
  let mut path := #[]
  let mut s := start
  for _ in [:m.states.length+1] do
    if let some i := seen.get? s then
      return ⟨(path.extract 0 i).toList,s,(path.extract (i+1) path.size).toList⟩
    seen := seen.insert s path.size
    path := path.push s
    s ← (m.successors s).find? safe.contains
  none

/-- Find a goal-avoiding path from `start` with a repeating loop. Return
`none` if the model or start is invalid or no witness is found. -/
def avoiding (start : S) (goal : S → Bool) :=
  (m.findLoop start goal).filter fun l =>
    l.read 0 == start && l.followsIndexed m && (l.stem ++ l.loop).all fun s => !goal s

theorem avoiding_sound {start : S} {goal : S → Bool} {l : Lasso S}
    (h : m.avoiding start goal = some l) :
    l.read 0 = start ∧ l.follows m ∧ ∀ s ∈ l.stem ++ l.loop, goal s = false := by
  unfold avoiding at h
  cases e : m.findLoop start goal with
  | none => simp [e] at h
  | some candidate =>
    simp [e,Option.filter,and_assoc,Lasso.followsIndexed_eq] at h
    obtain ⟨hs,hf,ha,hb,rfl⟩ := h
    exact ⟨hs,hf,fun s hmem => (List.mem_append.mp hmem).elim (ha s) (hb s)⟩

end Model

theorem Lasso.read_mem {S : Type} (l : Lasso S) (i : Nat) :
    l.read i ∈ l.stem ++ l.loop := by
  unfold read
  split
  · rename_i h
    apply List.mem_append_left
    simp [List.getElem?_eq_getElem h]
  · have h := Nat.mod_lt (i-l.stem.length) (show 0 < l.loop.length by simp [loop])
    apply List.mem_append_right
    simp [List.getElem?_eq_getElem h]

theorem Model.avoiding_never {S : Type} [DecidableEq S] [Hashable S]
    {m : Model S} {start : S} {goal : S → Bool} {l : Lasso S}
    (h : m.avoiding start goal = some l) (i : Nat) : goal (l.read i) = false :=
  (m.avoiding_sound h).2.2 _ (l.read_mem i)

end Gamelib
