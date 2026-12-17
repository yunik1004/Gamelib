import Gamelib.Core.Grouping.Distinct
import Gamelib.Space.Network
import Std.Data.HashMap

/-! Propagate a goal set backward through a finite transition graph. -/

namespace Gamelib.Model
variable {S : Type} [DecidableEq S] [Hashable S]

private abbrev Parents (S : Type) [DecidableEq S] [Hashable S] := Std.HashMap S (List S)

private def addEdges (s : S) (table : Parents S) (targets : List S) :=
  targets.foldl (fun acc t => acc.insert t (s :: acc.getD t [])) table

private theorem mem_addEdges (s : S) (table : Parents S) (targets : List S) (x y : S) :
    x ∈ (addEdges s table targets).getD y [] ↔
      x ∈ table.getD y [] ∨ x = s ∧ y ∈ targets := by
  induction targets generalizing table with
  | nil => simp [addEdges]
  | cons t ts ih =>
    rw [show addEdges s table (t :: ts) =
      addEdges s (table.insert t (s :: table.getD t [])) ts from rfl,ih]
    by_cases h : t = y <;> simp [Std.HashMap.getD_insert,h] <;> grind

variable (next : S → List S)

private def index (states : List S) : Parents S :=
  states.foldl (fun acc s => addEdges s acc (next s)) ∅

private theorem mem_index (states : List S) (x y : S) :
    x ∈ (index next states).getD y [] ↔ x ∈ states ∧ y ∈ next x := by
  suffices ∀ table : Parents S,
      x ∈ (states.foldl (fun acc s => addEdges s acc (next s)) table).getD y [] ↔
      x ∈ table.getD y [] ∨ x ∈ states ∧ y ∈ next x by
    simpa [index] using this ∅
  induction states with
  | nil => simp
  | cons s ss ih =>
    intro table
    rw [List.foldl_cons,ih,mem_addEdges,List.mem_cons]
    grind

-- Keep the first discovery order, including ties within a layer.
private def wave (parents : Parents S) (seen : Std.HashSet S) (layer : List S) :=
  distinctFirst ((layer.flatMap (fun x => parents.getD x [])).filter fun y => !seen.contains y)

private def spread (parents : Parents S) (seen : Std.HashSet S) (acc layer : List S) :
    Nat → List S
  | 0 => acc.reverse
  | n+1 =>
    if layer.isEmpty then acc.reverse else
    let marked := seen.insertMany layer
    spread parents marked (layer.reverse ++ acc) (wave parents marked layer) n

/-- Start at the goals and expand predecessors in reverse source order.
Only states in the supplied list may precede a goal. -/
def backward (states goals : List S) :=
  spread (index next states) ∅ [] goals (states.length + 1)

private theorem spread_spec (states goals : List S) (seen : Std.HashSet S) (acc layer : List S)
    (fuel : Nat) (enough : (states.filter fun x => !acc.contains x).length ≤ fuel)
    (marked : ∀ x, x ∈ seen ↔ x ∈ acc)
    (inside : layer ⊆ states) (fresh : ∀ x ∈ layer, x ∉ acc)
    (seeds : goals ⊆ layer ++ acc)
    (sound : ∀ x ∈ layer ++ acc, ∃ g ∈ goals, PathTo next x g)
    (closed : ∀ y ∈ acc, ∀ x ∈ states, y ∈ next x → x ∈ layer ++ acc)
    (x : S) (hx : x ∈ states)
    (valid : ∀ s ∈ states, ∀ t ∈ next s, t ∈ states) :
    x ∈ spread (index next states) seen acc layer fuel ↔ ∃ g ∈ goals, PathTo next x g := by
  induction fuel generalizing seen acc layer
  all_goals
    have finish (empty : layer = []) :
        x ∈ acc.reverse ↔ ∃ g ∈ goals, PathTo next x g := by
      subst layer
      simp only [List.nil_append] at seeds sound closed
      rw [List.mem_reverse]
      refine ⟨sound x,?_⟩
      rintro ⟨g,hg,path⟩
      suffices ∀ a b, PathTo next a b → a ∈ states → b ∈ acc → a ∈ acc from
        this _ _ path hx (seeds hg)
      intro a b route
      induction route with
      | here => exact fun _ h => h
      | step edge _ ih => exact fun ha hb => closed _ (ih (valid _ ha _ edge) hb) _ ha edge
    have less (ne : layer ≠ []) :
        (states.filter fun x => !(layer ++ acc).contains x).length <
        (states.filter fun x => !acc.contains x).length := by
      obtain ⟨y,mem⟩ := List.exists_mem_of_ne_nil _ ne
      exact Network.remaining_lt states acc layer (inside mem) (fresh y mem) mem
  · exact finish (by apply Classical.byContradiction; intro h; have := less h; omega)
  rename_i n ih
  rw [spread]
  split
  · exact finish (by simpa using ‹layer.isEmpty = true›)
  rename_i ne
  have lt := less (by simpa using ne)
  let nextSeen := seen.insertMany layer
  let nextAcc := layer.reverse ++ acc
  let parents := index next states
  let more := wave parents nextSeen layer
  have inAcc (y : S) : y ∈ nextAcc ↔ y ∈ layer ++ acc := by simp [nextAcc]
  have indexOk (y : S) : y ∈ nextSeen ↔ y ∈ nextAcc := by
    simp [nextSeen,marked,nextAcc,or_comm]
  have mem (y : S) :
      y ∈ more ↔ (∃ z ∈ layer, y ∈ states ∧ z ∈ next y) ∧ y ∉ nextAcc := by
    simp [more,wave,parents,distinctFirst_eq,mem_index,indexOk]
  apply ih nextSeen nextAcc more
  · have eq : nextAcc.contains = (layer ++ acc).contains := by
      funext y
      exact Bool.eq_iff_iff.mpr (by simp [inAcc])
    rw [eq]
    omega
  · exact indexOk
  · intro y hy
    obtain ⟨⟨_,_,hs,_⟩,_⟩ := (mem y).mp hy
    exact hs
  · exact fun y hy => ((mem y).mp hy).2
  · exact fun {y} hy => List.mem_append_right _ ((inAcc y).mpr (seeds hy))
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · obtain ⟨⟨z,hz,_,edge⟩,_⟩ := (mem y).mp h
      obtain ⟨g,hg,path⟩ := sound z (List.mem_append_left _ hz)
      exact ⟨g,hg,.step edge path⟩
    exact sound y ((inAcc y).mp h)
  · intro z hz y hy edge
    by_cases h : y ∈ nextAcc
    · exact List.mem_append_right _ h
    rcases List.mem_append.mp ((inAcc z).mp hz) with here | prior
    · exact List.mem_append_left _ ((mem y).mpr ⟨⟨z,here,hy,edge⟩,h⟩)
    exact absurd ((inAcc y).mpr (closed z prior y hy edge)) h

theorem mem_backward (states goals : List S)
    (valid : ∀ s ∈ states, ∀ t ∈ next s, t ∈ states) (sub : goals ⊆ states)
    (x : S) (hx : x ∈ states) :
    x ∈ backward next states goals ↔ ∃ g ∈ goals, PathTo next x g := by
  apply spread_spec next states goals ∅ [] goals _ _ (by simp) sub (by simp)
    (by simp) _ (by simp) x hx valid
  · exact Nat.le.step (List.length_filter_le _ _)
  · intro y hy
    exact ⟨y,by simpa using hy,.here y⟩

end Gamelib.Model
