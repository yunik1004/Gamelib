import Gamelib.Core.History
import Gamelib.Space.Basic

namespace Gamelib.Rect

/-- A free rectangle has positive area, lies inside the container and avoids all blockers. -/
def clear (outer : Rect) (blockers : List Rect) (area : Rect) :=
  outer.fits area && blockers.all fun b => !area.overlaps b

private def origins (outer : Rect) (blockers : List Rect) (size : Point2) :=
  let xs := outer.x :: blockers.map (fun b => b.x+b.width)
  let ys := outer.y :: blockers.map (fun b => b.y+b.height)
  xs.flatMap fun x => ys.map fun y => Rect.mk x y size.1 size.2

/-- Try only the container origin and blocker edges, independent of pixel dimensions. -/
def findSpace (outer : Rect) (blockers : List Rect) (size : Point2) : Option Rect :=
  (origins outer blockers size).find? (clear outer blockers)

private theorem edge (base cap : Nat) (xs : List Nat) (h : base ≤ cap) :
    ∃ x ∈ base :: xs, base ≤ x ∧ x ≤ cap ∧ ∀ u ∈ xs, u ≤ cap → u ≤ x := by
  obtain ⟨x,hx,high,stable⟩ := boundaryRepresentative (base::xs) cap ⟨base,by simp,h⟩
  exact ⟨x,hx,(stable base (by simp)).mp h,high,
    fun u hu => (stable u (List.mem_cons_of_mem _ hu)).mp⟩

theorem findSpace_sound {outer area : Rect} {blockers : List Rect} {size : Point2}
    (found : outer.findSpace blockers size = some area) :
    area.width = size.1 ∧ area.height = size.2 ∧ outer.clear blockers area := by
  have member := List.mem_of_find?_eq_some found
  simp only [origins,List.mem_flatMap,List.mem_map] at member
  obtain ⟨_,_,_,_,rfl⟩ := member
  exact ⟨rfl,rfl,List.find?_some found⟩

private theorem move_clear (r b : Rect) (x y : Nat) (hx : x ≤ r.x) (hy : y ≤ r.y)
    (ex : b.x+b.width ≤ r.x → b.x+b.width ≤ x)
    (ey : b.y+b.height ≤ r.y → b.y+b.height ≤ y)
    (h : r.overlaps b = false) : ({r with x,y} : Rect).overlaps b = false := by
  simp [overlaps] at *
  omega

theorem findSpace_iff (outer : Rect) (blockers : List Rect) (size : Point2) :
    (outer.findSpace blockers size).isSome ↔
      ∃ r : Rect, r.width = size.1 ∧ r.height = size.2 ∧ outer.clear blockers r := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp h
    exact ⟨r,findSpace_sound hr⟩
  · rintro ⟨r,w,h,ok⟩
    simp only [clear,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨fit,free⟩ := ok
    simp [fits] at fit
    obtain ⟨x,mx,lx,hx,ex⟩ := edge outer.x r.x (blockers.map fun b => b.x+b.width) (by omega)
    obtain ⟨y,my,ly,hy,ey⟩ := edge outer.y r.y (blockers.map fun b => b.y+b.height) (by omega)
    rw [findSpace,List.find?_isSome]
    refine ⟨{r with x,y},List.mem_flatMap.mpr ⟨x,mx,List.mem_map.mpr ⟨y,my,?_⟩⟩,?_⟩
    · simp [← w,← h]
    · simp only [clear,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true']
      refine ⟨by simp [fits]; omega,fun b hb => move_clear r b x y hx hy ?_ ?_ (free b hb)⟩
      · exact ex _ (List.mem_map.mpr ⟨b,hb,rfl⟩)
      · exact ey _ (List.mem_map.mpr ⟨b,hb,rfl⟩)

end Gamelib.Rect
