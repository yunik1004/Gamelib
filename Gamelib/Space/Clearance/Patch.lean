import Gamelib.Core.NatRange
import Gamelib.Space.Rect

namespace Gamelib.Rect

-- Columns from start up to x have already passed the test.
private def runWidth (test : Nat → Bool) (width : Nat) : Nat → Nat → Nat → Option Nat
  | fuel, start, x =>
    if x + fuel < start + width then none
    else if start + width ≤ x then some start
    else match fuel with
      | 0 => none
      | n+1 => runWidth test width n (if test x then start else x+1) (x+1)

private def RunAt (test : Nat → Bool) (width start stop a : Nat) : Prop :=
  start ≤ a ∧ a + width ≤ stop ∧ ∀ i, a ≤ i → i < a + width → test i

private theorem runWidth_spec (test : Nat → Bool) (width fuel start x : Nat)
    (le : start ≤ x) (ok : ∀ i, start ≤ i → i < x → test i) :
    match runWidth test width fuel start x with
    | some a => RunAt test width start (x + fuel) a
    | none => ∀ a, ¬ RunAt test width start (x + fuel) a := by
  induction fuel generalizing start x with
  | zero =>
    rw [runWidth]
    by_cases short : x + 0 < start + width
    · rw [ite_eq_left short]
      rintro a ⟨_,_,_⟩
      omega
    rw [ite_eq_right short]
    by_cases full : start + width ≤ x
    · rw [ite_eq_left full]; exact ⟨(Nat.le_refl _),by omega,fun i h lt => ok i h (by omega)⟩
    · rw [ite_eq_right full]
      rintro a ⟨_,_,_⟩
      omega
  | succ n ih =>
    rw [runWidth]
    by_cases short : x + (n+1) < start + width
    · rw [ite_eq_left short]
      rintro a ⟨_,_,_⟩
      omega
    rw [ite_eq_right short]
    by_cases full : start + width ≤ x
    · rw [ite_eq_left full]; exact ⟨(Nat.le_refl _),by omega,fun i h lt => ok i h (by omega)⟩
    rw [ite_eq_right full]
    have prev := ih (if test x then start else x+1) (x+1) (by split <;> omega) (by
      intro i lo hi
      split at lo
      · by_cases h : i = x
        · subst i; assumption
        · exact ok i lo (by omega)
      · omega)
    rw [show x + 1 + n = x + (n+1) by omega] at prev
    cases hit : runWidth test width n (if test x then start else x+1) (x+1) <;> rw [hit] at prev
    · rintro a ⟨lo,hi,pass⟩
      apply prev a
      refine ⟨?_,hi,pass⟩
      split
      · exact lo
      · rename_i fail
        exact Nat.lt_of_not_ge fun h => fail (pass x h (by omega))
    · obtain ⟨lo,hi,pass⟩ := prev
      exact ⟨by split at lo <;> omega,hi,pass⟩

private def stripe (outer : Rect) (size : Point2) (test : Point2 → Bool) (dy : Nat) :=
  let y := outer.y + dy
  let ys := List.range size.2
  let good := fun x => ys.all fun i => test (x,y+i)
  (runWidth good size.1 outer.width outer.x outer.x).map fun x => Rect.mk x y size.1 size.2

/-- Find a positive rectangle of the requested size where every integer point
passes the test. Scan top to bottom and left to right within each band. -/
def findPatch (outer : Rect) (size : Point2) (test : Point2 → Bool) : Option Rect :=
  if size.1 = 0 ∨ size.2 = 0 ∨ outer.width < size.1 then none
  else (List.range (outer.height + 1 - size.2)).findSome? (stripe outer size test)

private def scanStripe (outer : Rect) (size : Point2) (test : Point2 → Bool) (dy : Nat) :=
  let y := outer.y + dy
  let good := fun x => NatRange.all (fun i => test (x,y+i)) 0 size.2
  (runWidth good size.1 outer.width outer.x outer.x).map fun x => Rect.mk x y size.1 size.2

private def scanPatch (outer : Rect) (size : Point2) (test : Point2 → Bool) :=
  if size.1 = 0 ∨ size.2 = 0 ∨ outer.width < size.1 then none
  else NatRange.findSome? (scanStripe outer size test) 0 (outer.height + 1 - size.2)

@[csimp] private theorem findPatch_fast : findPatch = scanPatch := by
  funext outer size test
  simp only [findPatch,scanPatch,NatRange.findSome_eq,List.range_eq_range']
  have same : scanStripe outer size test = stripe outer size test := by
    funext dy
    simp only [scanStripe,stripe,NatRange.all_eq,List.range_eq_range']
  rw [same]

def Patch (outer : Rect) (size : Point2) (test : Point2 → Bool) (area : Rect) : Prop :=
  area.width = size.1 ∧ area.height = size.2 ∧ outer.fits area ∧
    ∀ pt, area.contains pt → test pt

theorem findPatch_spec (outer : Rect) (size : Point2) (test : Point2 → Bool) :
    match outer.findPatch size test with
    | some area => outer.Patch size test area
    | none => ∀ area, ¬ outer.Patch size test area := by
  unfold findPatch
  by_cases dim : size.1 = 0 ∨ size.2 = 0 ∨ outer.width < size.1
  · rw [ite_eq_left dim]
    rintro area ⟨w,h,inside,_⟩
    simp [fits] at inside
    omega
  rw [ite_eq_right dim]
  have spec := fun dy : Nat => runWidth_spec
    (fun x => (List.range size.2).all fun i => test (x,outer.y + dy + i))
    size.1 outer.width outer.x outer.x (Nat.le_refl _) (by intros; omega)
  cases found : (List.range (outer.height + 1 - size.2)).findSome? (stripe outer size test) with
  | none =>
    rintro area ⟨w,h,inside,pass⟩
    simp [fits] at inside
    let dy := area.y - outer.y
    have miss := List.findSome?_eq_none_iff.mp found dy (List.mem_range.mpr (by unfold dy; omega))
    simp only [stripe,Option.map_eq_none_iff] at miss
    have no := spec dy
    rw [miss] at no
    apply no area.x
    refine ⟨by omega,by omega,?_⟩
    intro x lo hi
    apply List.all_eq_true.mpr
    intro i mem
    have bound := List.mem_range.mp mem
    apply pass
    simp [contains,dy]
    omega
  | some area =>
    obtain ⟨dy,mem,hit⟩ := List.exists_of_findSome?_eq_some found
    have bound := List.mem_range.mp mem
    obtain ⟨x,run,rfl⟩ := Option.map_eq_some_iff.mp hit
    have row := spec dy
    rw [run] at row
    obtain ⟨lo,hi,pass⟩ := row
    refine ⟨rfl,rfl,by simp [fits]; omega,?_⟩
    rintro ⟨a,b⟩ inside
    simp [contains] at inside
    have yes := List.all_eq_true.mp (pass a (by omega) (by omega))
      (b - (outer.y + dy)) (List.mem_range.mpr (by omega))
    rwa [show outer.y + dy + (b - (outer.y + dy)) = b by omega] at yes

end Gamelib.Rect
