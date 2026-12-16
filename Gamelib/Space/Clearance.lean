import Gamelib.Core.Grouping
import Gamelib.Core.History
import Gamelib.Core.Threshold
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

-- Avoid building the Cartesian product. Keep the same first fit when several
-- free placements exist, including edges supplied by off-screen blockers.
private def scanSpace (outer : Rect) (blockers : List Rect) (size : Point2) : Option Rect :=
  let first := Rect.mk outer.x outer.y size.1 size.2
  if !outer.fits first then none
  else if outer.clear blockers first then some first
  else
    let xs := distinctFirst (outer.x :: blockers.map fun b => b.x+b.width)
    let ys := distinctFirst (outer.y :: blockers.map fun b => b.y+b.height)
    xs.findSome? fun x =>
      if x < outer.x ∨ outer.x + outer.width < x + size.1 then none
      else
        let place := fun y => Rect.mk x y size.1 size.2
        (ys.find? (clear outer blockers ∘ place)).map place

@[csimp] private theorem findSpace_fast : findSpace = scanSpace := by
  funext outer blockers size
  unfold scanSpace
  dsimp only
  split
  · rename_i impossible
    apply List.find?_eq_none.mpr
    intro r mem fits
    simp only [origins,List.mem_flatMap,List.mem_map] at mem
    obtain ⟨x,_,y,_,rfl⟩ := mem
    simp [Rect.fits,clear] at impossible fits
    omega
  · split
    · rename_i first
      simp [findSpace,origins,first]
    · rw [findSpace,origins,List.find?_flatMap,findSome_distinctFirst]
      congr 1
      funext x
      rw [List.find?_map,find_distinctFirst]
      split
      · rename_i outside
        rw [Option.map_eq_none_iff,List.find?_eq_none]
        intro y _ fits
        simp [clear,Rect.fits] at fits
        omega
      · rfl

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

-- Columns from start up to x have already passed the test.
private def runWidth (test : Nat → Bool) (width : Nat) : Nat → Nat → Nat → Option Nat
  | fuel, start, x =>
    if start + width ≤ x then some start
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
    by_cases full : start + width ≤ x
    · rw [ite_eq_left full]; exact ⟨(Nat.le_refl _),by omega,fun i h lt => ok i h (by omega)⟩
    · rw [ite_eq_right full]
      rintro a ⟨_,_,_⟩
      omega
  | succ n ih =>
    rw [runWidth]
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

private def cuts (start : Nat) (edges : Rect → List Nat) (regions : List Rect) :=
  (start :: regions.flatMap edges).eraseDups.mergeSort

/-- The top-left integer point of each viewport cell cut by the region edges.
Coordinates use the same half-open convention as containment. -/
def samplePoints (view : Rect) (regions : List Rect) : List Point2 :=
  let xs := cuts view.x (fun r => [r.x,r.x+r.width]) regions
  let ys := cuts view.y (fun r => [r.y,r.y+r.height]) regions
  (ys.flatMap fun y => xs.map fun x => (x,y)).filter view.contains

private def axisCuts (start size : Nat) (edges : Rect → List Nat) (regions : List Rect) :=
  let raw := start :: regions.flatMap edges
  (distinctFirst (raw.filter fun n => start ≤ n && n < start + size)).mergeSort

private theorem axisCuts_eq (start size : Nat) (edges : Rect → List Nat) (regions : List Rect) :
    axisCuts start size edges regions =
      (cuts start edges regions).filter fun n => start ≤ n && n < start + size := by
  unfold axisCuts cuts
  dsimp only
  rw [distinctFirst_eq,← filter_eraseDups]
  have sorted (xs : List Nat) := List.pairwise_mergeSort (le := fun a b : Nat => a ≤ b)
    (by simp; omega) (by simp; omega) xs
  exact List.Perm.eq_of_pairwise (by simp; omega) (sorted _) ((sorted _).filter _)
    ((List.mergeSort_perm _ _).trans ((List.mergeSort_perm _ _).filter _).symm)

private def columns (view : Rect) (regions : List Rect) :=
  axisCuts view.x view.width (fun r => [r.x,r.x+r.width]) regions

private def rows (view : Rect) (regions : List Rect) :=
  axisCuts view.y view.height (fun r => [r.y,r.y+r.height]) regions

private def grid (xs ys : List Nat) : List Point2 :=
  ys.flatMap fun y => xs.map fun x => (x,y)

private theorem clip_grid (view : Rect) (xs ys : List Nat) :
    (grid xs ys).filter view.contains =
      grid (xs.filter fun n => view.x ≤ n && n < view.x + view.width)
        (ys.filter fun n => view.y ≤ n && n < view.y + view.height) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold grid at *
    rw [List.flatMap_cons,List.filter_append,ih,List.filter_map,List.filter_cons]
    split
    · rename_i inside
      simp at inside
      simp [Function.comp_def,contains,inside]
    · rename_i outside
      have miss : ∀ x, view.contains (x,y) = false := by
        simp [contains] at outside ⊢
        omega
      simp [Function.comp_def,miss]

private def sampleGrid (view : Rect) (regions : List Rect) :=
  grid (view.columns regions) (view.rows regions)

@[csimp] private theorem samplePoints_fast : samplePoints = sampleGrid := by
  funext view regions
  unfold sampleGrid columns rows
  rw [axisCuts_eq,axisCuts_eq,← clip_grid]
  rfl

/-- Reuse sorted coordinates across scans of the same layout. -/
structure SampleAxes where
  xs : List Nat
  ys : List Nat

def sampleAxes (view : Rect) (regions : List Rect) : SampleAxes :=
  ⟨view.columns regions,view.rows regions⟩

/-- Visit rows from top to bottom and columns from left to right. -/
def SampleAxes.foldl {α : Type} (axes : SampleAxes) (step : α → Point2 → α) (init : α) : α :=
  axes.ys.foldl (fun acc y => axes.xs.foldl (fun row x => step row (x,y)) acc) init

theorem foldl_sampleAxes {α : Type} (view : Rect) (regions : List Rect)
    (step : α → Point2 → α) (init : α) :
    (view.sampleAxes regions).foldl step init = (view.samplePoints regions).foldl step init := by
  rw [samplePoints_fast]
  simp only [SampleAxes.foldl,sampleAxes,sampleGrid,grid,List.foldl_flatMap,List.foldl_map]

/-- Count cell representatives without allocating their Cartesian product. -/
def sampleCount (view : Rect) (regions : List Rect) :=
  (view.rows regions).length * (view.columns regions).length

theorem sampleCount_eq (view : Rect) (regions : List Rect) :
    view.sampleCount regions = (view.samplePoints regions).length := by
  rw [samplePoints_fast]
  simp [sampleCount,sampleGrid,grid,List.length_flatMap,List.map_const',List.sum_replicate_nat]

private theorem axisCuts_bound (start size : Nat) (edges : Rect → List Nat)
    (two : ∀ r, (edges r).length = 2) (regions : List Rect) :
    (axisCuts start size edges regions).length ≤ min size (2 * regions.length + 1) := by
  let raw := start :: regions.flatMap edges
  let keep := fun n => decide (start ≤ n) && decide (n < start + size)
  change ((distinctFirst (raw.filter keep)).mergeSort).length ≤ _
  rw [List.length_mergeSort]
  have short := Nat.le_trans (distinctFirst_length (raw.filter keep))
    (List.length_filter_le keep raw)
  have count : raw.length = 2 * regions.length + 1 := by
    simp [raw,List.length_flatMap,two,List.map_const',List.sum_replicate_nat,Nat.mul_comm]
  have sub : distinctFirst (raw.filter keep) ⊆ List.range' start size := by
    intro n mem
    simp [distinctFirst_eq,keep] at mem
    simp [List.mem_range']
    exact ⟨n-start,by omega,by omega⟩
  have nd : (distinctFirst (raw.filter keep)).Nodup := by
    rw [distinctFirst_eq]
    exact eraseDups_nodup _
  have span := sum_le_of_nodup_subset (fun _ => 1) nd sub
  simp [List.map_const',List.sum_replicate_nat] at span
  omega

theorem sampleCount_bound (view : Rect) (regions : List Rect) :
    view.sampleCount regions ≤ min view.height (2 * regions.length + 1) *
      min view.width (2 * regions.length + 1) :=
  Nat.mul_le_mul (axisCuts_bound _ _ (fun r => [r.y,r.y+r.height]) (fun _ => rfl) _)
    (axisCuts_bound _ _ (fun r => [r.x,r.x+r.width]) (fun _ => rfl) _)

theorem samplePoints_inside {view : Rect} {regions : List Rect} {pt : Point2}
    (mem : pt ∈ view.samplePoints regions) : view.contains pt :=
  (List.mem_filter.mp mem).2

private theorem sampleClamp (view : Rect) (regions : List Rect) {pt : Point2}
    (inside : view.contains pt) :
    ∃ q ∈ view.samplePoints regions, q.1 ≤ pt.1 ∧ q.2 ≤ pt.2 ∧
      (∀ a ∈ view.samplePoints regions, a.1 ≤ pt.1 → a.2 ≤ pt.2 → a.1 ≤ q.1 ∧ a.2 ≤ q.2) ∧
      ∀ r ∈ regions, ∀ z : Point2, q.1 ≤ z.1 → q.2 ≤ z.2 →
        r.contains z = r.contains (max z.1 pt.1,max z.2 pt.2) := by
  simp [contains] at inside
  let xs := cuts view.x (fun r => [r.x,r.x+r.width]) regions
  let ys := cuts view.y (fun r => [r.y,r.y+r.height]) regions
  have left : view.x ∈ xs := by simp [xs,cuts]
  have top : view.y ∈ ys := by simp [ys,cuts]
  obtain ⟨x,mx,lx,hx⟩ := boundaryRepresentative xs pt.1 ⟨_,left,inside.1⟩
  obtain ⟨y,my,ly,hy⟩ := boundaryRepresentative ys pt.2 ⟨_,top,inside.2.2.1⟩
  refine ⟨(x,y),List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨y,my,List.mem_map.mpr ⟨x,mx,rfl⟩⟩,?_⟩,lx,ly,?_,?_⟩
  · have := (hx _ left).mp inside.1
    have := (hy _ top).mp inside.2.2.1
    simp [contains]
    omega
  · intro a m
    obtain ⟨b,mb,row⟩ := List.mem_flatMap.mp (List.mem_filter.mp m).1
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp row
    exact fun lo hi => ⟨(hx a ma).mp lo,(hy b mb).mp hi⟩
  · intro r mem
    have edges : ∀ n ∈ [r.x,r.x+r.width], n ∈ xs := fun n m => by
      simp only [xs,cuts,List.mem_mergeSort,List.mem_eraseDups,List.mem_cons,List.mem_flatMap]
      exact Or.inr ⟨r,mem,by simpa using m⟩
    have vertical : ∀ n ∈ [r.y,r.y+r.height], n ∈ ys := fun n m => by
      simp only [ys,cuts,List.mem_mergeSort,List.mem_eraseDups,List.mem_cons,List.mem_flatMap]
      exact Or.inr ⟨r,mem,by simpa using m⟩
    have := hx r.x (edges _ (by simp))
    have := hx (r.x+r.width) (edges _ (by simp))
    have := hy r.y (vertical _ (by simp))
    have := hy (r.y+r.height) (vertical _ (by simp))
    intro z _ _
    unfold contains
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

theorem samplePoints_cover (view : Rect) (regions : List Rect) {pt : Point2}
    (inside : view.contains pt) :
    ∃ q ∈ view.samplePoints regions, q.1 ≤ pt.1 ∧ q.2 ≤ pt.2 ∧
      ∀ r ∈ regions, r.contains q = r.contains pt := by
  obtain ⟨q,mem,x,y,_,agree⟩ := sampleClamp view regions inside
  exact ⟨q,mem,x,y,fun r h => by
    simpa [Nat.max_eq_right x,Nat.max_eq_right y] using
      agree r h q (Nat.le_refl _) (Nat.le_refl _)⟩

/-- The test depends only on which rectangles contain the point. -/
def RegionTest (regions : List Rect) (test : Point2 → Bool) : Prop :=
  ∀ p q, (∀ r ∈ regions, r.contains p = r.contains q) → test p = test q

/-- Scan rows from top to bottom and each row from left to right. -/
def beforePixel (p q : Point2) : Prop :=
  p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1 < q.1)

private theorem cuts_strict (start : Nat) (edges : Rect → List Nat) (regions : List Rect) :
    (cuts start edges regions).Pairwise (· < ·) := by
  let xs := (start :: regions.flatMap edges).eraseDups
  have sorted := List.pairwise_mergeSort (le := fun x y : Nat => x ≤ y)
    (by simp; omega) (by simp; omega) xs
  have nd := (List.mergeSort_perm xs (fun x y => decide (x ≤ y))).symm.nodup
    (eraseDups_nodup _)
  exact (sorted.and nd).imp (by simp; omega)

theorem samplePoints_ordered (view : Rect) (regions : List Rect) :
    (view.samplePoints regions).Pairwise beforePixel := by
  apply List.Pairwise.filter
  apply List.pairwise_flatMap.mpr
  constructor
  · intro y _
    rw [List.pairwise_map]
    exact (cuts_strict ..).imp fun h => Or.inr ⟨rfl,h⟩
  · apply (cuts_strict ..).imp
    intro a b lt p hp q hq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
    exact Or.inl lt

/-- Search one point per cell for a failure. Include every boundary that can
change whether the check fails. The reason itself may vary within a cell. -/
def firstRegionIssue {E : Type} (view : Rect) (regions : List Rect) (check : Point2 → Option E) :=
  (view.samplePoints regions).findSome? fun pt => (check pt).map (pt,·)

private def scanCells {E : Type} (view : Rect) (regions : List Rect)
    (check : Point2 → Option E) :=
  let xs := view.columns regions
  (view.rows regions).findSome? fun y =>
    xs.findSome? fun x => (check (x,y)).map ((x,y),·)

@[csimp] private theorem firstRegionIssue_fast : @firstRegionIssue = @scanCells := by
  funext E view regions check
  rw [firstRegionIssue,samplePoints_fast]
  unfold sampleGrid grid scanCells
  dsimp only
  induction view.rows regions with
  | nil => rfl
  | cons y ys ih =>
    rw [List.flatMap_cons,List.findSome?_append,List.findSome?_map,ih,List.findSome?_cons]
    simp only [Function.comp_def]
    split <;> rename_i eq <;> rw [eq] <;> rfl

theorem firstRegionIssue_spec {E : Type} (view : Rect) (regions : List Rect)
    (check : Point2 → Option E) (stable : RegionTest regions fun pt => (check pt).isNone) :
    match view.firstRegionIssue regions check with
    | none => ∀ p, view.contains p → check p = none
    | some (p,e) => view.contains p ∧ check p = some e ∧
        ∀ q, view.contains q → beforePixel q p → check q = none := by
  unfold firstRegionIssue
  split
  · rename_i result
    intro p inside
    obtain ⟨q,mem,_,_,same⟩ := view.samplePoints_cover regions inside
    have good := Option.map_eq_none_iff.mp (List.findSome?_eq_none_iff.mp result q mem)
    exact Option.isNone_iff_eq_none.mp ((stable q p same).symm.trans
      (Option.isNone_iff_eq_none.mpr good))
  · rename_i p e result
    obtain ⟨prior,t,rest,eq,hit,passes⟩ := List.findSome?_eq_some_iff.mp result
    obtain ⟨why,whyEq,pair⟩ := Option.map_eq_some_iff.mp hit
    cases pair
    refine ⟨samplePoints_inside (regions := regions) (by rw [eq]; simp),whyEq,?_⟩
    intro q inside earlier
    obtain ⟨r,mem,x,y,same⟩ := view.samplePoints_cover regions inside
    have order := view.samplePoints_ordered regions
    rw [eq] at order mem
    have left : r ∈ prior := by
      rcases List.mem_append.mp mem with h|h
      · exact h
      rcases List.mem_cons.mp h with rfl|h
      · unfold beforePixel at earlier
        omega
      have later := (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 _ h
      unfold beforePixel at earlier later
      omega
    have good := Option.map_eq_none_iff.mp (passes r left)
    exact Option.isNone_iff_eq_none.mp ((stable r q same).symm.trans
      (Option.isNone_iff_eq_none.mpr good))

theorem firstRegionIssue_none_iff {E : Type} (view : Rect) (regions : List Rect)
    (check : Point2 → Option E) (stable : RegionTest regions fun pt => (check pt).isNone) :
    view.firstRegionIssue regions check = none ↔ ∀ p, view.contains p → check p = none := by
  have spec := view.firstRegionIssue_spec regions check stable
  cases h : view.firstRegionIssue regions check with
  | none => rw [h] at spec; exact iff_of_true rfl spec
  | some pair =>
    obtain ⟨p,e⟩ := pair
    rw [h] at spec
    exact iff_of_false (by simp) fun passes =>
      (Option.some_ne_none e) (spec.2.1.symm.trans (passes p spec.1))

private def patchAt (size origin : Point2) : Rect :=
  ⟨origin.1,origin.2,size.1,size.2⟩

private def searchSamples (view : Rect) (samples blocked : List Point2)
    (size : Point2) : Option Rect :=
  (samples.find? fun q =>
    let area := patchAt size q
    view.fits area && !(blocked.any area.contains)).map (patchAt size)

/-- For a region test, try each boundary origin and check one point per
intersected cell. Use findPatch for unrestricted point tests. -/
def findRegionPatch (view : Rect) (regions : List Rect) (size : Point2)
    (test : Point2 → Bool) : Option Rect :=
  let samples := view.samplePoints regions
  searchSamples view samples (samples.filter fun pt => !test pt) size

theorem findRegionPatch_spec (view : Rect) (regions : List Rect) (size : Point2)
    (test : Point2 → Bool) (stable : RegionTest regions test) :
    match view.findRegionPatch regions size test with
    | some area => view.Patch size test area
    | none => ∀ area, ¬ view.Patch size test area := by
  unfold findRegionPatch searchSamples
  dsimp only
  let blocked := (view.samplePoints regions).filter fun pt => !test pt
  cases hit : (view.samplePoints regions).find? (fun q =>
      view.fits (patchAt size q) && !(blocked.any (patchAt size q).contains)) with
  | some origin =>
    have good := List.find?_some hit
    obtain ⟨fits,pass⟩ := Bool.and_eq_true_iff.mp good
    refine ⟨rfl,rfl,fits,?_⟩
    intro pt inside
    obtain ⟨q,mem,x,y,lower,agree⟩ := view.sampleClamp regions (contained fits inside)
    have eq := stable q pt (fun r h => by
      simpa [Nat.max_eq_right x,Nat.max_eq_right y] using
        agree r h q (Nat.le_refl _) (Nat.le_refl _))
    rw [← eq]
    have bounds := of_decide_eq_true inside
    have lo := lower origin (List.mem_of_find?_eq_some hit) bounds.1 bounds.2.2.1
    have within : (patchAt size origin).contains q := by
      dsimp only [patchAt] at bounds
      apply decide_eq_true
      dsimp only [patchAt]
      omega
    cases failed : test q
    · have bad := List.any_eq_true.mpr (show ∃ z ∈ blocked, (patchAt size origin).contains z from
        ⟨q,List.mem_filter.mpr ⟨mem,by simp [failed]⟩,within⟩)
      simp [bad] at pass
    · rfl
  | none =>
    rintro area ⟨w,h,fits,pass⟩
    simp [Rect.fits] at fits
    have inside : view.contains (area.x,area.y) := by simp [contains]; omega
    obtain ⟨q,mem,x,y,_,agree⟩ := view.sampleClamp regions inside
    have corner := samplePoints_inside mem
    change view.contains q = true at corner
    have cornerOk := of_decide_eq_true corner
    apply List.find?_eq_none.mp hit q mem
    apply Bool.and_eq_true_iff.mpr
    have fit : view.fits (patchAt size q) := by
      simp [patchAt,Rect.fits]
      repeat' apply And.intro
      all_goals try apply decide_eq_true
      all_goals omega
    refine ⟨fit,?_⟩
    simp only [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨pt,hp,within⟩ := List.any_eq_true.mp bad
    have boundsOk := of_decide_eq_true within
    dsimp only [patchAt] at boundsOk
    have eq := stable pt (max pt.1 area.x,max pt.2 area.y)
      (fun r m => agree r m pt boundsOk.1 boundsOk.2.2.1)
    have ok := pass (max pt.1 area.x,max pt.2 area.y) (by simp [contains]; omega)
    have fail := (List.mem_filter.mp hp).2
    simp [eq,ok] at fail

def scaledSize (base : Point2) (n : Nat) : Point2 := (n * base.1, n * base.2)

/-- The largest positive integral multiple of the supplied dimensions. -/
def LargestSpec (base : Point2) (valid : Point2 → Rect → Prop) : Option (Nat × Rect) → Prop
  | none => ∀ k, 0 < k → ∀ area, ¬ valid (scaledSize base k) area
  | some (n,area) => 0 < n ∧ valid (scaledSize base n) area ∧
      ∀ k, 0 < k → ∀ other, valid (scaledSize base k) other → k ≤ n

private def scaleLimit (view : Rect) (base : Point2) :=
  min (view.width / base.1) (view.height / base.2)

private def maximize (view : Rect) (base : Point2) (find : Point2 → Option Rect) :
    Option (Nat × Rect) := do
  let trySize := fun n => find (scaledSize base (n+1))
  let n ← Threshold.greatest? (fun i => (trySize i).isSome) (view.scaleLimit base - 1)
  return (n+1, ← trySize n)

private theorem maximize_spec (view : Rect) (base : Point2) (test : Point2 → Bool)
    (find : Point2 → Option Rect)
    (spec : ∀ size, match find size with
      | some area => view.Patch size test area
      | none => ∀ area, ¬ view.Patch size test area) :
    LargestSpec base (fun size => view.Patch size test) (view.maximize base find) := by
  let fits := fun n => ∃ area, view.Patch (scaledSize base (n+1)) test area
  let attempt := fun n => find (scaledSize base (n+1))
  have check : ∀ n, (attempt n).isSome ↔ fits n := by
    intro n
    have ok := spec (scaledSize base (n+1))
    unfold attempt
    cases h : find (scaledSize base (n+1)) <;> rw [h] at ok
    · exact iff_of_false (by simp) (fun ⟨a,valid⟩ => ok a valid)
    · exact iff_of_true rfl ⟨_,ok⟩
  have bounds : ∀ n, fits n → n ≤ view.scaleLimit base - 1 := by
    rintro n ⟨r,w,h,inside,_⟩
    simp [Rect.fits] at inside
    simp only [scaledSize] at w h
    have posX := (Nat.mul_pos_iff_of_pos_left (Nat.succ_pos n)).mp
      (show 0 < (n+1)*base.1 by omega)
    have posY := (Nat.mul_pos_iff_of_pos_left (Nat.succ_pos n)).mp
      (show 0 < (n+1)*base.2 by omega)
    have le : n+1 ≤ view.scaleLimit base := Nat.le_min.mpr
      ⟨(Nat.le_div_iff_mul_le posX).mpr (by omega),(Nat.le_div_iff_mul_le posY).mpr (by omega)⟩
    omega
  have down : ∀ {a b}, fits b → a ≤ b → fits a := by
    rintro a b ⟨r,w,h,inside,pass⟩ le
    simp only [scaledSize] at w h
    simp [Rect.fits] at inside
    have wx := Nat.mul_le_mul_right base.1 (Nat.succ_le_succ le)
    have hy := Nat.mul_le_mul_right base.2 (Nat.succ_le_succ le)
    have posX := (Nat.mul_pos_iff_of_pos_left (Nat.succ_pos b)).mp (show 0 < (b+1)*base.1 by omega)
    have posY := (Nat.mul_pos_iff_of_pos_left (Nat.succ_pos b)).mp (show 0 < (b+1)*base.2 by omega)
    simp only [Nat.succ_eq_add_one] at wx hy
    refine ⟨⟨r.x,r.y,(a+1)*base.1,(a+1)*base.2⟩,rfl,rfl,by simp [Rect.fits]; omega,?_⟩
    intro pt hit
    apply pass
    simp [contains] at hit ⊢
    omega
  have best := Threshold.greatest_spec _ fits check down (view.scaleLimit base - 1)
  unfold maximize
  dsimp only
  cases h : Threshold.greatest? (fun i => (attempt i).isSome) (view.scaleLimit base - 1) <;>
    rw [h] at best
  · rintro (_|k) positive area valid
    · contradiction
    exact best k (bounds k ⟨area,valid⟩) ⟨area,valid⟩
  · rename_i n
    obtain ⟨area,hit⟩ := Option.isSome_iff_exists.mp ((check n).mpr best.1)
    have ok := spec (scaledSize base (n+1))
    unfold attempt at hit
    simp only [Option.bind_eq_bind,Option.bind_some,hit,pure] at ok ⊢
    refine ⟨Nat.succ_pos _,ok,?_⟩
    rintro (_|k) positive other valid
    · contradiction
    exact Nat.succ_le_succ (best.2.2 k (bounds k ⟨other,valid⟩) ⟨other,valid⟩)

/-- Search integer multiples of base with an arbitrary point test. -/
def largestPatch (view : Rect) (base : Point2) (test : Point2 → Bool) :=
  view.maximize base (fun size => view.findPatch size test)

theorem largestPatch_spec (view : Rect) (base : Point2) (test : Point2 → Bool) :
    LargestSpec base (fun size => view.Patch size test) (view.largestPatch base test) :=
  view.maximize_spec base test _ (fun size => view.findPatch_spec size test)

/-- Evaluate the region test once per sample and reuse failures across all scales. -/
def largestRegionPatch (view : Rect) (regions : List Rect) (base : Point2)
    (test : Point2 → Bool) :=
  let samples := view.samplePoints regions
  view.maximize base (view.searchSamples samples (samples.filter fun pt => !test pt))

theorem largestRegionPatch_spec (view : Rect) (regions : List Rect) (base : Point2)
    (test : Point2 → Bool) (stable : RegionTest regions test) :
    LargestSpec base (fun size => view.Patch size test)
      (view.largestRegionPatch regions base test) :=
  view.maximize_spec base test (fun size => view.findRegionPatch regions size test)
    (fun size => view.findRegionPatch_spec regions size test stable)

end Gamelib.Rect
