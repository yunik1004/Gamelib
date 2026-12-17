import Gamelib.Presentation.ParticlePlayback

namespace Gamelib.Particle

/-- One marker and template pair, aggregating all its live repetitions.
Indices start at zero and refer to the original lists. -/
structure Contribution (E I : Type) where
  markerIndex : Nat
  marker : Timed Nat E
  templateIndex : Nat
  source : I
  count : Nat
  unitCost : Nat
  deriving Repr, DecidableEq

variable {E I : Type}

def Contribution.load (row : Contribution E I) := row.unitCost * row.count

variable (w : Window) (markers : Timeline Nat E) (templates : E → List (Emitter I))
  (cost : I → Nat)

private def rows (count : Nat → Emitter I → Nat) : List (Contribution E I) :=
  markers.zipIdx.flatMap fun (m,i) =>
    (templates m.event).zipIdx.map fun (e,j) =>
      ⟨i,m,j,e.id,count m.atTime e,cost e.id⟩

/-- Positive contributions in marker order, then template order. -/
def loopContributions (t : Nat) :=
  (rows markers templates cost (fun k e => e.markerLive w k t)).filter fun row => 0 < row.load

theorem loopContributions_positive (t : Nat) (row : Contribution E I)
    (mem : row ∈ loopContributions w markers templates cost t) : 0 < row.load :=
  of_decide_eq_true (List.mem_filter.mp mem).2

private theorem sum_positive (xs : List (Contribution E I)) :
    ((xs.filter fun r => 0 < r.load).map Contribution.load).sum =
      (xs.map Contribution.load).sum := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    by_cases pos : 0 < r.load
    · simp [pos,ih]
    · simp [show r.load = 0 by omega,ih]

private theorem rows_sum (count : Nat → Emitter I → Nat) :
    ((rows markers templates cost count).map Contribution.load).sum =
      ((sources markers templates).map fun p => cost p.2.id * count p.1 p.2).sum := by
  rw [rows,sources,List.map_flatMap,List.map_flatMap]
  apply congrArg List.sum
  conv => rhs; arg 2; rw [← List.zipIdx_map_fst 0 markers]
  rw [List.flatMap_map]
  congr 1
  funext pair
  obtain ⟨m,i⟩ := pair
  simp only [List.map_map,Function.comp_def,Contribution.load]
  conv => rhs; arg 2; rw [← List.zipIdx_map_fst 0 (templates m.event)]
  rw [List.map_map]
  rfl

theorem loopContributions_sum (t : Nat) :
    ((loopContributions w markers templates cost t).map Contribution.load).sum =
      loopLoadAt w markers templates cost t := by
  rw [loopContributions,sum_positive,rows_sum,loopLoadAt_sources]

private theorem mem_rows (count : Nat → Emitter I → Nat) (row : Contribution E I) :
    row ∈ rows markers templates cost count ↔
      markers[row.markerIndex]? = some row.marker ∧
      ∃ e, (templates row.marker.event)[row.templateIndex]? = some e ∧
        row.source = e.id ∧ row.count = count row.marker.atTime e ∧ row.unitCost = cost e.id := by
  constructor
  · intro mem
    obtain ⟨⟨m,i⟩,hm,inner⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨e,j⟩,he,eq⟩ := List.mem_map.mp inner
    subst row
    exact ⟨List.mem_zipIdx_iff_getElem?.mp hm,e,List.mem_zipIdx_iff_getElem?.mp he,rfl,rfl,rfl⟩
  · rintro ⟨hm,e,he,id,num,unit⟩
    refine List.mem_flatMap.mpr ⟨(row.marker,row.markerIndex),
      List.mem_zipIdx_iff_getElem?.mpr hm,List.mem_map.mpr ⟨(e,row.templateIndex),
      List.mem_zipIdx_iff_getElem?.mpr he,?_⟩⟩
    rw [← id] at unit
    simp [← id,← num,← unit]

/-- Resolve a row back to its exact declaration, even when names repeat. -/
theorem loopContributions_source (t : Nat) (row : Contribution E I)
    (mem : row ∈ loopContributions w markers templates cost t) :
    markers[row.markerIndex]? = some row.marker ∧
    ∃ e, (templates row.marker.event)[row.templateIndex]? = some e ∧
      row.source = e.id ∧ row.count = e.markerLive w row.marker.atTime t ∧
      row.unitCost = cost e.id := by
  exact (mem_rows markers templates cost (fun k e => e.markerLive w k t) row).mp
    (List.mem_filter.mp mem).1

/-- Start and exclusive birth cutoff in global ticks. A cut at or before
the start suppresses all births for a particle loop. -/
structure Launch where
  start : Nat
  cut : Nat
  deriving Repr, DecidableEq

/-- Live repetitions of one template after a global launch and emission cut.
The marker time stays local to the loop. -/
def Launch.live (x : Launch) (t k : Nat) (e : Emitter I) :=
  let stop := t+1-x.start
  let cut := x.cut-x.start
  e.markerBirthsBefore w k (min cut stop) -
    e.markerBirthsBefore w k (min cut (stop-e.lifetime))

/-- Aggregate identical launches without expanding the copies. Retain positive
loads in marker and template order, including survivors after the cutoff. -/
def launchContributions (x : Launch) (t n : Nat) :=
  if x.start ≤ t then
    (rows markers templates cost (fun k e => n * x.live w t k e)).filter fun r => 0 < r.load
  else []

theorem mem_launchContributions (x : Launch) (t n : Nat) (r : Contribution E I) :
    r ∈ launchContributions w markers templates cost x t n ↔
      x.start ≤ t ∧ 0 < r.load ∧ markers[r.markerIndex]? = some r.marker ∧
        ∃ e, (templates r.marker.event)[r.templateIndex]? = some e ∧
          r.source = e.id ∧ r.count = n * x.live w t r.marker.atTime e ∧ r.unitCost = cost e.id := by
  unfold launchContributions
  by_cases live : x.start ≤ t <;> simp [live,mem_rows,and_comm,and_assoc]

theorem launchContributions_load (x : Launch) (t n : Nat) :
    ((launchContributions w markers templates cost x t n).map Contribution.load).sum =
      n * (if x.start ≤ t then
        loopLoadAt w markers templates cost (t-x.start) (x.cut-x.start) else 0) := by
  unfold launchContributions
  split
  next live =>
    rw [sum_positive,rows_sum]
    simp only [loopLoadAt_cut_sources,Launch.live,
      show t+1-x.start = t-x.start+1 by omega]
    generalize sources markers templates = ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
      rw [Nat.mul_left_comm (cost _)]
  next => simp


/-- Positive contributions at tick `t` when births stop just before tick `cut`.
Particles born earlier still count until their lifetimes end. -/
def loopContributionsUntil (t cut : Nat) :=
  launchContributions w markers templates cost ⟨0,cut⟩ t 1

theorem mem_loopContributionsUntil (t cut : Nat) (r : Contribution E I) :
    r ∈ loopContributionsUntil w markers templates cost t cut ↔
      0 < r.load ∧ markers[r.markerIndex]? = some r.marker ∧
        ∃ e, (templates r.marker.event)[r.templateIndex]? = some e ∧
          r.source = e.id ∧ r.count = (Launch.mk 0 cut).live w t r.marker.atTime e ∧
          r.unitCost = cost e.id := by
  simp [loopContributionsUntil,mem_launchContributions]

theorem loopContributionsUntil_sum (t cut : Nat) :
    ((loopContributionsUntil w markers templates cost t cut).map Contribution.load).sum =
      loopLoadAt w markers templates cost t cut := by
  simp [loopContributionsUntil,launchContributions_load]

theorem loopContributionsUntil_before_cut {t cut : Nat} (early : t < cut) :
    loopContributionsUntil w markers templates cost t cut =
      loopContributions w markers templates cost t := by
  have last : t+1 ≤ cut := early
  simp [loopContributionsUntil,launchContributions,loopContributions,Launch.live,
    Emitter.markerLive_eq,Nat.min_eq_right last,
    Nat.min_eq_right (Nat.le_trans (Nat.sub_le (t+1) _) last)]

end Gamelib.Particle
