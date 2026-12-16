import Gamelib.Presentation.ParticlePeak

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

private def rows (t : Nat) : List (Contribution E I) :=
  markers.zipIdx.flatMap fun (m,i) =>
    (templates m.event).zipIdx.map fun (e,j) =>
      ⟨i,m,j,e.id,e.markerLive w m.atTime t,cost e.id⟩

/-- Positive contributions in marker order, then template order. -/
def loopContributions (t : Nat) :=
  (rows w markers templates cost t).filter fun row => 0 < row.load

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

theorem loopContributions_sum (t : Nat) :
    ((loopContributions w markers templates cost t).map Contribution.load).sum =
      loopLoadAt w markers templates cost t := by
  rw [loopContributions, sum_positive, loopLoadAt_sources, rows, sources, List.map_flatMap,
    List.map_flatMap]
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

/-- Evidence for a failed pool budget. -/
structure Overload (E I : Type) where
  tick : Nat
  contributions : List (Contribution E I)
  deriving Repr, DecidableEq

def Overload.load (r : Overload E I) := (r.contributions.map Contribution.load).sum

def loopOverloadReport (limit : Nat) :=
  (firstLoopOverload w markers templates cost limit).map fun t =>
    Overload.mk t (loopContributions w markers templates cost t)

theorem loopOverloadReport_spec (limit : Nat) :
    match loopOverloadReport w markers templates cost limit with
    | none => ∀ t, loopLoadAt w markers templates cost t ≤ limit
    | some r => limit < r.load ∧ r.load = loopLoadAt w markers templates cost r.tick ∧
        (∀ row ∈ r.contributions, 0 < row.load) ∧
        ∀ u < r.tick, loopLoadAt w markers templates cost u ≤ limit := by
  have h := firstLoopOverload_spec w markers templates cost limit
  unfold loopOverloadReport
  cases hit : firstLoopOverload w markers templates cost limit with
  | none => rw [hit] at h; exact h
  | some t =>
    rw [hit] at h
    have eq := loopContributions_sum w markers templates cost t
    exact ⟨Nat.lt_of_lt_of_eq h.1 eq.symm,eq,loopContributions_positive w markers templates cost t,h.2⟩

/-- Resolve a row back to its exact declaration, even when names repeat. -/
theorem loopContributions_source (t : Nat) (row : Contribution E I)
    (mem : row ∈ loopContributions w markers templates cost t) :
    markers[row.markerIndex]? = some row.marker ∧
    ∃ e, (templates row.marker.event)[row.templateIndex]? = some e ∧
      row.source = e.id ∧ row.count = e.markerLive w row.marker.atTime t ∧
      row.unitCost = cost e.id := by
  obtain ⟨⟨m,i⟩,hm,inner⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
  obtain ⟨⟨e,j⟩,he,eq⟩ := List.mem_map.mp inner
  subst row
  exact ⟨List.mem_zipIdx_iff_getElem?.mp hm,e,List.mem_zipIdx_iff_getElem?.mp he,rfl,rfl,rfl⟩

/-- Report the first excess with an exclusive emission cutoff. -/
def loopOverloadReportUntil (cut limit : Nat) :=
  (firstLoopOverloadUntil w markers templates cost cut limit).map fun t =>
    Overload.mk t (loopContributions w markers templates cost t)

theorem loopOverloadReportUntil_spec (cut limit : Nat) :
    match loopOverloadReportUntil w markers templates cost cut limit with
    | none => ∀ t, loopLoadAt w markers templates cost t cut ≤ limit
    | some r => r.tick < cut ∧ limit < r.load ∧ r.load = loopLoadAt w markers templates cost r.tick cut ∧
        (∀ row ∈ r.contributions, 0 < row.load) ∧
        ∀ u < r.tick, loopLoadAt w markers templates cost u cut ≤ limit := by
  have h := firstLoopOverloadUntil_spec w markers templates cost cut limit
  unfold loopOverloadReportUntil
  cases hit : firstLoopOverloadUntil w markers templates cost cut limit with
  | none => rw [hit] at h; exact h
  | some t =>
    rw [hit] at h
    have eq := (loopContributions_sum w markers templates cost t).trans
      (loopLoadAt_before_cut w markers templates cost h.1).symm
    exact ⟨h.1,Nat.lt_of_lt_of_eq h.2.1 eq.symm,eq,loopContributions_positive w markers templates cost t,
      h.2.2⟩

end Gamelib.Particle
