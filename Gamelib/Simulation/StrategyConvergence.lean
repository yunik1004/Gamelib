import Gamelib.Simulation.StrategyPopulation

/-! Exhaustive convergence checks for finite strategy rosters. -/

namespace Gamelib.Population

variable {A : Type}

/-- Enumerate every allocation in the given order, retaining zero rows. -/
def allocations : List A → Nat → List (List (A × Nat))
  | [], n => if n == 0 then [[]] else []
  | [a], n => [[(a,n)]]
  | a :: rest, n => (List.range (n+1)).flatMap fun k =>
      (allocations rest (n-k)).map ((a,k) :: ·)

theorem mem_allocations (rows : List (A × Nat)) (roster : List A) (n : Nat) :
    rows ∈ allocations roster n ↔
      rows.map Prod.fst = roster ∧ Distribution.totalWeight rows = n := by
  induction roster generalizing n rows with
  | nil =>
    cases rows <;> cases n <;> simp [allocations,Distribution.totalWeight]
  | cons a rest ih =>
    cases rest
    case nil =>
      cases rows with
      | nil => simp [allocations]
      | cons pair xs =>
        obtain ⟨b,w⟩ := pair
        cases xs <;> simp [allocations,Distribution.totalWeight]
    cases rows with
    | nil => simp [allocations]
    | cons row xs =>
      obtain ⟨b,w⟩ := row
      simp only [allocations,List.mem_flatMap,List.mem_range,List.mem_map,List.cons.injEq,
        Prod.mk.injEq,List.map_cons]
      constructor
      · rintro ⟨k,_,ys,h,⟨rfl,rfl⟩,rfl⟩
        obtain ⟨m,t⟩ := (ih _ _).mp h
        exact ⟨⟨rfl,m⟩,show Distribution.totalWeight _ = _ by
          simp [Distribution.totalWeight] at *; omega⟩
      · rintro ⟨⟨rfl,m⟩,t⟩
        simp [Distribution.totalWeight] at t
        refine ⟨w,by omega,xs,(ih _ _).mpr ⟨m,?_⟩,⟨rfl,rfl⟩,rfl⟩
        simp [Distribution.totalWeight]; omega

variable [DecidableEq A] [Hashable A] (p : Population) (model : MetaDynamics A)

/-- Test whether an arbitrary initial table has reached a fixed point by
`budget`. Failure can indicate a cycle, a bad total or too few rounds. -/
def settledBy (rows : List (A × Nat)) (budget : Nat) : Bool :=
  match (p.forecastCounts model rows budget).get? budget with
  | some (.ok r) => p.equilibrium model r
  | _ => false

/-- Check all opening allocations, including pure strategies. The number
of openings grows combinatorially with population and roster size. -/
def allSettleBy (roster : List A) (budget : Nat) : Bool :=
  !roster.isEmpty && (allocations roster p.size).all (p.settledBy model · budget)

theorem settledBy_spec {rows : List (A × Nat)} {budget : Nat}
    (h : p.settledBy model rows budget) :
    ∃ r, p.equilibrium model r ∧ ∀ extra,
      Orbit.after (p.updateCounts model) rows (budget + extra) = .ok r := by
  unfold settledBy at h
  split at h
  · rename_i r found
    exact ⟨r,h,p.forecast_equilibrium model found h⟩
  · contradiction

/-- Different initial allocations may settle at different fixed points. -/
theorem allSettleBy_spec {roster : List A} {budget : Nat}
    (h : p.allSettleBy model roster budget) (rows : List (A × Nat))
    (keys : rows.map Prod.fst = roster) (total : Distribution.totalWeight rows = p.size) :
    ∃ r, p.equilibrium model r ∧ ∀ extra,
      Orbit.after (p.updateCounts model) rows (budget + extra) = .ok r :=
  p.settledBy_spec model (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 rows
    ((mem_allocations _ _ _).mpr ⟨keys,total⟩))

end Gamelib.Population
