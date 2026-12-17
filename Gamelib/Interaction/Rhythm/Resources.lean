import Gamelib.Core.Foundation.Types
import Gamelib.Core.Threshold.Pairs
import Gamelib.Core.Threshold.Witness
import Gamelib.Interaction.Rhythm.Tempo
import Gamelib.Interaction.Rhythm.Transition
import Gamelib.Time.Preparation.Minimum
import Gamelib.Time.Preparation.Planning
import Gamelib.Time.Preparation.Demand
import Gamelib.Time.Transition.Plan

namespace Gamelib

namespace TransitionRule
namespace Resources
variable {I K : Type} [DecidableEq I] [DecidableEq K]
  (use : Resources K) (owner : I) (scene : List (Booking I K)) (pool : Capacity K)
  (start finish : TransitionRule) (prep : Interval Nat)
  (grid : BeatGrid) (song : TempoMap) (lo hi hold : Nat)

/-- Search only feasible cut ticks on the grid, then recover the earliest
request at the selected tick. -/
def planOnGrid? : Option Plan := do
  let t ← (use.cutRule owner scene pool start finish prep hold).earliestOnGrid? grid song lo hi
  use.plan? owner scene pool start finish prep [] t t hold

theorem planOnGrid_spec :
    let valid := fun p : Plan => grid.Occurs song p.cut ∧
      use.Fits owner scene pool start finish prep [] lo hi hold p
    match use.planOnGrid? owner scene pool start finish prep grid song lo hi hold with
    | none => ∀ p, ¬ valid p
    | some p => valid p ∧ ∀ q, valid q →
        p.cut ≤ q.cut ∧ (p.cut = q.cut → p.request ≤ q.request) := by
  let feasible := use.cutRule owner scene pool start finish prep hold
  have eligible (p : Plan) (ok : use.Fits owner scene pool start finish prep [] lo hi hold p) :
      use.Fits owner scene pool start finish prep [] p.cut p.cut hold p :=
    ⟨⟨Nat.le_refl _,Nat.le_refl _,ok.1.2.2⟩,ok.2⟩
  have spec := feasible.earliestOnGrid_spec grid song lo hi
  unfold planOnGrid?
  dsimp only
  cases e : feasible.earliestOnGrid? grid song lo hi with
  | none =>
    rw [e] at spec
    rintro p ⟨on,h⟩
    exact spec _ h.1.1 h.1.2.1 on ((use.cutRule_iff ..).mpr ⟨p.request,eligible p h⟩)
  | some t =>
    rw [e] at spec
    obtain ⟨l,u,on,pass,least⟩ := spec
    have found := use.plan_spec owner scene pool start finish prep [] t t hold
    simp only [bind,Option.bind]
    cases hit : use.plan? owner scene pool start finish prep [] t t hold <;> rw [hit] at found
    · obtain ⟨r,h⟩ := (use.cutRule_iff ..).mp pass
      exact (found ⟨r,t⟩ h).elim
    · rename_i p
      have eq := Nat.le_antisymm found.1.1.2.1 found.1.1.1
      refine ⟨⟨eq.symm ▸ on,⟨⟨by omega,by omega,found.1.1.2.2⟩,found.1.2⟩⟩,?_⟩
      rintro q ⟨aligned,h⟩
      have ok := eligible q h
      rw [eq]
      refine ⟨least _ h.1.1 h.1.2.1 aligned ((use.cutRule_iff ..).mpr ⟨q.request,ok⟩),?_⟩
      intro same
      exact (found.2 q (same.symm ▸ ok)).2 (eq.trans same)

/-- Minimize the waiting allowance subject to the same shared capacity
at every tick, including playback after the cut. -/
def minimumHoldOnGrid? : Option (Nat × Plan) :=
  Threshold.findWith? (use.planOnGrid? owner scene pool start finish prep grid song lo hi) hi

theorem minimumHoldOnGrid_spec :
    let valid := fun n (p : Plan) => grid.Occurs song p.cut ∧
      use.Fits owner scene pool start finish prep [] lo hi n p
    match use.minimumHoldOnGrid? owner scene pool start finish prep grid song lo hi with
    | none => ∀ n p, ¬ valid n p
    | some (n,p) => valid n p ∧ ∀ k q, valid k q →
        n ≤ k ∧ (n = k → p.cut ≤ q.cut ∧ (p.cut = q.cut → p.request ≤ q.request)) := by
  let accept := fun p : Plan => grid.Occurs song p.cut ∧
    ∀ d, prep.contains d → ∀ t,
      pool.sharedLoad (Capacity.activeAt owner (scene ++ use.bookings owner p d) t) ≤ pool.limit
  have same (n : Nat) (p : Plan) :
      (accept p ∧ start.Buffered finish prep [] lo hi n p) ↔
      grid.Occurs song p.cut ∧ use.Fits owner scene pool start finish prep [] lo hi n p := by
    unfold accept Fits
    grind
  have result := start.minimumHoldFor_spec finish prep [] lo hi accept
    (use.planOnGrid? owner scene pool start finish prep grid song lo hi) (by
      intro n
      have spec := use.planOnGrid_spec owner scene pool start finish prep grid song lo hi n
      cases e : use.planOnGrid? owner scene pool start finish prep grid song lo hi n <;>
        simpa only [same,e] using spec)
  unfold minimumHoldOnGrid?
  cases e : Threshold.findWith? (use.planOnGrid? owner scene pool start finish prep grid song lo hi) hi with
  | none => simpa only [same,e] using result
  | some pair =>
    obtain ⟨n,p⟩ := pair
    simpa only [same,e] using result

variable (cost : K → Nat)

/-- Least shared capacity for a musical cut. The wait limit stays fixed.
Break ties by cut tick, then request tick. -/
def minimumLimitOnGrid? : Option (Nat × Plan) := do
  let seed ← start.bufferedOnGrid? finish prep grid song lo hi hold
  Threshold.findWith? (fun n =>
    use.planOnGrid? owner scene ⟨n,cost⟩ start finish prep grid song lo hi hold)
    (use.requiredLimit owner scene prep cost seed)

theorem minimumLimitOnGrid_spec :
    let valid := fun p : Plan =>
      grid.Occurs song p.cut ∧ start.Buffered finish prep [] lo hi hold p
    let need := use.requiredLimit owner scene prep cost
    match use.minimumLimitOnGrid? owner scene start finish prep grid song lo hi hold cost with
    | none => ∀ p, ¬ valid p
    | some (n,p) => valid p ∧ need p = n ∧
        ∀ q, valid q → n ≤ need q ∧ (n = need q →
          p.cut ≤ q.cut ∧ (p.cut = q.cut → p.request ≤ q.request)) := by
  have timing := start.bufferedOnGrid_spec finish prep grid song lo hi hold
  unfold minimumLimitOnGrid?
  cases eq : start.bufferedOnGrid? finish prep grid song lo hi hold <;> rw [eq] at timing
  · exact timing
  rename_i seed
  simp only [bind,Option.bind]
  let run := fun n => use.planOnGrid? owner scene ⟨n,cost⟩ start finish prep grid song lo hi hold
  have result := use.minimumLimitFor_spec owner scene prep cost
      (fun p => grid.Occurs song p.cut ∧ start.Buffered finish prep [] lo hi hold p)
      seed timing.1 run (by
    intro n
    have spec := use.planOnGrid_spec owner scene ⟨n,cost⟩ start finish prep grid song lo hi hold
    unfold run
    split <;> rename_i e <;> rw [e] at spec <;>
      simpa only [fits_iff_requiredLimit,and_assoc] using spec)
  dsimp only at result
  cases e : Threshold.findWith? run (use.requiredLimit owner scene prep cost seed) with
  | none => rw [e] at result; contradiction
  | some pair =>
    obtain ⟨n,p⟩ := pair
    rw [e] at result
    exact result

/-- A timing and capacity budget for some cut on this musical grid. -/
def FeasibleOnGrid (wait limit : Nat) :=
  ∃ p : Plan, grid.Occurs song p.cut ∧ start.Buffered finish prep [] lo hi wait p ∧
    use.requiredLimit owner scene prep cost p ≤ limit

private def passesGrid (wait limit : Nat) :=
  (use.planOnGrid? owner scene ⟨limit,cost⟩ start finish prep grid song lo hi wait).isSome

private theorem passesGrid_iff (wait limit : Nat) :
    use.passesGrid owner scene start finish prep grid song lo hi cost wait limit ↔
      use.FeasibleOnGrid owner scene start finish prep grid song lo hi cost wait limit := by
  have spec := use.planOnGrid_spec owner scene ⟨limit,cost⟩ start finish prep grid song lo hi wait
  simp only [fits_iff_requiredLimit] at spec
  unfold passesGrid
  cases e : use.planOnGrid? owner scene ⟨limit,cost⟩ start finish prep grid song lo hi wait <;>
    rw [e] at spec
  · exact iff_of_false (by simp) (fun ⟨p,h⟩ => spec p h)
  · exact iff_of_true rfl ⟨_,spec.1⟩

/-- All minimal (wait, capacity) pairs in increasing order of wait.
The minimum-wait plan supplies an upper bound on useful capacity. -/
def frontierOnGrid : List (Nat × Nat) :=
  match start.minimumHoldOnGrid? finish prep grid song lo hi with
  | none => []
  | some (_,p) =>
    Threshold.minimalPairs (use.passesGrid owner scene start finish prep grid song lo hi cost)
      hi (use.requiredLimit owner scene prep cost p)

theorem frontierOnGrid_spec :
    let pairs := use.frontierOnGrid owner scene start finish prep grid song lo hi cost
    let feasible := use.FeasibleOnGrid owner scene start finish prep grid song lo hi cost
    pairs.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ w n, (w,n) ∈ pairs ↔ feasible w n ∧
        ∀ x y, x ≤ w → y ≤ n → feasible x y → x = w ∧ y = n := by
  let pass := use.passesGrid owner scene start finish prep grid song lo hi cost
  have check := use.passesGrid_iff owner scene start finish prep grid song lo hi cost
  have mono : ∀ {w n a b}, w ≤ a → n ≤ b → pass w n → pass a b := by
    intro w n a b x y ok
    obtain ⟨p,on,plan,cap⟩ := (check w n).mp ok
    refine (check a b).mpr ⟨p,on,?_,Nat.le_trans cap y⟩
    rw [buffered_iff] at plan ⊢
    obtain ⟨low,high,beats,cutOk,startOk,early,late⟩ := plan
    exact ⟨low,high,beats,cutOk,startOk,early,by omega⟩
  have timing := start.minimumHoldOnGrid_spec finish prep grid song lo hi
  simp only [frontierOnGrid]
  cases e : start.minimumHoldOnGrid? finish prep grid song lo hi with
  | none =>
    rw [e] at timing
    refine ⟨by simp,fun w n => iff_of_false (by simp) ?_⟩
    rintro ⟨⟨p,on,h,_⟩,_⟩
    exact timing w p ⟨on,h⟩
  | some pair =>
    obtain ⟨w₀,seed⟩ := pair
    rw [e] at timing
    obtain ⟨⟨on,ok⟩,least⟩ := timing
    let cap := use.requiredLimit owner scene prep cost seed
    obtain ⟨order,mem⟩ := Threshold.minimalPairs_spec pass mono hi cap
    refine ⟨order,fun w n => ?_⟩
    rw [mem]
    simp only [pass,check]
    constructor
    · exact fun h => h.2.2
    · rintro ⟨⟨p,hp,ready,need⟩,minimal⟩
      have wait := (ready.waitAfter (elapsed := prep.first) ⟨Nat.le_refl _,prep.ordered⟩).2
      have tight := (minimal _ n wait (Nat.le_refl _) ⟨p,hp,ready.tighten,need⟩).1
      have bound : w ≤ hi := by
        have := ready.2.1
        unfold Plan.waitAfter at tight
        omega
      refine ⟨bound,?_,⟨p,hp,ready,need⟩,minimal⟩
      by_cases le : cap ≤ n
      · exact Nat.le_of_eq (minimal _ _ (least w p ⟨hp,ready⟩).1 le
          ⟨seed,on,ok,Nat.le_refl _⟩).2.symm
      · omega

/-- The planner realizes both coordinates of every reported pair. -/
theorem frontierOnGrid_plan {w n : Nat}
    (mem : (w,n) ∈ use.frontierOnGrid owner scene start finish prep grid song lo hi cost) :
    ∃ p, use.planOnGrid? owner scene ⟨n,cost⟩ start finish prep grid song lo hi w = some p ∧
      p.waitAfter prep.first = w ∧ use.requiredLimit owner scene prep cost p = n := by
  obtain ⟨ok,minimal⟩ :=
    ((use.frontierOnGrid_spec owner scene start finish prep grid song lo hi cost).2 w n).mp mem
  have hit := (use.passesGrid_iff owner scene start finish prep grid song lo hi cost w n).mpr ok
  obtain ⟨p,e⟩ := Option.isSome_iff_exists.mp hit
  have spec := use.planOnGrid_spec owner scene ⟨n,cost⟩ start finish prep grid song lo hi w
  rw [e] at spec
  obtain ⟨⟨on,fits⟩,_⟩ := spec
  obtain ⟨ready,bound⟩ := (fits_iff_requiredLimit ..).mp fits
  have wait := (ready.waitAfter (elapsed := prep.first) ⟨Nat.le_refl _,prep.ordered⟩).2
  exact ⟨p,e,minimal _ _ wait bound ⟨p,on,ready.tighten,Nat.le_refl _⟩⟩

end Resources

end TransitionRule

end Gamelib
