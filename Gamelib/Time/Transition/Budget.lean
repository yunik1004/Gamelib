import Gamelib.Time.Acquisition
import Gamelib.Time.Capacity.Overload
import Gamelib.Time.Transition.Basic

/-! Check rolling load limits before and after a scene change. -/

namespace Gamelib.LoadBudget

variable {I K : Type} [DecidableEq I] [DecidableEq K]
  (budget : LoadBudget I K) (scene incoming : List (Booking I K)) (pool : Capacity K)

/-- The outgoing schedule runs strictly before the cut. The incoming
schedule runs from its own tick zero, with all unexpired charges. -/
def FitsAt (cut : Nat) : Prop :=
  (∀ t < cut, pool.loadAt budget.owner (budget.windows scene) t ≤ pool.limit) ∧
  let next := budget.advance scene cut
  ∀ t, pool.loadAt next.owner (next.windows incoming) t ≤ pool.limit

private def breaks (over : List Window) :=
  0 :: (Capacity.boundaries budget.owner scene ++
    (budget.windows scene).map (fun b => b.slot.start) ++ over.map Window.start)

private def accepts (over : List Window) (cut : Nat) :=
  let next := budget.advance scene cut
  over.all (fun w => cut ≤ w.start) &&
    decide (pool.peak next.owner (next.windows incoming) ≤ pool.limit)

omit [DecidableEq K] in
private theorem before_iff (bs : List (Booking I K)) (owner : I) (cut : Nat) :
    (∀ w ∈ pool.overloadSpans owner bs, cut ≤ w.start) ↔
      ∀ t < cut, pool.loadAt owner bs t ≤ pool.limit := by
  constructor
  · intro ok t lt
    apply Nat.le_of_not_gt
    intro bad
    obtain ⟨w,mem,on⟩ := (pool.overloadSpans_iff owner bs t).mpr bad
    have := ok w mem
    simp [Window.active] at on
    omega
  · intro ok w mem
    by_cases h : cut ≤ w.start
    · exact h
    have high := (pool.overloadSpans_iff owner bs w.start).mp
      ⟨w,mem,by simp [Window.active,w.ordered]⟩
    exact (Nat.not_lt.mpr (ok _ (by omega)) high).elim

private theorem accepts_iff (cut : Nat) :
    budget.accepts scene incoming pool (pool.overloadSpans budget.owner (budget.windows scene))
      cut ↔ budget.FitsAt scene incoming pool cut := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,before_iff,FitsAt]
  exact and_congr_right fun _ =>
    ⟨fun h t => Nat.le_trans (pool.peak_spec _ _ t).1 h,fun h => h (pool.peakTime _ _)⟩

omit [DecidableEq K] in
private theorem later_le (owner : I) (bs : List (Booking I K)) (a b t : Nat)
    (le : a ≤ b) (stable : ∀ x ∈ bs, x.slot.start < a ↔ x.slot.start < b) :
    pool.loadAt owner (bs.filter (fun x => x.slot.start < b)) (b+t) ≤
    pool.loadAt owner (bs.filter (fun x => x.slot.start < a)) (a+t) := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    specialize ih fun y mem => stable y (List.mem_cons_of_mem _ mem)
    have := stable x (by simp)
    simp [Capacity.loadAt,Capacity.activeAt,Capacity.load,Window.active] at ih ⊢
    simp only [List.filter_cons]
    split <;> split <;> try simp only [List.map_cons,List.sum_cons]
    all_goals simp_all only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] <;> grind

private theorem later_prior (a b t : Nat) (le : a ≤ b)
    (stable : ∀ n ∈ budget.breaks scene (pool.overloadSpans budget.owner (budget.windows scene)),
      n < a ↔ n < b) :
    pool.loadAt budget.owner (budget.advance scene b).prior t ≤
      pool.loadAt budget.owner (budget.advance scene a).prior t := by
  have same := stable 0 (by simp [breaks])
  by_cases pos : 0 < a
  · rw [Capacity.loadAt,Capacity.loadAt,active_prior _ _ b t (by omega),active_prior _ _ a t pos]
    apply later_le pool budget.owner (budget.windows scene) a b t le
    intro x mem
    apply stable
    simp only [breaks,List.mem_cons,List.mem_append]
    exact .inr (.inl (.inr (List.mem_map.mpr ⟨x,mem,rfl⟩)))
  · rw [show a = b by omega]; exact Nat.le_refl _

private theorem fits_mono (a b : Nat) (le : a ≤ b)
    (stable : ∀ n ∈ budget.breaks scene (pool.overloadSpans budget.owner (budget.windows scene)),
      n < a ↔ n < b)
    (ok : budget.FitsAt scene incoming pool a) : budget.FitsAt scene incoming pool b := by
  constructor
  · rw [← before_iff]
    intro w mem
    have first := (before_iff pool _ _ a).mpr ok.1 w mem
    have same := stable w.start (by
      simp only [breaks,List.mem_cons,List.mem_append]
      exact .inr (.inr (List.mem_map.mpr ⟨w,mem,rfl⟩)))
    omega
  · intro next t
    dsimp only [next]
    have init : (budget.advance scene a).initial = (budget.advance scene b).initial := by
      rw [advance_initial,advance_initial]
      have same := stable 0 (by simp [breaks])
      by_cases pos : 0 < a
      · rw [Capacity.residentBefore,Capacity.residentBefore,ite_eq_right (by omega),
          ite_eq_right (by omega)]
        apply Capacity.activeAt_stable
        intro n mem
        have := stable n (by simp [breaks,mem])
        omega
      · rw [show a = b by omega]
    have own (n : Nat) : (budget.advance scene n).owner = budget.owner := by
      unfold advance; split <;> rfl
    have width (n : Nat) : (budget.advance scene n).width = budget.width := by
      unfold advance; split <;> rfl
    have prev := ok.2 t
    rw [load_windows,own,width,init] at prev
    rw [load_windows,own,width]
    exact Nat.le_trans (Nat.add_le_add_right (budget.later_prior scene pool a b t le stable) _) prev

/-- Compile a rolling budget for reuse alongside other transition rules. -/
def transitionRule : TransitionRule :=
  let over := pool.overloadSpans budget.owner (budget.windows scene)
  { test := budget.accepts scene incoming pool over
    breaks := budget.breaks scene over
    mono := fun a b le stable ok =>
      (budget.accepts_iff scene incoming pool b).mpr
        (budget.fits_mono scene incoming pool a b le stable
          ((budget.accepts_iff scene incoming pool a).mp ok)) }

theorem transitionRule_iff (cut : Nat) :
    (budget.transitionRule scene incoming pool).test cut ↔ budget.FitsAt scene incoming pool cut :=
  budget.accepts_iff scene incoming pool cut

/-- Earliest affordable transition in the inclusive range. Search each
interval of stable residency separately since new loads can reset feasibility. -/
def earliestTransition (lo hi : Nat) : Option Nat :=
  (budget.transitionRule scene incoming pool).earliest? lo hi

/-- Return the first affordable cut in `[lo, hi]`, or `none` if no cut fits.
This spelling matches `TransitionRule.earliest?`. -/
abbrev earliestTransition? (lo hi : Nat) : Option Nat :=
  budget.earliestTransition scene incoming pool lo hi

theorem earliestTransition_spec (lo hi : Nat) :
    match budget.earliestTransition scene incoming pool lo hi with
    | none => ∀ k, lo ≤ k → k ≤ hi → ¬ budget.FitsAt scene incoming pool k
    | some n => lo ≤ n ∧ n ≤ hi ∧ budget.FitsAt scene incoming pool n ∧
        ∀ k, lo ≤ k → k ≤ hi → budget.FitsAt scene incoming pool k → n ≤ k := by
  have spec := (budget.transitionRule scene incoming pool).earliest_spec lo hi
  unfold earliestTransition
  cases h : (budget.transitionRule scene incoming pool).earliest? lo hi <;>
    simpa only [h, transitionRule_iff] using spec

end Gamelib.LoadBudget
