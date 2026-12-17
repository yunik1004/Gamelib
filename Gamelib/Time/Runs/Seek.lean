import Gamelib.Time.Coverage
import Gamelib.Time.Order.Index
import Gamelib.Time.Runs.Merge

/-! Seek in a fixed schedule of merged runs by their exclusive stops. -/

namespace Gamelib.Window

/-- Merged coverage for repeated point and interval queries. -/
structure RunIndex where
  private mk ::
  private byStop : TimeOrder.Index Window.stop

/-- Merge the schedule once. The resulting runs increase in both start and stop order. -/
@[noinline] def prepareRuns (xs : List Window) : RunIndex :=
  ⟨TimeOrder.prepare Window.stop (runs xs)⟩

private def pending (idx : RunIndex) (t : Nat) := (idx.byStop.lookup t).remaining

private theorem pending_eq (xs : List Window) (t : Nat) :
    pending (prepareRuns xs) t = (runs xs).filter (t < ·.stop) := by
  have sorted : (runs xs).Pairwise (fun a b => a.stop ≤ b.stop) :=
    (runs_spec xs).1.imp fun {_ b} h => Nat.le_of_lt (Nat.lt_trans h b.ordered)
  simp only [pending,prepareRuns,TimeOrder.prepare_eq,TimeOrder.sort_of_ordered Window.stop sorted]

/-- Return whole merged runs overlapping the query, including a run that began
before it. Import `Gamelib.Time.Runs.Index` for `clipRuns`, which trims endpoints. -/
def RunIndex.overlapping (idx : RunIndex) (w : Window) :=
  (pending idx w.start).takeWhile (·.start < w.stop)

theorem prepareRuns_overlapping (xs : List Window) (w : Window) :
    (prepareRuns xs).overlapping w = (runs xs).filter w.overlap := by
  have sorted : (runs xs).Pairwise (fun a b => a.start ≤ b.start) :=
    (runs_spec xs).1.imp fun {a _} h => Nat.le_of_lt (Nat.lt_trans a.ordered h)
  rw [RunIndex.overlapping,pending_eq]
  obtain ⟨lo,_ | hi,lt⟩ := w
  · omega
  simp only [Nat.lt_succ_iff]
  rw [TimeOrder.takeWhile_eq_filter Window.start _ hi (sorted.filter _),List.filter_filter]
  congr 1
  funext v
  simp only [overlap,Nat.lt_succ_iff,Bool.and_comm]

/-- The entire merged run active at a tick, including its original start. -/
def RunIndex.runAt? (idx : RunIndex) (t : Nat) :=
  (idx.overlapping ⟨t,t+1,by omega⟩).head?

theorem prepareRuns_runAt?_eq_some (xs : List Window) (t : Nat) (v : Window) :
    (prepareRuns xs).runAt? t = some v ↔ v ∈ runs xs ∧ v.active t := by
  rw [RunIndex.runAt?,prepareRuns_overlapping]
  let q := Window.mk t (t+1) (by omega)
  have mem (u : Window) : u ∈ (runs xs).filter q.overlap ↔ u ∈ runs xs ∧ u.active t := by
    simp [q,overlap,active,Nat.lt_succ_iff,and_comm]
  constructor
  · exact fun h => (mem v).mp (List.mem_of_mem_head? h)
  · rintro ⟨mv,on⟩
    have m := (mem v).mpr ⟨mv,on⟩
    cases h : (runs xs).filter q.overlap with
    | nil => simp [h] at m
    | cons a tail =>
      have ma : a ∈ (runs xs).filter q.overlap := by rw [h]; simp
      obtain ⟨inRuns,hit⟩ := (mem a).mp ma
      have eq : a = v := by
        have := separated_cases (runs_spec xs).1 inRuns mv
        simp [active] at hit on
        grind
      simp [eq]

theorem prepareRuns_runAt?_eq_none (xs : List Window) (t : Nat) :
    (prepareRuns xs).runAt? t = none ↔ ¬∃ v ∈ xs, v.active t := by
  rw [← (runs_spec xs).2 t]
  simp only [← prepareRuns_runAt?_eq_some]
  cases (prepareRuns xs).runAt? t <;> simp

/-- First uncovered tick at or after the query. Return the query itself in a gap. -/
def RunIndex.coveredUntil (idx : RunIndex) (t : Nat) :=
  match idx.runAt? t with
  | some w => w.stop
  | none => t

theorem prepareRuns_coveredUntil (xs : List Window) (t : Nat) :
    (prepareRuns xs).coveredUntil t = coveredUntil xs t := by
  obtain ⟨lo,cover,_⟩ := coveredUntil_spec xs t
  unfold RunIndex.coveredUntil
  split
  · rename_i v found
    obtain ⟨mv,on⟩ := (prepareRuns_runAt?_eq_some xs t v).mp found
    simp [active] at on
    apply Nat.le_antisymm
    · apply (coveredUntil_iff xs t v.stop).mpr
      intro u hu lt
      exact ((runs_spec xs).2 u).mp ⟨v,mv,by simp [active]; omega⟩
    · apply Nat.le_of_not_gt
      intro lt
      obtain ⟨w,mw,hit⟩ := ((runs_spec xs).2 v.stop).mpr (cover v.stop (by omega) lt)
      have := separated_cases (runs_spec xs).1 mv mw
      simp [active] at hit
      grind
  · rename_i miss
    exact Nat.le_antisymm lo (Nat.le_of_not_gt fun lt =>
      (prepareRuns_runAt?_eq_none xs t).mp miss (cover t (Nat.le_refl _) lt))

end Gamelib.Window
