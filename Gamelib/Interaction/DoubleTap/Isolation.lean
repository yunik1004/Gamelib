import Gamelib.Interaction.DoubleTap.Basic
import Gamelib.Time.Spacetime.Order
import Gamelib.Simulation.Dynamics.Signals

/-! Project a recording onto one key while keeping the clock and cancellations. -/

namespace Gamelib.DoubleTap

variable {K : Type} [DecidableEq K] (config : K → Hold) (gap : K → Option Nat)

open Internal

section Isolation

private def selectPending (k : K) (ps : Timeline Nat K) :=
  ps.filter fun p => p.event == k

private def selectBatch (k : K) (b : Batch K) : Batch K :=
  ⟨selectPending k b.state,b.signals.filter (Hold.onKey k)⟩

private theorem erase_other (k j : K) (ne : j ≠ k) (ps : Timeline Nat K) :
    selectPending k (ps.eraseP fun p => p.event == j) = selectPending k ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.eraseP_cons]
    by_cases eq : p.event = j
    · simp [selectPending,eq,ne]
    · simp [selectPending,eq] at ih ⊢
      simp only [List.filter_cons,ih]

private theorem collect_select (k : K) (b : Batch K) (e : Timed Nat (K × Hold.Gesture)) :
    selectBatch k (collect gap b e) =
      if Hold.onKey k e then collect gap (selectBatch k b) e else selectBatch k b := by
  obtain ⟨t,j,g⟩ := e
  cases g with
  | hold | again => by_cases eq : j = k <;> simp [collect,selectBatch,Hold.onKey,eq]
  | tap =>
    cases h : gap j with
    | none =>
      by_cases eq : j = k
      · subst j; simp [collect,selectBatch,Hold.onKey,h]
      · simp [collect,selectBatch,Hold.onKey,eq,h]
    | some n =>
      by_cases eq : j = k
      · subst j
        simp [collect,selectBatch,Hold.onKey,h,selectPending,List.any_filter,
          List.eraseP_filter]
        split <;> simp [Hold.onKey]
      · simp [collect,selectBatch,Hold.onKey,h,eq]
        split
        · simp [erase_other k j eq,Hold.onKey,eq]
        · simp [selectPending,eq]

private theorem fold_select (k : K) (b : Batch K) (es : Timeline Nat (K × Hold.Gesture)) :
    selectBatch k (es.foldl (collect gap) b) =
      (es.filter (Hold.onKey k)).foldl (collect gap) (selectBatch k b) := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih,collect_select,List.filter_cons]
    split <;> rfl

private theorem sorted_select (k : K) (ps : Timeline Nat K) :
    (selectPending k ps).mergeSort Timed.noLater = selectPending k (ps.mergeSort Timed.noLater) :=
  (Timed.filter_sort _ ps).symm

private theorem filter_pending (k : K) (ps : Timeline Nat K) (f : Timed Nat K → Bool) :
    (selectPending k ps).filter f = selectPending k (ps.filter f) := by
  simp [selectPending,List.filter_filter,Bool.and_comm]

private theorem process_select (k : K) (ps : Timeline Nat K) (t : Nat)
    (es : Timeline Nat (K × Hold.Gesture))
    (ordered : es.Pairwise fun a b => a.atTime ≤ b.atTime) :
    process gap (selectPending k ps) t (es.filter (Hold.onKey k)) =
      selectBatch k (process gap ps t es) := by
  let waiting := ps.filter fun p => t < p.atTime
  let expired := (ps.filter fun p => p.atTime ≤ t).mergeSort Timed.noLater
  let batch : Batch K := ⟨waiting,[]⟩
  let out := es.foldl (collect gap) batch
  let single := fun p : Timed Nat K => (⟨p.atTime,p.event,.single⟩ : Output K)
  have left : (expired.map single).Pairwise (fun x y => x.atTime ≤ y.atTime) := by
    rw [List.pairwise_map]
    exact Timed.sort_ordered _
  have right : out.signals.reverse.Pairwise (fun x y => x.atTime ≤ y.atTime) := by
    have sub : (out.signals.reverse.map Timed.atTime).Sublist (es.map Timed.atTime) :=
      fold_times gap batch es
    have sorted : (es.map Timed.atTime).Pairwise (· ≤ ·) := List.pairwise_map.mpr ordered
    exact List.pairwise_map.mp (sorted.sublist sub)
  have fold := fold_select gap k batch es
  unfold process
  dsimp only
  rw [filter_pending,filter_pending,sorted_select]
  have projected : (es.filter (Hold.onKey k)).foldl (collect gap)
      ⟨selectPending k waiting,[]⟩ = selectBatch k out := fold.symm
  rw [projected]
  have merge := Timed.filter_merge (Hold.onKey k) left right
  rw [List.filter_map,List.filter_reverse] at merge
  exact congrArg (Change.mk (selectPending k out.state)) merge.symm

/-- Keep the clock, held entries and pending single deadlines for one key. -/
def isolateState (k : K) (s : State K) : State K :=
  (Hold.isolateState k s.1,s.2.filter fun p => p.event == k)

theorem isolate_step (k : K) (s : State K) (i : Timed Nat (Hold.Input K)) :
    (system config gap).step (isolateState k s) (Hold.isolateInput k i) =
      ((system config gap).step s i).map fun c =>
        ⟨isolateState k c.state,c.signals.filter (Hold.onKey k)⟩ := by
  rw [step_eq,step_eq]
  change ((Hold.system config).step (Hold.isolateState k s.1) _).map _ = _
  rw [Hold.isolate_step]
  cases h : (Hold.system config).step s.1 i with
  | none => rfl
  | some c =>
    have eq := process_select gap k s.2 i.atTime c.signals (Hold.step_ordered config h)
    obtain ⟨t,ev⟩ := i
    cases ev with
    | cancel => rfl
    | tick =>
      simp only [Hold.isolateInput,Option.map_some,finish,isolateState]
      unfold selectPending at eq
      rw [eq]
      rfl
    | key e =>
      simp only [Hold.isolateInput]
      split <;>
        simp only [Option.map_some,finish,isolateState] <;>
        unfold selectPending at eq <;> rw [eq] <;> rfl

/-- Other keys can be replaced by clock ticks without changing any selected
event, held entry or pending deadline, including across cancellations. -/
theorem isolate_run (k : K) (s : State K) (xs : Timeline Nat (Hold.Input K)) :
    (system config gap).runFrom (isolateState k s) (xs.map (Hold.isolateInput k)) =
      ((system config gap).runFrom s xs).map fun c =>
        ⟨isolateState k c.state,c.signals.filter (Hold.onKey k)⟩ :=
  (system config gap).runFrom_project (system config gap) (isolateState k)
    (Hold.isolateInput k) (Hold.onKey k) (isolate_step config gap k) s xs

theorem isolate_replay (k : K) (xs : Timeline Nat (Hold.Input K)) :
    (system config gap).replay (xs.map (Hold.isolateInput k)) =
      ((system config gap).replay xs).map fun c =>
        ⟨isolateState k c.state,c.signals.filter (Hold.onKey k)⟩ :=
  isolate_run config gap k (system config gap).initial xs

end Isolation

end Gamelib.DoubleTap
