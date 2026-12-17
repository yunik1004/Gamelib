import Gamelib.Interaction.DoubleTap.Replay
import Gamelib.Interaction.Hold.Recording
import Gamelib.Time.Spacetime.Order

/-! Remove or insert clock ticks while preserving replay. -/

namespace Gamelib.DoubleTap

variable {K : Type} [DecidableEq K] (config : K → Hold) (gap : K → Option Nat)

open Internal

private theorem collect_tail (b : Batch K) (tail : List (Output K))
    (events : Timeline Nat (K × Hold.Gesture)) :
    events.foldl (collect gap) ⟨b.state,b.signals ++ tail⟩ =
      let out := events.foldl (collect gap) b
      ⟨out.state,out.signals ++ tail⟩ := by
  induction events generalizing b with
  | nil => rfl
  | cons e es ih =>
    have eq : collect gap ⟨b.state,b.signals ++ tail⟩ e =
        let out := collect gap b e
        ⟨out.state,out.signals ++ tail⟩ := by
      obtain ⟨t,k,g⟩ := e
      cases g with
      | hold | again => rfl
      | tap => unfold collect; dsimp only; split <;> try rfl
               split <;> rfl
    rw [List.foldl_cons,eq]
    exact ih _

private theorem collect_due (ps : Timeline Nat K) (xs : Timeline Nat (K × Hold.Gesture))
    (noTap : ∀ x ∈ xs, x.event.2 ≠ .tap) :
    xs.foldl (collect gap) ⟨ps,[]⟩ =
      ⟨ps,(xs.foldl (collect gap) ⟨[],[]⟩).signals⟩ := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨ne,rest⟩ := List.forall_mem_cons.mp noTap
    obtain ⟨t,k,g⟩ := e
    have aux (v : Gesture) (qs : Timeline Nat K) :=
      collect_tail gap (⟨qs,[]⟩ : Batch K) [⟨t,k,v⟩] xs
    cases g with
    | tap => contradiction
    | hold =>
      rw [List.foldl_cons,List.foldl_cons,show collect gap ⟨ps,[]⟩ ⟨t,k,.hold⟩ =
        ⟨ps,[] ++ [⟨t,k,.hold⟩]⟩ from rfl,aux,ih rest]
      simp [collect] at aux ⊢
      rw [aux]
    | again =>
      rw [List.foldl_cons,List.foldl_cons,show collect gap ⟨ps,[]⟩ ⟨t,k,.again⟩ =
        ⟨ps,[] ++ [⟨t,k,.again⟩]⟩ from rfl,aux,ih rest]
      simp [collect] at aux ⊢
      rw [aux]

private theorem process_cut (ps : Timeline Nat K) {b c : Nat} (bc : b ≤ c)
    (xs ys : Timeline Nat (K × Hold.Gesture))
    (noTap : ∀ x ∈ xs, x.event.2 ≠ .tap)
    (before : ∀ x ∈ xs, x.atTime ≤ b) (after : ∀ y ∈ ys, b ≤ y.atTime) :
    process gap ps c (xs ++ ys) =
      let first := process gap ps b xs
      let last := process gap first.state c ys
      ⟨last.state,first.signals ++ last.signals⟩ := by
  let early := ps.filter fun p => p.atTime ≤ b
  let between := (ps.filter fun p => b < p.atTime).filter fun p => p.atTime ≤ c
  let waiting := ps.filter fun p => c < p.atTime
  let single := fun p : Timed Nat K => (⟨p.atTime,p.event,.single⟩ : Output K)
  let xout := (xs.foldl (collect gap) ⟨[],[]⟩).signals
  let yout := (ys.foldl (collect gap) ⟨waiting,[]⟩).signals
  have expired : (ps.filter fun p => p.atTime ≤ c).mergeSort Timed.noLater =
      early.mergeSort Timed.noLater ++ between.mergeSort Timed.noLater := by
    rw [Timed.sort_split b]
    unfold early between
    simp only [List.filter_filter]
    congr 2 <;> apply List.filter_congr <;> intro p _ <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
  have pending : ((ps.filter fun p => b < p.atTime).filter fun p => c < p.atTime) =
      waiting := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro p _
    apply Bool.eq_iff_iff.mpr <;> simp
    omega
  have merge : ((early.mergeSort Timed.noLater).map single ++
      (between.mergeSort Timed.noLater).map single).merge (xout.reverse ++ yout.reverse)
        Timed.noLater =
      ((early.mergeSort Timed.noLater).map single).merge xout.reverse Timed.noLater ++
      ((between.mergeSort Timed.noLater).map single).merge yout.reverse Timed.noLater := by
    apply Timed.merge_cut (t := b)
    · intro x m
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_mergeSort.mp h)).2
    · intro x m
      have sub : (xout.reverse.map Timed.atTime).Sublist (xs.map Timed.atTime) :=
        fold_times gap ⟨[],[]⟩ xs
      obtain ⟨p,h,eq⟩ := List.mem_map.mp (sub.subset (List.mem_map_of_mem m))
      exact eq ▸ before p h
    · intro y m
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp (List.mem_mergeSort.mp h)).1).2
    · intro y m
      have sub : (yout.reverse.map Timed.atTime).Sublist (ys.map Timed.atTime) :=
        fold_times gap ⟨waiting,[]⟩ ys
      obtain ⟨p,h,eq⟩ := List.mem_map.mp (sub.subset (List.mem_map_of_mem m))
      exact eq ▸ after p h
  have tail : ys.foldl (collect gap) ⟨waiting,xout⟩ =
      ⟨(ys.foldl (collect gap) ⟨waiting,[]⟩).state,yout ++ xout⟩ :=
    collect_tail gap ⟨waiting,[]⟩ xout ys
  unfold process
  dsimp only
  rw [expired,List.map_append,List.foldl_append,collect_due gap _ xs noTap,
    collect_due gap (ps.filter fun p => b < p.atTime) xs noTap]
  dsimp only
  unfold waiting xout at tail
  rw [pending,tail,List.reverse_append]
  exact congrArg (Change.mk _) merge

/-- An intermediate tick before a non-cancelling update changes neither
the final state nor the timestamped signal sequence of the entire run. -/
theorem skip_tick (s : State K) {b : Nat} {i : Timed Nat (Hold.Input K)}
    (ab : s.1.now ≤ b) (bc : b ≤ i.atTime) (keep : i.event ≠ .cancel)
    (rest : Timeline Nat (Hold.Input K)) :
    (system config gap).runFrom s (⟨b,.tick⟩ :: i :: rest) =
      (system config gap).runFrom s (i :: rest) := by
  obtain ⟨out,h1,h2,after⟩ := Hold.after_tick config s.1 ab bc keep
  have split := process_cut gap s.2 bc _ out.signals (Hold.due_not_tap config s.1.now b s.1.held)
    (fun _ m => (Hold.due_bounds config m).2) after
  have tick : (Hold.system config).step s.1 ⟨b,.tick⟩ =
      some ⟨⟨b,s.1.held⟩,Hold.due config s.1.now b s.1.held⟩ := by
    simp [Hold.system,Nat.not_lt_of_ge ab]
  let first := process gap s.2 b (Hold.due config s.1.now b s.1.held)
  let last := process gap first.state i.atTime out.signals
  have finish_eq (ps : Timeline Nat K) (c : Change (Hold.State K) (Timed Nat (K × Hold.Gesture))) :
      finish gap ps i c =
        ⟨(c.state,(process gap ps i.atTime c.signals).state),
          (process gap ps i.atTime c.signals).signals⟩ := by
    unfold finish
    split <;> first | contradiction | rfl
  have firstStep : (system config gap).step s ⟨b,.tick⟩ =
      some ⟨(⟨b,s.1.held⟩,first.state),first.signals⟩ := by rw [step_eq,tick]; rfl
  have next : (system config gap).step (⟨b,s.1.held⟩,first.state) i =
      some ⟨(out.state,last.state),last.signals⟩ := by
    simp only [step_eq,h1,Option.map_some,finish_eq]
    rfl
  have both : (system config gap).step s i =
      some ⟨(out.state,last.state),first.signals ++ last.signals⟩ := by
    simp only [step_eq,h2,Option.map_some,finish_eq,split]
    rfl
  cases tail : (system config gap).runFrom (out.state,last.state) rest <;>
    simp [System.runFrom,firstStep,next,both,tail]

/-- Remove intermediate ticks while keeping a final tick, the last tick
before cancellation and any update needed to detect a backward timestamp. -/
def compactFrom (now : Nat) : Timeline Nat (Hold.Input K) → Timeline Nat (Hold.Input K) :=
  Hold.compactFrom now

theorem compactFrom_eq (s : State K) (xs : Timeline Nat (Hold.Input K)) :
    (system config gap).runFrom s (compactFrom s.1.now xs) =
      (system config gap).runFrom s xs :=
  Hold.runFrom_compactFrom (system config gap) (fun s => s.1.now)
    (step_now config gap) (skip_tick config gap) s xs

/-- Compact a recording for replay from the initial state. -/
def compact (xs : Timeline Nat (Hold.Input K)) := compactFrom 0 xs

theorem replay_compact (xs : Timeline Nat (Hold.Input K)) :
    (system config gap).replay (compact xs) = (system config gap).replay xs :=
  compactFrom_eq config gap (system config gap).initial xs

theorem compactFrom_sublist (now : Nat) (xs : Timeline Nat (Hold.Input K)) :
    (compactFrom now xs).Sublist xs :=
  Hold.compactFrom_sublist now xs

@[simp] theorem compactFrom_idem (now : Nat) (xs : Timeline Nat (Hold.Input K)) :
    compactFrom now (compactFrom now xs) = compactFrom now xs :=
  Hold.compactFrom_idem now xs

@[simp] theorem compact_idem (xs : Timeline Nat (Hold.Input K)) : compact (compact xs) = compact xs :=
  Hold.compact_idem xs

/-- Count key changes and cancellations independently of clock updates. -/
def nonTick (i : Timed Nat (Hold.Input K)) : Bool :=
  Hold.nonTick i

/-- Inserting ticks into a chronological recording without cancellation
preserves all events if the original run ends idle. Trailing ticks may
advance the final clock. -/
theorem insert_ticks {xs ys : Timeline Nat (Hold.Input K)} (sub : xs.Sublist ys)
    (count : xs.countP nonTick = ys.countP nonTick)
    (ordered : ys.Pairwise fun x y => x.atTime ≤ y.atTime)
    (keep : ∀ i ∈ ys, i.event ≠ .cancel)
    {s : State K} (start : ∀ i ∈ ys, s.1.now ≤ i.atTime)
    {t : Nat} {signals : List (Output K)}
    (run : (system config gap).runFrom s xs = some ⟨(⟨t,[]⟩,[]),signals⟩) :
    ∃ u, (system config gap).runFrom s ys = some ⟨(⟨u,[]⟩,[]),signals⟩ := by
  induction sub generalizing s signals with
  | slnil => exact ⟨t,run⟩
  | @cons xs ys i sub ih =>
    have le := sub.countP_le (p := nonTick)
    rw [List.countP_cons] at count
    have zero : nonTick i = false := by split at count <;> simp_all only <;> omega
    obtain ⟨a,ev⟩ := i
    cases ev <;> simp [nonTick,Hold.nonTick] at zero
    obtain ⟨ab,rest⟩ := List.forall_mem_cons.mp start
    obtain ⟨bc,ord⟩ := List.pairwise_cons.mp ordered
    obtain ⟨_,safe⟩ := List.forall_mem_cons.mp keep
    have eq : xs.countP nonTick = ys.countP nonTick := by simpa [nonTick,Hold.nonTick] using count
    cases ys with
    | nil =>
      have empty : xs = [] := by simpa using sub
      subst xs
      simp [System.runFrom] at run
      obtain ⟨rfl,rfl⟩ := run
      exact ⟨a,by simp [System.runFrom,idle_tick config gap ab]⟩
    | cons j js =>
      rw [skip_tick config gap s ab (bc j (by simp)) (safe j (by simp))]
      exact ih eq ord safe rest run
  | @cons_cons xs ys i sub ih =>
    obtain ⟨bc,ord⟩ := List.pairwise_cons.mp ordered
    have eq : xs.countP nonTick = ys.countP nonTick := by simpa [List.countP_cons] using count
    rw [System.runFrom] at run
    cases h : (system config gap).step s i <;> rw [h] at run
    · cases run
    rename_i out
    have later : ∀ j ∈ ys, out.state.1.now ≤ j.atTime := by
      rw [step_now config gap h]
      exact bc
    cases r : (system config gap).runFrom out.state xs with
    | none => simp [r] at run
    | some tail =>
      obtain ⟨state,events⟩ := tail
      simp [r] at run
      obtain ⟨rfl,rfl⟩ := run
      obtain ⟨u,done⟩ := ih eq ord (List.forall_mem_cons.mp keep).2 later r
      exact ⟨u,by simp [System.runFrom,h,done]⟩

/-- Starting an idle controller earlier has no effect on a nonempty
recording whose first input is at or after the requested start. -/
theorem fromIdle_start {a : Nat} {xs : Timeline Nat (Hold.Input K)}
    (nonempty : xs ≠ []) (start : ∀ i ∈ xs, a ≤ i.atTime) :
    (system config gap).replay xs = fromIdle config gap a xs := by
  cases xs with
  | nil => contradiction
  | cons i rest =>
    have le := start i (by simp)
    by_cases cancel : i.event = .cancel
    · obtain ⟨t,ev⟩ := i
      cases ev <;> try contradiction
      simp [System.replay,initial_eq,fromIdle,System.runFrom,DoubleTap.cancel config gap (⟨a,[]⟩,[]) le,
        DoubleTap.cancel config gap (⟨0,[]⟩,[]) (Nat.zero_le t)]
    · unfold System.replay fromIdle
      rw [initial_eq,← skip_tick config gap _ (Nat.zero_le a) le cancel]
      rw [System.runFrom,idle_tick config gap (Nat.zero_le a)]
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases (system config gap).runFrom (⟨a,[]⟩,[]) (i :: rest) <;> rfl

end Gamelib.DoubleTap
