import Gamelib.Time.RechargeTuning

namespace Gamelib.Recharge

/-- Every combination of a period and a capacity in these two bands works. -/
structure Region where
  periods : Band Unit
  capacities : Band Unit

def Region.accepts (r : Region) (period capacity : Nat) :=
  r.periods.accepts period && r.capacities.accepts capacity

namespace Region

private abbrev Input := Mode × List Request

private def inputs (t : Trial) : List Input :=
  (t.mode,t.requests) :: match t.expect with
    | .rejectNext r => [(t.mode,t.requests ++ [r])]
    | _ => []

private def change (lo : Nat) (pos : 0 < lo) (x : Input) : Option Nat :=
  let need := x.1.required x.2 lo pos
  match x.1.periodLimit need x.2 with
  | .through last => some (last+1)
  | _ => none

private theorem change_spec (lo : Nat) (pos : 0 < lo) (x : Input) :
    let need := x.1.required x.2 lo pos
    match change lo pos x with
    | none => ∀ n (h : lo ≤ n), x.1.required x.2 n (Nat.lt_of_lt_of_le pos h) = need
    | some stop => lo < stop ∧ stop ≤ duration x.2 + 1 ∧
        ∀ n (h : lo ≤ n), n < stop →
          x.1.required x.2 n (Nat.lt_of_lt_of_le pos h) = need := by
  let need := x.1.required x.2 lo pos
  have spec := x.1.periodLimit_spec need x.2
  unfold change
  dsimp only
  cases h : x.1.periodLimit need x.2 <;> rw [h] at spec
  case impossible => exact False.elim (Nat.lt_irrefl _ (spec lo pos))
  case unbounded =>
    exact fun n le => Nat.le_antisymm (spec n _) (x.1.required_mono x.2 pos le)
  case through last =>
    have lower := (spec.2 lo pos).mp (Nat.le_refl _)
    have upper : last ≤ duration x.2 := by
      apply Nat.le_of_not_gt
      intro bad
      have eq := x.1.required_of_short x.2 bad
      have eq' := x.1.required_of_short x.2 (show duration x.2 < last+1 by omega)
      have yes := (spec.2 last spec.1).mpr (Nat.le_refl _)
      rw [eq] at yes
      have := (spec.2 (last+1) (by omega)).mp (eq'.symm ▸ yes)
      omega
    refine ⟨by omega,by omega,fun n le lt => ?_⟩
    exact Nat.le_antisymm ((spec.2 n _).mpr (by omega)) (x.1.required_mono x.2 pos le)

private def horizon (xs : List Input) :=
  (xs.map fun x => duration x.2 + 1).foldr max 0

private theorem horizon_ge {x : Input} {xs : List Input} (m : x ∈ xs) :
    duration x.2 + 1 ≤ horizon xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [horizon,List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp m with rfl|h
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

private def cut (xs : List Input) (lo : Nat) (pos : 0 < lo) :=
  (xs.filterMap (change lo pos)).min?

private theorem cut_bounds {xs : List Input} {lo stop : Nat} {pos : 0 < lo}
    (h : cut xs lo pos = some stop) : lo < stop ∧ stop ≤ horizon xs := by
  obtain ⟨x,m,hit⟩ := List.mem_filterMap.mp (List.min?_eq_some_iff.mp h).1
  have spec := change_spec lo pos x
  rw [hit] at spec
  exact ⟨spec.1,Nat.le_trans spec.2.1 (horizon_ge m)⟩

private theorem stable {xs : List Input} {lo n : Nat} (pos : 0 < lo)
    (le : lo ≤ n) (before : ∀ s, cut xs lo pos = some s → n < s)
    (x : Input) (m : x ∈ xs) :
    x.1.required x.2 n (by omega) = x.1.required x.2 lo pos := by
  have spec := change_spec lo pos x
  cases h : change lo pos x <;> rw [h] at spec
  · exact spec n le
  · rename_i stop
    apply spec.2.2 n le
    have mem : stop ∈ xs.filterMap (change lo pos) := List.mem_filterMap.mpr ⟨x,m,h⟩
    cases cs : cut xs lo pos with
    | none =>
      rw [List.min?_eq_none_iff.mp cs] at mem
      contradiction
    | some s => exact Nat.lt_of_lt_of_le (before s cs) ((List.min?_eq_some_iff.mp cs).2 stop mem)

variable (trials : List Trial)

private def works (period capacity : Nat) (pos : 0 < period) :=
  ∀ t ∈ trials, ({t with capacity} : Trial).Satisfied period pos

private theorem unchanged {lo n : Nat} (pos : 0 < lo)
    (le : lo ≤ n) (before : ∀ s, cut (trials.flatMap inputs) lo pos = some s → n < s)
    (c : Nat) : works trials lo c pos ↔ works trials n c (by omega) := by
  apply forall_congr'
  intro t
  apply forall_congr'
  intro m
  have same (rs : List Request) (mem : (t.mode,rs) ∈ inputs t) :
      t.mode.required rs n (by omega) = t.mode.required rs lo pos :=
    stable pos le before _ (List.mem_flatMap.mpr ⟨t,m,mem⟩)
  have first := same t.requests (by simp [inputs])
  simp only [Trial.Satisfied,Trial.passes_iff]
  cases e : t.expect with
  | acceptAll | rejectSome => simp [first]
  | rejectNext r =>
    have last := same (t.requests ++ [r]) (by simp [inputs,e])
    simp [first,last]

private def emit (lo : Nat) (pos : 0 < lo) (stop : Option Nat) (rest : List Region) :=
  match tuneCapacity lo trials pos with
  | none => rest
  | some b => ⟨⟨"period",lo,stop,()⟩,b⟩ :: rest

private theorem emit_spec (lo : Nat) (pos : 0 < lo) (stop : Option Nat)
    (rest : List Region) (n c : Nat) :
    (emit trials lo pos stop rest).any (fun r => r.accepts n c) ↔
      (lo ≤ n ∧ (∀ s, stop = some s → n < s) ∧ works trials lo c pos) ∨
        rest.any (fun r => r.accepts n c) := by
  have spec := tuneCapacity_spec lo trials pos
  unfold emit
  cases h : tuneCapacity lo trials pos <;> rw [h] at spec
  · have no : ¬ works trials lo c pos := spec c
    simp [no]
  · rename_i b
    have ok : b.accepts c ↔ works trials lo c pos := spec.2 c
    cases stop <;> simp [Region.accepts,Band.accepts,← ok,and_assoc]

private def sweep (lo : Nat) (pos : 0 < lo) : List Region :=
  match h : cut (trials.flatMap inputs) lo pos with
  | none => emit trials lo pos none []
  | some s =>
    have lt := (cut_bounds h).1
    emit trials lo pos (some s) (sweep s (by omega))
termination_by horizon (trials.flatMap inputs) - lo
decreasing_by have := cut_bounds h; omega

private theorem sweep_spec (lo : Nat) (pos : 0 < lo) (n c : Nat) (hn : 0 < n) :
    (sweep trials lo pos).any (fun r => r.accepts n c) ↔ lo ≤ n ∧ works trials n c hn := by
  rw [sweep]
  split
  · rename_i h
    rw [emit_spec]
    have before : ∀ s, cut (trials.flatMap inputs) lo pos = some s → n < s := by simp [h]
    by_cases le : lo ≤ n
    · simp [le,unchanged trials pos le before c]
    · simp [le]
  · rename_i s h
    have lt := (cut_bounds h).1
    rw [emit_spec,sweep_spec s (by omega) n c hn]
    by_cases after : s ≤ n
    · simp [after,show lo ≤ n by omega,Nat.not_lt_of_ge after]
    · by_cases le : lo ≤ n
      · have before : ∀ k, cut (trials.flatMap inputs) lo pos = some k → n < k := by
          simp [h,show n < s by omega]
        simp [le,after,show n < s by omega,unchanged trials pos le before c]
      · simp [le,after]
termination_by horizon (trials.flatMap inputs) - lo
decreasing_by
  rename_i _ _ _ hit
  have := cut_bounds hit
  omega

end Region

/-- Fit period and capacity together. Skip directly to the next change in
the required capacity of any trace, including a trial's final denied request. -/
def regions (trials : List Trial) : List Region := Region.sweep trials 1 (by decide)

theorem regions_spec (trials : List Trial) (p : Recharge) :
    (regions trials).any (fun r => r.accepts p.period p.capacity) ↔
      ∀ t ∈ trials, ({t with capacity := p.capacity} : Trial).Satisfied p.period p.positive := by
  rw [regions,Region.sweep_spec _ _ _ _ _ p.positive]
  exact and_iff_right p.positive

/-- Cost per tick of period change and per stored use of capacity change. -/
structure Adjustment where
  original : Recharge
  perTick : Nat := 1
  perUse : Nat := 1

namespace Adjustment
variable (a : Adjustment)

private def distance (x y : Nat) := x - y + (y - x)

def cost (p : Recharge) :=
  a.perTick * distance p.period a.original.period +
    a.perUse * distance p.capacity a.original.capacity

private def project (r : Region) : Option Recharge := do
  let period ← (r.periods.intersect (⟨"positive",1,none,()⟩ : Band Unit)).closest? a.original.period
  let capacity ← r.capacities.closest? a.original.capacity
  if pos : 0 < period then some ⟨capacity,period,pos⟩ else none

private theorem nearest {b : Band Unit} {x y z : Nat} (hit : b.closest? x = some y)
    (ok : b.accepts z) : distance y x ≤ distance z x := by
  have spec := b.closest?_spec x
  rw [hit] at spec
  by_cases eq : z = y
  · subst z; exact Nat.le_refl _
  · exact Nat.le_of_lt (spec.2 z ok eq)

private theorem project_spec (r : Region) :
    match a.project r with
    | none => ∀ p : Recharge, ¬ r.accepts p.period p.capacity
    | some p => r.accepts p.period p.capacity ∧
        ∀ q : Recharge, r.accepts q.period q.capacity → a.cost p ≤ a.cost q := by
  let positive : Band Unit := ⟨"positive",1,none,()⟩
  have period := (r.periods.intersect positive).closest?_spec a.original.period
  have stock := r.capacities.closest?_spec a.original.capacity
  have allowed (p : Recharge) (ok : r.accepts p.period p.capacity) :
      (r.periods.intersect positive).accepts p.period ∧ r.capacities.accepts p.capacity := by
    simp only [Region.accepts,Bool.and_eq_true] at ok
    exact ⟨(Band.intersect_accepts ..).mpr ⟨ok.1,by
      simp [positive,Band.accepts]; exact p.positive⟩,ok.2⟩
  unfold project
  cases hp : (r.periods.intersect positive).closest? a.original.period with
  | none =>
    rw [hp] at period
    exact fun p ok => period p.period (allowed p ok).1
  | some n =>
    rw [hp] at period
    obtain ⟨yes,pos⟩ := (Band.intersect_accepts ..).mp period.1
    simp [positive,Band.accepts] at pos
    have valid : 0 < n := pos
    simp only [Option.bind_eq_bind,Option.bind]
    cases hc : r.capacities.closest? a.original.capacity with
    | none =>
      rw [hc] at stock
      exact fun p ok => stock p.capacity (allowed p ok).2
    | some k =>
      rw [hc] at stock
      simp only [valid, ↓reduceDIte]
      refine ⟨by simp [Region.accepts,yes,stock.1],fun q ok => ?_⟩
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (nearest hp (allowed q ok).1))
        (Nat.mul_le_mul_left _ (nearest hc (allowed q ok).2))

/-- Choose a least-cost feasible pool. Ties keep the first region in period order. -/
def fit (ts : List Trial) := ((regions ts).filterMap a.project).minOn? a.cost

theorem fit_spec (ts : List Trial) :
    let good := fun p : Recharge =>
      ∀ t ∈ ts, ({t with capacity := p.capacity} : Trial).Satisfied p.period p.positive
    match a.fit ts with
    | none => ∀ p, ¬ good p
    | some p => good p ∧ ∀ q, good q → a.cost p ≤ a.cost q := by
  let choices := (regions ts).filterMap a.project
  have cover (q : Recharge) (pass : ∀ t ∈ ts,
      ({t with capacity := q.capacity} : Trial).Satisfied q.period q.positive) :
      ∃ p ∈ choices, a.cost p ≤ a.cost q := by
    obtain ⟨r,m,ok⟩ := List.any_eq_true.mp ((regions_spec ts q).mpr pass)
    have spec := a.project_spec r
    cases h : a.project r <;> rw [h] at spec
    · exact False.elim (spec q ok)
    · exact ⟨_,List.mem_filterMap.mpr ⟨r,m,h⟩,spec.2 q ok⟩
  unfold fit
  dsimp only
  cases h : ((regions ts).filterMap a.project).minOn? a.cost with
  | none =>
    intro q pass
    obtain ⟨p,m,_⟩ := cover q pass
    have := List.isSome_minOn?_of_mem (f := a.cost) m
    simp [choices,h] at this
  | some p =>
    obtain ⟨r,m,hit⟩ := List.mem_filterMap.mp (List.minOn?_mem h)
    have spec := a.project_spec r
    rw [hit] at spec
    refine ⟨(regions_spec ts p).mp (List.any_eq_true.mpr ⟨r,m,spec.1⟩),fun q pass => ?_⟩
    obtain ⟨v,mem,le⟩ := cover q pass
    have best := List.apply_get_minOn?_le_of_mem (f := a.cost) mem
    rw [Option.get_of_eq_some _ h] at best
    exact Nat.le_trans best le

end Adjustment
theorem regions_iff_auditPool (trials : List Trial) (p : Recharge) :
    (regions trials).any (fun r => r.accepts p.period p.capacity) ↔ auditPool p trials = [] :=
  (regions_spec trials p).trans (auditPool_empty_iff p trials).symm

end Gamelib.Recharge
