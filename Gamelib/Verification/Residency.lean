import Gamelib.Core.Threshold
import Gamelib.Time.Acquisition
import Gamelib.Time.Capacity
import Gamelib.Time.Transition
import Gamelib.Verification.Repair
import Gamelib.Verification.Assignment

namespace Gamelib.Assignment

variable {A I K : Type} [DecidableEq I] [DecidableEq K]
  (owner : I) (schedule : A → List (Booking I K)) (size : K → Nat)

private def lowerAt (rev : List A) (rows : List (List A)) (t : Nat) :=
  let uses := fun a => Capacity.activeAt owner (schedule a) t
  (Objective.shared uses size).bound rev rows

private theorem lowerAt_le_load (rev : List A) {rows : List (List A)} {xs : List A}
    (picks : Picks rows xs) (t : Nat) :
    lowerAt owner schedule size rev rows t ≤
      Capacity.sharedLoad ⟨0,size⟩ (Capacity.activeAt owner ((rev.reverse ++ xs).flatMap schedule) t) := by
  simp only [Capacity.activeAt,List.filter_flatMap,List.map_flatMap]
  exact (Objective.shared (fun a => Capacity.activeAt owner (schedule a) t) size).lower rev picks

/-- Minimize peak shared demand for one pool. Each choice can book several
resources for different windows. Count a resource once per tick. -/
def Objective.peakShared : Objective A where
  score xs := Capacity.peakBy owner (xs.flatMap schedule) (Capacity.sharedLoad ⟨0,size⟩)
  bound rev rows :=
    let cuts := Capacity.boundaries owner ((rev ++ rows.flatten).flatMap schedule)
    (cuts.map (lowerAt owner schedule size rev rows)).max?.getD 0
  lower := by
    intro rev rows xs picks
    dsimp only
    let cuts := Capacity.boundaries owner ((rev ++ rows.flatten).flatMap schedule)
    cases h : (cuts.map (lowerAt owner schedule size rev rows)).max? with
    | none => exact Nat.zero_le _
    | some n =>
      obtain ⟨t,_,eq⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp h).1
      subst n
      exact Nat.le_trans (lowerAt_le_load owner schedule size rev picks t)
        (Capacity.peakBy_spec owner _ _ t).1

/-- An assignment meets the pool limit at every tick exactly when its
peak score fits the limit. -/
theorem peakShared_le_iff (xs : List A) (limit : Nat) :
    (Objective.peakShared owner schedule size).score xs ≤ limit ↔
      ∀ t, (Capacity.mk limit size).sharedLoad
        (Capacity.activeAt owner (xs.flatMap schedule) t) ≤ limit :=
  Capacity.sharedPeak_le_iff ⟨limit,size⟩ owner (xs.flatMap schedule)

omit [DecidableEq K] in
private theorem covers_picks (rev : List A) {rows : List (List A)} {xs : List A}
    (picks : Picks rows xs) :
    Capacity.boundaries owner ((rev.reverse ++ xs).flatMap schedule) ⊆
      Capacity.boundaries owner ((rev ++ rows.flatten).flatMap schedule) := by
  intro n mem
  simp only [Capacity.boundaries,List.mem_eraseDups,List.mem_flatMap,List.mem_filter,
    List.mem_append,List.mem_reverse] at mem ⊢
  obtain ⟨b,⟨⟨a,ha,hb⟩,pool⟩,cut⟩ := mem
  exact ⟨b,⟨⟨a,ha.imp_right (fun h => picks.subset_flatten h),hb⟩,pool⟩,cut⟩

/-- Minimize size times resident ticks on [0,stop). Each resource counts once
per tick, even when several choices use it. -/
def Objective.totalShared (stop : Nat) : Objective A where
  score xs := Capacity.integralBy owner (xs.flatMap schedule) stop (Capacity.sharedLoad ⟨0,size⟩)
  bound rev rows :=
    let cuts := Capacity.boundaries owner ((rev ++ rows.flatten).flatMap schedule)
    Capacity.sumAtCuts cuts stop (lowerAt owner schedule size rev rows)
  lower := by
    intro rev rows xs picks
    dsimp only
    rw [Capacity.integralBy_eq,← Capacity.sumAtCuts_eq owner _ _ _ _
      (covers_picks owner schedule rev picks)]
    exact Capacity.sumAtCuts_mono _ _ (lowerAt_le_load owner schedule size rev picks)

theorem totalShared_eq (stop : Nat) (xs : List A) :
    (Objective.totalShared owner schedule size stop).score xs =
      ((List.range stop).map fun t => Capacity.sharedLoad ⟨0,size⟩
        (Capacity.activeAt owner (xs.flatMap schedule) t)).sum :=
  Capacity.integralBy_eq owner _ stop _

private def bookedKeys (initial : List K) (accept : Nat → Bool) (a : A) :=
  ((schedule a).filter fun b =>
    b.owner == owner && decide (b.task ∉ initial) && accept b.slot.start).map Booking.task

private theorem booked_acquired (initial : List K) (accept : Nat → Bool) (xs : List A)
    (k : K) (mem : k ∈ sharedKeys (bookedKeys owner schedule initial accept) xs) :
    ∃ t, (t,k) ∈ Capacity.acquisitionsFrom owner (xs.flatMap schedule) initial ∧
      ∃ start ≥ t, accept start := by
  obtain ⟨a,ha,used⟩ := (mem_sharedKeys _ k xs).mp mem
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
  obtain ⟨hit,test⟩ := List.mem_filter.mp hb
  obtain ⟨both,ok⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨pool,fresh⟩ := Bool.and_eq_true_iff.mp both
  have active : b.task ∈ Capacity.activeAt owner (xs.flatMap schedule) b.slot.start := by
    exact List.mem_map.mpr ⟨b,List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨a,ha,hit⟩,by simp [pool,Window.active,b.slot.ordered]⟩,rfl⟩
  obtain ⟨t,le,load⟩ := Capacity.acquired_of_active owner _ _ _ active
  exact ⟨t,List.mem_filter.mpr ⟨load,decide_eq_true (.inr (of_decide_eq_true fresh))⟩,
    _,le,ok⟩

private theorem booked_le_acquisition (initial : List K) (xs : List A) :
    (Objective.shared (bookedKeys owner schedule initial (fun _ => true)) size).score xs ≤
      Capacity.acquisitionCostFrom owner (xs.flatMap schedule) initial size := by
  apply sum_le_of_nodup_subset size (eraseDups_nodup _)
  intro k mem
  obtain ⟨t,load,_⟩ := booked_acquired owner schedule initial (fun _ => true) xs k mem
  exact List.mem_map.mpr ⟨(t,k),load,rfl⟩

/-- Minimize the cost of loading resources given the keys present before tick zero.
A later choice can bridge an idle interval. The bound skips initial keys
and charges each other required key once. -/
def Objective.acquisitionsFrom (initial : List K) (price : K → Nat) : Objective A where
  score xs := Capacity.acquisitionCostFrom owner (xs.flatMap schedule) initial price
  bound := (Objective.shared (bookedKeys owner schedule initial (fun _ => true)) price).bound
  lower := by
    intro rev rows xs picks
    exact Nat.le_trans ((Objective.shared (bookedKeys owner schedule initial (fun _ => true)) price).lower rev picks)
      (booked_le_acquisition owner schedule price initial _)

/-- Minimize loading costs for an initially empty pool. -/
def Objective.acquisitions (price : K → Nat) : Objective A where
  score xs := Capacity.acquisitionCost owner (xs.flatMap schedule) price
  bound := (Objective.acquisitionsFrom owner schedule [] price).bound
  lower := by
    intro rev rows xs picks
    exact Nat.le_trans ((Objective.acquisitionsFrom owner schedule [] price).lower rev picks)
      (Capacity.acquisitionCostFrom_le owner _ [] price)

private theorem first_window_le_peak (initial : List K) (width : Nat) (xs : List A) :
    (Objective.shared (bookedKeys owner schedule initial (· < width)) size).score xs ≤
      (Capacity.mk 0 size).peak owner
        (Capacity.acquisitionWindows owner (xs.flatMap schedule) initial width) := by
  apply Nat.le_trans _ ((Capacity.mk 0 size).peak_spec owner _ (width-1)).1
  rw [Capacity.loadAt,Capacity.activeAt_acquisitionWindows]
  apply sum_le_of_nodup_subset size (eraseDups_nodup _)
  intro k mem
  obtain ⟨t,load,start,le,ok⟩ := booked_acquired owner schedule initial (· < width) xs k mem
  have lt : start < width := of_decide_eq_true ok
  exact List.mem_map.mpr ⟨(t,k),List.mem_filter.mpr ⟨load,by simp; omega⟩,rfl⟩

/-- Minimize the maximum loading cost in any rolling window. A width of one
limits simultaneous loads. The first window bounds the cost of required keys
absent from the initial pool, even if later choices bridge idle periods. -/
def Objective.peakAcquisitions (initial : List K) (width : Nat) (price : K → Nat) : Objective A where
  score xs := (Capacity.mk 0 price).peak owner
    (Capacity.acquisitionWindows owner (xs.flatMap schedule) initial width)
  bound := (Objective.shared (bookedKeys owner schedule initial (· < width)) price).bound
  lower := by
    intro rev rows xs picks
    apply Nat.le_trans _ (first_window_le_peak owner schedule price initial width _)
    exact (Objective.shared (bookedKeys owner schedule initial (· < width)) price).lower rev picks

theorem peakAcquisitions_le_iff (initial : List K) (width : Nat) (xs : List A) (limit : Nat) :
    (Objective.peakAcquisitions owner schedule initial width size).score xs ≤ limit ↔
      ∀ t, ((((Capacity.acquisitionsFrom owner (xs.flatMap schedule) initial).filter fun p =>
        p.1 ≤ t && t < p.1 + width).map Prod.snd).map size).sum ≤ limit := by
  let windows := Capacity.acquisitionWindows owner (xs.flatMap schedule) initial width
  change (Capacity.mk 0 size).peak owner windows ≤ limit ↔ _
  simp only [← Capacity.activeAt_acquisitionWindows]
  exact ⟨fun h t => Nat.le_trans ((Capacity.mk 0 size).peak_spec owner windows t).1 h,
    fun h => h ((Capacity.mk 0 size).peakTime owner windows)⟩

variable (budget : LoadBudget I K)

/-- Minimize peak loading cost on the new scene's clock. Include charges
from earlier scenes until their rolling windows expire. -/
def Objective.peakAcquisitionsWithHistory (price : K → Nat) : Objective A where
  score xs := (Capacity.mk 0 price).peak budget.owner (budget.windows (xs.flatMap schedule))
  bound rev rows :=
    max ((Capacity.mk 0 price).loadAt budget.owner budget.prior 0)
      ((Objective.peakAcquisitions budget.owner schedule budget.initial budget.width price).bound
        rev rows)
  lower := by
    intro rev rows xs picks
    let pool := Capacity.mk 0 price
    let selected := rev.reverse ++ xs
    have bound := fun t => (pool.peak_spec budget.owner (budget.windows (selected.flatMap schedule)) t).1
    simp only [pool,LoadBudget.load_windows] at bound
    apply Nat.max_le.mpr
    constructor
    · exact Nat.le_trans (Nat.le_add_right ..) (bound 0)
    · apply Nat.le_trans
        ((Objective.peakAcquisitions budget.owner schedule budget.initial budget.width price).lower
          rev picks)
      let fresh := Capacity.acquisitionWindows budget.owner (selected.flatMap schedule)
        budget.initial budget.width
      exact Nat.le_trans (Nat.le_add_left ..) (bound (pool.peakTime budget.owner fresh))

theorem peakAcquisitionsWithHistory_le_iff (xs : List A) (limit : Nat) :
    (Objective.peakAcquisitionsWithHistory schedule budget size).score xs ≤ limit ↔
      ∀ t, (Capacity.mk 0 size).loadAt budget.owner budget.prior t +
        (Capacity.mk 0 size).loadAt budget.owner
          (Capacity.acquisitionWindows budget.owner (xs.flatMap schedule) budget.initial budget.width) t
          ≤ limit := by
  simp only [← LoadBudget.load_windows]
  let pool := Capacity.mk 0 size
  let windows := budget.windows (xs.flatMap schedule)
  exact ⟨fun h t => Nat.le_trans (pool.peak_spec budget.owner windows t).1 h,
    fun h => h (pool.peakTime budget.owner windows)⟩

end Gamelib.Assignment

namespace Gamelib.TransitionRule

variable {A : Type} (rule : A → TransitionRule) (lo hi : Nat)

/-- A common transition in the inclusive range for all requested constraints. -/
def Feasible (items : List A) : Prop :=
  ∃ t, lo ≤ t ∧ t ≤ hi ∧ ∀ x ∈ items, (rule x).test t

private def search (items : List A) :=
  (all (items.map rule)).earliest? lo hi

private theorem passes (items : List A) (t : Nat) :
    (all (items.map rule)).test t ↔ ∀ x ∈ items, (rule x).test t := by
  simp [all_iff]

private theorem feasible_iff (items : List A) :
    (search rule lo hi items).isSome ↔ Feasible rule lo hi items := by
  have spec := (all (items.map rule)).earliest_spec lo hi
  unfold search
  cases eq : (all (items.map rule)).earliest? lo hi <;> rw [eq] at spec
  · simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    rintro ⟨t,lt,th,ok⟩
    exact spec t lt th ((passes rule items t).mpr ok)
  · rename_i t
    exact iff_of_true rfl ⟨t,spec.1,spec.2.1,(passes rule items t).mp spec.2.2.1⟩

private def conflict (items : List A) :=
  Assignment.isolate (fun xs => (search rule lo hi xs).isSome) items

private theorem conflict_spec (items : List A) (bad : ¬ Feasible rule lo hi items) :
    let core := conflict rule lo hi items
    core.Sublist items ∧ ¬ Feasible rule lo hi core ∧
      ∀ ys, ys.Sublist core → ys.length < core.length → Feasible rule lo hi ys := by
  apply Assignment.isolate_spec _ _ (feasible_iff rule lo hi) _ items bad
  rintro xs ys sub ⟨t,a,b,ok⟩
  exact ⟨t,a,b,fun x mem => ok x (sub.subset mem)⟩

/-- Return the earliest common cut or a conflicting sublist of the original
items. Every proper sublist of the reported conflict admits a cut. -/
def resolve (items : List A) : Except (List A) Nat :=
  match search rule lo hi items with
  | some t => .ok t
  | none => .error (conflict rule lo hi items)

theorem resolve_spec (items : List A) :
    match resolve rule lo hi items with
    | .ok t => lo ≤ t ∧ t ≤ hi ∧ (∀ x ∈ items, (rule x).test t) ∧
        ∀ k, lo ≤ k → k ≤ hi → (∀ x ∈ items, (rule x).test k) → t ≤ k
    | .error core => core.Sublist items ∧ ¬ Feasible rule lo hi core ∧
        ∀ ys, ys.Sublist core → ys.length < core.length → Feasible rule lo hi ys := by
  unfold resolve
  cases eq : search rule lo hi items with
  | some t =>
    have spec := (all (items.map rule)).earliest_spec lo hi
    unfold search at eq
    rw [eq] at spec
    exact ⟨spec.1,spec.2.1,(passes rule items t).mp spec.2.2.1,
      fun k a b ok => spec.2.2.2 k a b ((passes rule items k).mpr ok)⟩
  | none =>
    apply conflict_spec
    rw [← feasible_iff,eq]
    simp

private def charge (prefs : List (TransitionRule × Nat)) (t : Nat) :=
  Preference.penalty (fun p : TransitionRule × Nat => p.1.test) Prod.snd prefs t

private theorem charge_cons (r : TransitionRule) (c : Nat) (ps : List (TransitionRule × Nat))
    (t : Nat) :
    charge ((r,c)::ps) t = (if r.test t then 0 else c) + charge ps t := by
  cases eq : r.test t <;> simp [charge,Preference.penalty,Preference.missed,eq]

/-- Enforce a cap on the total price of failed preferences. Each occurrence
has its own price, including repeated rules. -/
def withinPenalty (prefs : List (TransitionRule × Nat)) (limit : Nat) : TransitionRule where
  test t := decide (charge prefs t ≤ limit)
  breaks := prefs.flatMap fun p => p.1.breaks
  mono := by
    intro a b le stable ok
    apply decide_eq_true
    apply Nat.le_trans _ (of_decide_eq_true ok)
    clear ok
    induction prefs with
    | nil => exact Nat.le_refl _
    | cons p ps ih =>
      obtain ⟨r,c⟩ := p
      simp only [List.flatMap_cons,List.forall_mem_append] at stable
      rw [charge_cons,charge_cons]
      apply Nat.add_le_add _ (ih stable.2)
      have := r.mono a b le stable.1
      split <;> split <;> grind

variable (price : A → Nat) (required prefs : List A)

private def penalty (t : Nat) :=
  Preference.penalty (fun x => (rule x).test) price prefs t

theorem withinPenalty_iff (limit t : Nat) :
    (withinPenalty (prefs.map fun x => (rule x,price x)) limit).test t ↔
      Preference.penalty (fun x => (rule x).test) price prefs t ≤ limit := by
  simp [withinPenalty,charge,Preference.penalty,Preference.missed,List.filter_map,Function.comp_def]

private theorem penalty_le (t : Nat) :
    penalty rule price prefs t ≤ (prefs.map price).sum := by
  induction prefs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases eq : (rule x).test t <;>
      simp [penalty,Preference.penalty,Preference.missed,eq] at ih ⊢ <;> omega

private def limited (limit : Nat) :=
  all [all (required.map rule),withinPenalty (prefs.map fun x => (rule x,price x)) limit]

private def Allowed (t : Nat) :=
  lo ≤ t ∧ t ≤ hi ∧ ∀ x ∈ required, (rule x).test t

private theorem limited_iff (limit t : Nat) :
    (limited rule price required prefs limit).test t ↔
      (∀ x ∈ required, (rule x).test t) ∧ penalty rule price prefs t ≤ limit := by
  rw [limited,all_iff,List.forall_mem_cons,List.forall_mem_singleton,
    passes,withinPenalty_iff]
  rfl

private def best? :=
  let hard := all (required.map rule)
  let soft := prefs.map fun x => (rule x,price x)
  Threshold.findWith? (fun limit => (all [hard,withinPenalty soft limit]).earliest? lo hi)
    (prefs.map price).sum

private theorem best_spec :
    match best? rule lo hi price required prefs with
    | none => ¬ Feasible rule lo hi required
    | some (total,t) =>
      Allowed rule lo hi required t ∧ total = penalty rule price prefs t ∧
      ∀ k, Allowed rule lo hi required k → total ≤ penalty rule price prefs k ∧
        (total = penalty rule price prefs k → t ≤ k) := by
  let run := fun n => (limited rule price required prefs n).earliest? lo hi
  let P := fun n => ∃ t, Allowed rule lo hi required t ∧ penalty rule price prefs t ≤ n
  have check : ∀ n, (run n).isSome ↔ P n := by
    intro n
    have h := (limited rule price required prefs n).earliest_spec lo hi
    change match run n with | none => _ | some _ => _ at h
    cases e : run n <;> rw [e] at h
    · refine iff_of_false (by simp) ?_
      rintro ⟨t,⟨a,b,ok⟩,cost⟩
      exact h t a b ((limited_iff ..).mpr ⟨ok,cost⟩)
    · rename_i t
      obtain ⟨ok,cost⟩ := (limited_iff ..).mp h.2.2.1
      exact iff_of_true rfl ⟨t,⟨h.1,h.2.1,ok⟩,cost⟩
  have spec := Threshold.findWith_spec P run check (by
    rintro a b ⟨t,ok,cost⟩ le
    exact ⟨t,ok,Nat.le_trans cost le⟩) (prefs.map price).sum
  rw [show best? rule lo hi price required prefs = Threshold.findWith? run (prefs.map price).sum from rfl]
  cases e : Threshold.findWith? run (prefs.map price).sum with
  | none =>
    rw [e] at spec
    rintro ⟨t,ok⟩
    exact spec _ (Nat.le_refl _) ⟨t,ok,penalty_le ..⟩
  | some result =>
    obtain ⟨n,t⟩ := result
    rw [e] at spec
    obtain ⟨hit,_,_,least⟩ := spec
    have h := (limited rule price required prefs n).earliest_spec lo hi
    unfold run at hit
    rw [hit] at h
    obtain ⟨ok,cost⟩ := (limited_iff ..).mp h.2.2.1
    have valid : Allowed rule lo hi required t := ⟨h.1,h.2.1,ok⟩
    have bound := fun k (hk : Allowed rule lo hi required k) =>
      least _ ⟨k,hk,Nat.le_refl _⟩
    exact ⟨valid,Nat.le_antisymm (bound t valid) cost,fun k hk =>
      ⟨bound k hk,fun eq => h.2.2.2 k hk.1 hk.2.1
        ((limited_iff ..).mpr ⟨hk.2.2,Nat.le_of_eq eq.symm⟩)⟩⟩

/-- A cut and the preferences it misses, in input order. -/
structure Choice (A : Type) where
  tick : Nat
  missed : List A
  total : Nat
  deriving Repr, DecidableEq, BEq

/-- Minimize the total price of missed preferences, breaking ties by earliest
cut. If no cut satisfies the required rules, isolate a conflict among them. -/
def prefer : Except (List A) (Choice A) :=
  match best? rule lo hi price required prefs with
  | none => .error (conflict rule lo hi required)
  | some (total,t) => .ok ⟨t,Preference.missed (fun x => (rule x).test) prefs t,total⟩

theorem prefer_spec :
    match prefer rule lo hi price required prefs with
    | .error core => core.Sublist required ∧ ¬ Feasible rule lo hi core ∧
        ∀ ys, ys.Sublist core → ys.length < core.length → Feasible rule lo hi ys
    | .ok out =>
      lo ≤ out.tick ∧ out.tick ≤ hi ∧ (∀ x ∈ required, (rule x).test out.tick) ∧
      out.missed = Preference.missed (fun x => (rule x).test) prefs out.tick ∧
      out.total = (out.missed.map price).sum ∧
      ∀ k, lo ≤ k → k ≤ hi → (∀ x ∈ required, (rule x).test k) →
        let cost := Preference.penalty (fun x => (rule x).test) price prefs k
        out.total ≤ cost ∧ (out.total = cost → out.tick ≤ k) := by
  have spec := best_spec rule lo hi price required prefs
  unfold prefer
  cases eq : best? rule lo hi price required prefs with
  | none =>
    rw [eq] at spec
    exact conflict_spec rule lo hi required spec
  | some pair =>
    obtain ⟨n,t⟩ := pair
    rw [eq] at spec
    obtain ⟨⟨a,b,ok⟩,cost,least⟩ := spec
    exact ⟨a,b,ok,rfl,cost,fun k l h pass => least k ⟨l,h,pass⟩⟩

private def choiceAt (t : Nat) : Choice A :=
  let missed := Preference.missed (fun x => (rule x).test) prefs t
  ⟨t,missed,(missed.map price).sum⟩

private def improvements (test : Nat → TransitionRule) (report : Nat → Choice A)
    (last start cap : Nat) : List (Choice A) :=
  if cap = 0 then [] else
  match (test (cap-1)).earliest? start last with
  | none => []
  | some t =>
    let out := report t
    if h : out.total < cap then
      out :: improvements test report last (t+1) out.total
    else []
termination_by cap

/-- The earliest feasible cut followed by each strict improvement in penalty.
Search again only below the cost just attained, starting after the chosen tick. -/
def tradeoffs : List (Choice A) :=
  let hard := all (required.map rule)
  let soft := prefs.map fun x => (rule x,price x)
  improvements (fun n => all [hard,withinPenalty soft n]) (choiceAt rule price prefs)
    hi lo ((prefs.map price).sum + 1)

private theorem improvements_spec (cap : Nat) :
    let xs := improvements (limited rule price required prefs) (choiceAt rule price prefs) hi lo cap
    (∀ x ∈ xs, Allowed rule lo hi required x.tick ∧
      x = choiceAt rule price prefs x.tick ∧ x.total < cap) ∧
    (∀ k, Allowed rule lo hi required k → penalty rule price prefs k < cap →
      ∃ x ∈ xs, x.tick ≤ k ∧ x.total ≤ penalty rule price prefs k) ∧
    xs.Pairwise (fun x y => x.tick < y.tick ∧ y.total < x.total) := by
  induction cap using Nat.strongRecOn generalizing lo with
  | ind cap ih =>
    dsimp only
    rw [improvements]
    split
    · subst cap
      simp
    rename_i pos
    have h := (limited rule price required prefs (cap-1)).earliest_spec lo hi
    split
    · rename_i miss
      rw [miss] at h
      refine ⟨by simp,?_,by simp⟩
      rintro k ⟨a,b,ok⟩ cheaper
      exact (h k a b ((limited_iff ..).mpr ⟨ok,by omega⟩)).elim
    · rename_i t hit
      rw [hit] at h
      obtain ⟨a,b,passes,first⟩ := h
      obtain ⟨ok,cost⟩ := (limited_iff ..).mp passes
      let out := choiceAt rule price prefs t
      have eq : out.total = penalty rule price prefs t := rfl
      have lt : out.total < cap := by omega
      dsimp only
      rw [dite_eq_left lt]
      obtain ⟨valid,cover,pairs⟩ := ih out.total lt (t+1)
      refine ⟨?_,?_,List.pairwise_cons.mpr ⟨?_,pairs⟩⟩
      · intro x mem
        rcases List.mem_cons.mp mem with rfl|tail
        · exact ⟨⟨a,b,ok⟩,rfl,lt⟩
        obtain ⟨⟨l,r,pass⟩,same,lower⟩ := valid x tail
        exact ⟨⟨by omega,r,pass⟩,same,by omega⟩
      · rintro k ⟨l,r,pass⟩ lower
        have le := first k l r ((limited_iff ..).mpr ⟨pass,by omega⟩)
        by_cases cheap : out.total ≤ penalty rule price prefs k
        · exact ⟨out,List.mem_cons_self ..,le,cheap⟩
        have ne : t ≠ k := by rintro rfl; omega
        obtain ⟨x,mem,best⟩ := cover k ⟨by omega,r,pass⟩ (by omega)
        exact ⟨x,List.mem_cons_of_mem _ mem,best⟩
      · intro x mem
        exact ⟨(valid x mem).1.1,(valid x mem).2.2⟩

theorem tradeoffs_spec :
    let xs := tradeoffs rule lo hi price required prefs
    (∀ x ∈ xs, lo ≤ x.tick ∧ x.tick ≤ hi ∧ (∀ r ∈ required, (rule r).test x.tick) ∧
      x.missed = Preference.missed (fun r => (rule r).test) prefs x.tick ∧
      x.total = (x.missed.map price).sum) ∧
    (∀ k, lo ≤ k → k ≤ hi → (∀ r ∈ required, (rule r).test k) →
      ∃ x ∈ xs, x.tick ≤ k ∧
        x.total ≤ Preference.penalty (fun r => (rule r).test) price prefs k) ∧
    xs.Pairwise (fun x y => x.tick < y.tick ∧ y.total < x.total) := by
  obtain ⟨valid,cover,pairs⟩ :=
    improvements_spec rule lo hi price required prefs ((prefs.map price).sum+1)
  refine ⟨?_,?_,pairs⟩
  · intro x mem
    obtain ⟨⟨a,b,ok⟩,same,_⟩ := valid x mem
    exact ⟨a,b,ok,congrArg Choice.missed same,by rw [same]; rfl⟩
  · intro k a b ok
    exact cover k ⟨a,b,ok⟩ (Nat.lt_succ_of_le (penalty_le ..))

/-- A feasible cut appears exactly when every earlier feasible cut costs more. -/
theorem mem_tradeoffs_iff (x : Choice A) :
    x ∈ tradeoffs rule lo hi price required prefs ↔
      lo ≤ x.tick ∧ x.tick ≤ hi ∧ (∀ r ∈ required, (rule r).test x.tick) ∧
      x.missed = Preference.missed (fun r => (rule r).test) prefs x.tick ∧
      x.total = (x.missed.map price).sum ∧
      ∀ k, lo ≤ k → k < x.tick → (∀ r ∈ required, (rule r).test k) →
        x.total < Preference.penalty (fun r => (rule r).test) price prefs k := by
  obtain ⟨valid,cover,pairs⟩ := tradeoffs_spec rule lo hi price required prefs
  constructor
  · intro mem
    obtain ⟨a,b,ok,miss,total⟩ := valid x mem
    refine ⟨a,b,ok,miss,total,?_⟩
    intro k l earlier pass
    obtain ⟨y,hit,time,cost⟩ := cover k l (by omega) pass
    let R := fun p q : Choice A => p.tick < q.tick → q.total < p.total
    have fw : (tradeoffs rule lo hi price required prefs).Pairwise R :=
      pairs.imp fun h _ => h.2
    have bw : (tradeoffs rule lo hi price required prefs).Pairwise (flip R) :=
      pairs.imp fun h lt => (Nat.lt_asymm h.1 lt).elim
    have better : R y x := List.Pairwise.forall_of_forall_of_flip
      (fun _ _ lt => (Nat.lt_irrefl _ lt).elim) fw bw hit mem
    exact Nat.lt_of_lt_of_le (better (Nat.lt_of_le_of_lt time earlier)) cost
  · rintro ⟨a,b,ok,miss,total,strict⟩
    obtain ⟨y,mem,time,cost⟩ := cover x.tick a b ok
    obtain ⟨l,_,pass,m,n⟩ := valid y mem
    have same : y.tick = x.tick := by
      apply Nat.le_antisymm time
      apply Nat.le_of_not_gt
      intro lt
      have h := strict y.tick l lt pass
      rw [total,miss] at h
      rw [n,m] at cost
      exact (Nat.not_lt.mpr cost) h
    have eq : y = x := by
      cases x
      cases y
      simp only [Choice.mk.injEq] at *
      exact ⟨same,by rw [m,same,miss],by rw [n,m,same,total,miss]⟩
    exact eq ▸ mem

end Gamelib.TransitionRule
