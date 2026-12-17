import Gamelib.Core.Threshold.Basic
import Gamelib.Time.Pulse.Pair
import Gamelib.Time.Pulse.Residues

/-! Find the earliest tick shared by recurring windows. -/

namespace Gamelib.Cycle.Pulse

/-- Upper bound on the number of offset combinations before incompatible
choices are dropped. No offsets are materialized by this calculation. -/
def combinations (ps : List Pulse) := (ps.map count).prod

private def combinationsTR (ps : List Pulse) := ps.foldl (fun n q => n * q.count) 1

@[csimp] private theorem combinations_eq : combinations = combinationsTR := by
  funext ps
  rw [combinations, List.prod_eq_foldl, List.foldl_map]
  rfl

private def shared : List Pulse → List Cycle
  | [] => [⟨0,1,by decide⟩]
  | p :: ps =>
    let tail := shared ps
    p.residues.flatMap fun a => tail.filterMap a.intersect

-- Fold from the right to keep the original order of residue combinations.
private def sharedTR (ps : List Pulse) : List Cycle :=
  ps.reverse.foldl (fun tail p => p.residues.flatMap fun a =>
    tail.filterMap a.intersect) [⟨0,1,by decide⟩]

@[csimp] private theorem shared_eq : shared = sharedTR := by
  funext ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [shared, ih, sharedTR]

private theorem shared_length (ps : List Pulse) : (shared ps).length ≤ combinations ps := by
  induction ps with
  | nil => simp [shared,combinations]
  | cons p ps ih =>
    rw [shared]
    change (p.residues.flatMap _).length ≤ p.count * combinations ps
    rw [← length_residues]
    generalize p.residues = xs
    induction xs with
    | nil => simp
    | cons c xs rest =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add rest (Nat.le_trans (List.length_filterMap_le ..) ih)

private theorem shared_iff (ps : List Pulse) (t : Nat) :
    (∃ c ∈ shared ps, c.Occurs t) ↔ ∀ p ∈ ps, p.Active t := by
  induction ps with
  | nil => simp [shared,Occurs]
  | cons p ps ih =>
    rw [shared,List.forall_mem_cons,← ih,← residue_iff]
    simp only [List.mem_flatMap,List.mem_filterMap]
    constructor
    · rintro ⟨c,⟨a,ma,b,mb,hit⟩,occ⟩
      obtain ⟨ha,hb⟩ := (a.intersect_spec b t).mp ⟨c,hit,occ⟩
      exact ⟨⟨a,ma,ha⟩,b,mb,hb⟩
    · rintro ⟨⟨a,ma,ha⟩,b,mb,hb⟩
      obtain ⟨c,hit,occ⟩ := (a.intersect_spec b t).mpr ⟨ha,hb⟩
      exact ⟨c,⟨a,ma,b,mb,hit⟩,occ⟩

/-- Earliest tick inside every recurring window. An empty list accepts zero. -/
def firstCommon (ps : List Pulse) : Option Nat :=
  if combinations ps = 0 then none else ((shared ps).map Cycle.first).min?

theorem firstCommon_spec (ps : List Pulse) :
    match firstCommon ps with
    | none => ∀ t, ¬ ∀ p ∈ ps, p.Active t
    | some t => (∀ p ∈ ps, p.Active t) ∧ ∀ u, (∀ p ∈ ps, p.Active u) → t ≤ u := by
  unfold firstCommon
  by_cases empty : combinations ps = 0
  · rw [ite_eq_left empty]
    intro t ok
    obtain ⟨c,m,_⟩ := (shared_iff ps t).mpr ok
    have len := shared_length ps
    have := List.length_pos_of_mem m
    omega
  rw [ite_eq_right empty]
  cases h : ((shared ps).map Cycle.first).min? with
  | none =>
    intro t ok
    obtain ⟨c,m,_⟩ := (shared_iff ps t).mpr ok
    have mem : c.first ∈ (shared ps).map Cycle.first := List.mem_map_of_mem m
    rw [List.min?_eq_none_iff.mp h] at mem
    contradiction
  | some t =>
    obtain ⟨mem,least⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp mem
    refine ⟨(shared_iff ..).mp ⟨c,m,Nat.le_refl _,by simp⟩,?_⟩
    intro u ok
    obtain ⟨b,mb,hb⟩ := (shared_iff ps u).mpr ok
    exact Nat.le_trans (least _ (List.mem_map_of_mem mb)) hb.1

-- Each step discards only ticks that fail the current window.
private def advance : List Pulse → Nat → Option Nat
  | [], t => some t
  | q :: qs, t => (q.nextActive t).bind (advance qs)

private theorem advance_spec (ps : List Pulse) (t : Nat) :
    match advance ps t with
    | none => ∀ u, t ≤ u → ¬ ∀ q ∈ ps, q.Active u
    | some v => t ≤ v ∧ (v = t → ∀ q ∈ ps, q.Active t) ∧
        ∀ u, t ≤ u → (∀ q ∈ ps, q.Active u) → v ≤ u := by
  induction ps generalizing t with
  | nil => simp [advance]
  | cons q qs ih =>
    have step := q.nextActive_spec t
    rw [advance]
    cases hit : q.nextActive t with
    | none =>
      rw [hit] at step
      exact fun u le ok => step u le (ok q (by simp))
    | some r =>
      rw [hit] at step
      specialize ih r
      rw [Option.bind_some]
      have lower : ∀ u, t ≤ u → (∀ p ∈ q :: qs, p.Active u) → r ≤ u :=
        fun u le ok => step.2.2 u le (ok q (by simp))
      cases rest : advance qs r with
      | none =>
        rw [rest] at ih
        exact fun u le ok => ih u (lower u le ok) (List.forall_mem_cons.mp ok).2
      | some v =>
        rw [rest] at ih
        refine ⟨Nat.le_trans step.1 ih.1,?_,fun u le ok =>
          ih.2.2 u (lower u le ok) (List.forall_mem_cons.mp ok).2⟩
        intro eq
        have same := Nat.le_antisymm (Nat.le_trans ih.1 (Nat.le_of_eq eq)) step.1
        subst r
        exact List.forall_mem_cons.mpr ⟨step.2.1,ih.2.1 eq⟩

private def jump (ps : List Pulse) (finish : Nat → Option Nat) (limit : Nat) : Nat → Nat → Option Nat
  | 0, t => finish t
  | n+1, t =>
    match advance ps t with
    | none => none
    | some v =>
      if v = t then some t
      else if 0 < limit ∧ limit ≤ v then finish v
      else jump ps finish limit n v

private theorem jump_eq (ps : List Pulse) (finish : Nat → Option Nat) (limit : Nat) (fuel t : Nat)
    (lo : ∀ u, firstCommon ps = some u → t ≤ u)
    (done : ∀ v, min limit (t + fuel) ≤ v → (∀ u, firstCommon ps = some u → v ≤ u) →
      finish v = firstCommon ps) : jump ps finish limit fuel t = firstCommon ps := by
  induction fuel generalizing t with
  | zero => exact done t (by omega) lo
  | succ n ih =>
    have spec := firstCommon_spec ps
    have step := advance_spec ps t
    rw [jump]
    cases hit : advance ps t with
    | none =>
      rw [hit] at step
      cases res : firstCommon ps with
      | none => rfl
      | some u => rw [res] at spec; exact False.elim (step u (lo u res) spec.1)
    | some v =>
      rw [hit] at step
      have lower : ∀ u, firstCommon ps = some u → v ≤ u := by
        intro u res
        rw [res] at spec
        exact step.2.2 u (lo u res) spec.1
      by_cases eq : v = t
      · simp only [ite_eq_left eq]
        have ok := step.2.1 eq
        cases res : firstCommon ps with
        | none => rw [res] at spec; exact False.elim (spec t ok)
        | some u =>
          rw [res] at spec
          exact congrArg some (Nat.le_antisymm (lo u res) (spec.2 t ok))
      · simp only [ite_eq_right eq]
        have lt := Nat.lt_of_le_of_ne step.1 (Ne.symm eq)
        split
        · exact done v (by omega) lower
        exact ih v lower (fun w le => done w (by omega))

private def horizon (ps : List Pulse) : Nat :=
  (ps.foldl (fun n p => max n p.cycle.first) 0) +
  (ps.foldl (fun n p => n.lcm p.cycle.period) 1)

private theorem bounds (ps : List Pulse) (a b : Nat) (pos : 0 < b) :
    let start := ps.foldl (fun n p => max n p.cycle.first) a
    let span := ps.foldl (fun n p => n.lcm p.cycle.period) b
    a ≤ start ∧ b ∣ span ∧ 0 < span ∧
      ∀ p ∈ ps, p.cycle.first ≤ start ∧ p.cycle.period ∣ span := by
  induction ps generalizing a b with
  | nil => simp [pos]
  | cons p ps ih =>
    obtain ⟨lo,dvd,positive,rest⟩ :=
      ih (max a p.cycle.first) (b.lcm p.cycle.period) (Nat.lcm_pos pos p.cycle.positive)
    refine ⟨Nat.le_trans (Nat.le_max_left ..) lo,Nat.dvd_trans (Nat.dvd_lcm_left ..) dvd,
      positive,?_⟩
    intro q mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨Nat.le_trans (Nat.le_max_right ..) lo,Nat.dvd_trans (Nat.dvd_lcm_right ..) dvd⟩
    · exact rest q tail

-- After the last opening, stepping back one common period preserves every residue.
private theorem first_lt_horizon {ps : List Pulse} {t : Nat}
    (hit : firstCommon ps = some t) : t < horizon ps := by
  have spec := firstCommon_spec ps
  rw [hit] at spec
  let span := ps.foldl (fun n p => n.lcm p.cycle.period) 1
  obtain ⟨_,_,pos,all⟩ := bounds ps 0 1 (by decide)
  apply Nat.lt_of_not_ge
  intro late
  unfold horizon at late
  have earlier : ∀ p ∈ ps, p.Active (t-span) := by
    intro p mem
    obtain ⟨first,dvd⟩ := all p mem
    have on := (p.active_iff t).mpr (spec.1 p mem)
    apply (p.active_iff _).mp
    simp only [active,Bool.and_eq_true,decide_eq_true_eq] at on ⊢
    refine ⟨by omega,?_⟩
    have eq : t - p.cycle.first = (t - span - p.cycle.first) + span := by omega
    rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd dvd,Nat.add_zero,Nat.mod_mod] at on
    exact on.2
  have := spec.2 _ earlier
  omega

-- Keep the original unfolding equation public and the compiled fallback
-- independent of the compiler rewrite for firstCommon.
private def byOffsets (ps : List Pulse) : Option Nat :=
  if combinations ps = 0 then none else ((shared ps).map Cycle.first).min?

private def finishSearch (ps : List Pulse) (t : Nat) : Option Nat :=
  let limit := horizon ps
  let starts := ps.foldl (fun n q => n + ((limit - t) / q.cycle.period + 1)) 0
  -- Cap the estimate once it reaches the competing search cost.
  let offsets := ps.foldl (fun n q => min starts (n * q.count)) 1
  -- Before allocating offset lists, spend at most one window check per
  -- combination on extra passes. Stop at the horizon even if fuel remains.
  let fuel := if offsets < starts then offsets / ps.length else limit - t
  jump ps (fun v => if limit ≤ v then none else byOffsets ps) limit fuel t

private theorem finishSearch_eq (ps : List Pulse) (t : Nat)
    (lo : ∀ u, firstCommon ps = some u → t ≤ u) :
    finishSearch ps t = firstCommon ps := by
  unfold finishSearch
  apply jump_eq _ _ _ _ _ lo
  intro v _ lower
  split
  · cases hit : firstCommon ps with
    | none => rfl
    | some u =>
      have := first_lt_horizon hit
      have := lower u hit
      omega
  · rfl

private theorem unit_pair (a b : Pulse) (ha : a.width = 1) (hb : b.width = 1) :
    (a.cycle.intersect b.cycle).map Cycle.first = firstCommon [a,b] := by
  have spec := firstCommon_spec [a,b]
  have both (t : Nat) : (∀ p ∈ [a,b], p.Active t) ↔
      ∃ c ∈ a.cycle.intersect b.cycle, c.Occurs t := by
    rw [intersect_spec]
    simp [a.active_one_iff ha,b.active_one_iff hb]
  cases hit : a.cycle.intersect b.cycle with
  | none =>
    cases result : firstCommon [a,b] with
    | none => rfl
    | some t =>
      rw [result] at spec
      have := (both t).mp spec.1
      simp [hit] at this
  | some c =>
    have start := (both c.first).mpr ⟨c,hit,Nat.le_refl _,by simp⟩
    cases result : firstCommon [a,b] with
    | none => rw [result] at spec; exact False.elim (spec _ start)
    | some t =>
      rw [result] at spec
      have occ := (both t).mp spec.1
      simp [hit] at occ
      exact congrArg some (Nat.le_antisymm occ.1 (spec.2 _ start))

-- The last jump gives a lower bound even when both windows open late.
private def pairSearch (a b : Pulse) (lo : Nat) : Option Nat :=
  let hi := horizon [a,b]
  if lo < hi ∧ a.hasOverlapBy b hi then
    some (Threshold.leastFrom (a.hasOverlapBy b) lo hi)
  else none

private theorem pairSearch_eq (a b : Pulse) (lo : Nat)
    (lower : ∀ t, firstCommon [a,b] = some t → lo ≤ t) :
    pairSearch a b lo = firstCommon [a,b] := by
  let P := fun t => ∃ u ≤ t, a.Active u ∧ b.Active u
  have mono : ∀ {x y}, P x → x ≤ y → P y := by
    rintro x y ⟨u,le,ok⟩ xy
    exact ⟨u,Nat.le_trans le xy,ok⟩
  have spec := firstCommon_spec [a,b]
  unfold pairSearch
  dsimp only
  cases res : firstCommon [a,b] with
  | none =>
    rw [res] at spec
    split
    · next h =>
        obtain ⟨u,_,ok⟩ := (a.hasOverlapBy_iff b _).mp h.2
        exact False.elim (spec u (by simpa using ok))
    · rfl
  | some t =>
    rw [res] at spec
    have hit : P t := ⟨t,Nat.le_refl _,by simpa using spec.1⟩
    have before : ∀ v, P v → t ≤ v := by
      rintro v ⟨u,uv,ok⟩
      exact Nat.le_trans (spec.2 u (by simpa using ok)) uv
    have low := lower t res
    have high := first_lt_horizon res
    have upper := mono hit (Nat.le_of_lt high)
    rw [ite_eq_left ⟨Nat.lt_of_le_of_lt low high,(a.hasOverlapBy_iff b _).mpr upper⟩]
    have result := Threshold.leastFrom_spec (a.hasOverlapBy b) P (a.hasOverlapBy_iff b) mono
      lo _ upper (fun v ok => Nat.le_trans low (before v ok))
    exact congrArg some (Nat.le_antisymm (result.2 t hit) (before _ result.1))

private def fastPair (a b : Pulse) : Option Nat :=
  if a.width = 1 ∧ b.width = 1 then (a.cycle.intersect b.cycle).map Cycle.first
  else
    let limit := if a.cycle.period = b.cycle.period then
      max a.cycle.first b.cycle.first + a.cycle.period else 0
    jump [a,b] (pairSearch a b) limit 8 0

private theorem fastPair_eq (a b : Pulse) : fastPair a b = firstCommon [a,b] := by
  unfold fastPair
  split
  · rename_i one
    exact unit_pair a b one.1 one.2
  · exact jump_eq _ _ _ _ _ (fun _ _ => Nat.zero_le _) (fun v _ => pairSearch_eq a b v)

/-- Earliest tick at or after `t` when both windows are active. -/
def nextOverlap (a b : Pulse) (t : Nat) :=
  (fastPair (a.fromTick t) (b.fromTick t)).map (max t)

theorem nextOverlap_spec (a b : Pulse) (t : Nat) :
    match a.nextOverlap b t with
    | none => ∀ u, t ≤ u → ¬ (a.Active u ∧ b.Active u)
    | some v => t ≤ v ∧ (a.Active v ∧ b.Active v) ∧
        ∀ u, t ≤ u → (a.Active u ∧ b.Active u) → v ≤ u := by
  have after (u : Nat) (le : t ≤ u) (both : a.Active u ∧ b.Active u) :
      ∀ p ∈ [a.fromTick t,b.fromTick t], p.Active u := by
    simpa [fromTick_active _ t u le] using both
  have activeMax (p : Pulse) (v : Nat) (on : (p.fromTick t).Active v) :
      p.Active (max t v) := by
    rcases Nat.lt_or_ge v t with lt | le
    · rw [Nat.max_eq_left (Nat.le_of_lt lt)]
      exact p.fromTick_early t v lt on
    · rw [Nat.max_eq_right le]
      exact (p.fromTick_active t v le).mp on
  have spec := firstCommon_spec [a.fromTick t,b.fromTick t]
  rw [nextOverlap,fastPair_eq]
  cases result : firstCommon [a.fromTick t,b.fromTick t] with
  | none =>
    rw [result] at spec
    exact fun u le both => spec u (after u le both)
  | some v =>
    rw [result] at spec
    exact ⟨Nat.le_max_left _ _,
      ⟨activeMax a v (spec.1 _ (by simp)),activeMax b v (spec.1 _ (by simp))⟩,
      fun u le both => Nat.max_le.mpr ⟨le,spec.2 u (after u le both)⟩⟩

-- A common tick must also be a hit for any chosen pair. Use that hit as
-- the next lower bound, then check every window before accepting it.
private def skipPair (ps : List Pulse) (a b : Pulse) : Nat → Nat → Option Nat
  | 0, t => finishSearch ps t
  | n+1, t =>
    match a.nextOverlap b t with
    | none => none
    | some v => jump ps (skipPair ps a b n) 0 3 v

private theorem skipPair_eq (ps : List Pulse) (a b : Pulse) (ma : a ∈ ps) (mb : b ∈ ps)
    (n t : Nat) (lo : ∀ u, firstCommon ps = some u → t ≤ u) :
    skipPair ps a b n t = firstCommon ps := by
  induction n generalizing t with
  | zero => exact finishSearch_eq ps t lo
  | succ n ih =>
    have both (u : Nat) (res : firstCommon ps = some u) : a.Active u ∧ b.Active u := by
      have spec := firstCommon_spec ps
      rw [res] at spec
      exact ⟨spec.1 a ma,spec.1 b mb⟩
    have pair := a.nextOverlap_spec b t
    rw [skipPair]
    cases h : a.nextOverlap b t with
    | none =>
      rw [h] at pair
      cases res : firstCommon ps with
      | none => rfl
      | some u => exact False.elim (pair u (lo u res) (both u res))
    | some v =>
      rw [h] at pair
      exact jump_eq _ _ _ _ _ (fun u res => pair.2.2 u (lo u res) (both u res))
        (fun w _ => ih w)

-- Favor long periods. Continuous windows and duplicate constraints
-- cannot force further jumps once their first tick has passed.
private def priority (q : Pulse) :=
  if q.width < q.cycle.period then q.cycle.period else 0

private def otherPriority (a b : Pulse) :=
  if a.cycle.period = b.cycle.period ∧ a.width = b.width ∧
      (a.cycle.first = b.cycle.first ∨
       a.cycle.first % a.cycle.period = b.cycle.first % b.cycle.period)
  then 0 else priority b

private def refineSearch (ps : List Pulse) (t : Nat) :=
  match ps.maxOn? priority with
  | none => finishSearch ps t
  | some a =>
    match ps.maxOn? (otherPriority a) with
    | none => finishSearch ps t
    | some b => skipPair ps a b 4 t

private theorem refineSearch_eq (ps : List Pulse) (t : Nat)
    (lo : ∀ u, firstCommon ps = some u → t ≤ u) :
    refineSearch ps t = firstCommon ps := by
  unfold refineSearch
  split
  · exact finishSearch_eq ps t lo
  next a ha =>
    split
    · exact finishSearch_eq ps t lo
    next b hb => exact skipPair_eq ps a b (List.maxOn?_mem ha) (List.maxOn?_mem hb) 4 t lo

private def firstCommonFast : List Pulse → Option Nat
  | [a,b] => fastPair a b
  | ps => jump ps (refineSearch ps) 0 3 0

@[csimp] private theorem firstCommon_eq : firstCommon = firstCommonFast := by
  funext ps
  symm
  unfold firstCommonFast
  split
  · exact fastPair_eq _ _
  · exact jump_eq _ _ _ _ _ (fun _ _ => Nat.zero_le _) (fun v _ => refineSearch_eq _ v)

end Gamelib.Cycle.Pulse
