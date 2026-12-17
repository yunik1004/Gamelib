import Gamelib.Core.Foundation.Types
import Gamelib.Presentation.Feedback.Plan
import Gamelib.Time.Spacetime.Order
import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Threshold.Basic
import Gamelib.Presentation.CueCompletion.Bounds

namespace Gamelib.CuePlan

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

private abbrev Output (E C I : Type) := Timed Nat (Cue E C I)

/-- The start tick followed by each opening and the tick after each inclusive deadline.
Preserve declaration order and duplicate boundaries. -/
def completionBoundaries (start : Nat) :=
  start :: plan.rules.flatMap fun r =>
    [r.trigger.atTime + r.delay.first, r.trigger.atTime + r.delay.last + 1]

theorem accepts_eq_between_boundaries (base : Nat) (x : Timed Nat (Cue E C I)) (t : Nat)
    (same : ∀ n ∈ plan.completionBoundaries base, n ≤ x.atTime ↔ n ≤ t)
    (r : CueRule E C I) (hr : r ∈ plan.rules) :
    r.accepts {x with atTime := t} = r.accepts x := by
  have a := same (r.trigger.atTime+r.delay.first)
    (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,by simp⟩))
  have b := same (r.trigger.atTime+r.delay.last+1)
    (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,by simp⟩))
  apply Bool.eq_iff_iff.mpr
  simp only [CueRule.accepts,Bool.and_eq_true,decide_eq_true_eq,Interval.contains]
  constructor <;> rintro ⟨⟨h,_⟩,_,_⟩ <;> exact ⟨⟨h,by omega⟩,by omega,by omega⟩

private def choices (start : Nat) (r : CueRule E C I) : Timeline Nat (Cue E C I) :=
  let times := (plan.completionBoundaries start).filter fun t =>
    start ≤ t && r.trigger.atTime + r.delay.first ≤ t && t ≤ r.trigger.atTime + r.delay.last
  times.eraseDups.flatMap fun t =>
    r.variants.eraseDups.map fun v => ⟨t,r.trigger.event,r.channel,v⟩

-- Two choices with identical counts against every rule lead to the same
-- remaining problem. Keep the first variant and timestamp for each pattern.
private def patternOf (x : Output E C I) := plan.rules.map fun r => r.accepts x

private def options (start : Nat) (r : CueRule E C I) :=
  distinctFirstBy plan.patternOf (plan.choices start r)

private theorem representative (start : Nat) (r : CueRule E C I) (mem : r ∈ plan.rules)
    (x : Output E C I) (after : start ≤ x.atTime) (hit : r.accepts x) :
    ∃ y ∈ plan.choices start r, start ≤ y.atTime ∧ y.atTime ≤ x.atTime ∧
      ∀ s ∈ plan.rules, s.accepts y = s.accepts x := by
  let times := (plan.completionBoundaries start).filter (· ≤ x.atTime)
  have initial : start ∈ times := by simp [times,completionBoundaries,after]
  let t := times.max (List.ne_nil_of_mem initial)
  have bound (k) (m : k ∈ plan.completionBoundaries start) (le : k ≤ x.atTime) : k ≤ t :=
    List.le_max_of_mem (List.mem_filter.mpr ⟨m,decide_eq_true le⟩)
  have first : start ≤ t := List.le_max_of_mem initial
  have sub := List.mem_filter.mp (List.max_mem (l := times) (List.ne_nil_of_mem initial))
  have last : t ≤ x.atTime := of_decide_eq_true sub.2
  have same := plan.accepts_eq_between_boundaries start x t
    (fun n mn => ⟨bound n mn,fun le => Nat.le_trans le last⟩)
  refine ⟨{x with atTime := t},?_,first,last,same⟩
  have accepted := (same r mem).trans hit
  simp [CueRule.accepts,Interval.contains] at accepted
  obtain ⟨⟨⟨⟨cause,channel⟩,asset⟩,time⟩,lo,hi⟩ := accepted
  apply List.mem_flatMap.mpr
  refine ⟨t,List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨sub.1,?_⟩),?_⟩
  · simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  · exact List.mem_map.mpr ⟨x.event.asset,List.mem_eraseDups.mpr asset,by
      simp only [← cause,← channel]⟩

private def short (trace : Timeline Nat (Cue E C I)) (r : CueRule E C I) :=
  decide (trace.countP r.accepts < r.count.first)

private def deficit (rs : List (CueRule E C I)) (trace : Timeline Nat (Cue E C I)) :=
  (rs.map fun r => r.count.first - trace.countP r.accepts).sum

private theorem deficit_ge (rs : List (CueRule E C I)) (trace : Timeline Nat (Cue E C I))
    (r : CueRule E C I) (mem : r ∈ rs) :
    r.count.first - trace.countP r.accepts ≤ deficit rs trace := by
  induction rs with
  | nil => contradiction
  | cons s rs ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst s; exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)

private theorem decrease (rs : List (CueRule E C I)) (trace : Timeline Nat (Cue E C I))
    (y : Output E C I) :
    deficit rs (y::trace) ≤ deficit rs trace ∧
      ∀ r ∈ rs, short trace r → r.accepts y → deficit rs (y::trace) < deficit rs trace := by
  induction rs with
  | nil => simp [deficit]
  | cons r rs ih =>
    simp only [deficit, List.map_cons, List.sum_cons, List.countP_cons] at *
    refine ⟨by omega,?_⟩
    intro s member need hit
    rcases List.mem_cons.mp member with eq | tail
    · subst s
      simp only [short,decide_eq_true_eq] at need
      rw [ite_eq_left hit]
      omega
    · have := ih.2 s tail need hit
      omega

variable (start through : Nat)

private theorem permute {xs ys : Timeline Nat (Cue E C I)} (perm : xs.Perm ys)
    (ok : plan.accepts through xs) : plan.accepts through ys := by
  obtain ⟨rules,events⟩ := (plan.accepts_iff _ _).mp ok
  apply (plan.accepts_iff _ _).mpr
  refine ⟨fun r hr => ?_,fun x hx => events x (perm.mem_iff.mpr hx)⟩
  obtain ⟨deadline,assets,passed⟩ := rules r hr
  refine ⟨deadline,assets,?_⟩
  simpa only [CueRule.satisfied,perm.countP_eq r.accepts] using passed

private def buildTrace (trace : Timeline Nat (Cue E C I)) (fuel : Nat) :
    Option (Timeline Nat (Cue E C I)) :=
  if !plan.allowed through trace then none
  else match plan.rules.find? (short trace) with
    | none => some []
    | some r =>
      if trace.countP r.accepts + fuel < r.count.first then none else
      match fuel with
      | 0 => none
      | n+1 => (plan.options start r).findSome? fun y =>
        (buildTrace (y::trace) n).map (y :: ·)

private theorem build_sound (trace : Timeline Nat (Cue E C I)) (fuel : Nat)
    (extra : Timeline Nat (Cue E C I))
    (hit : plan.buildTrace start through trace fuel = some extra) :
    plan.accepts through (extra ++ trace) ∧ (∀ y ∈ extra, start ≤ y.atTime) ∧
      extra.length ≤ fuel := by
  rw [buildTrace] at hit
  split at hit
  · contradiction
  rename_i valid
  have ok := (plan.allowed_iff through trace).mp (by simpa using valid)
  split at hit
  · rename_i done
    cases hit
    refine ⟨(plan.accepts_iff _ _).mpr ⟨?_,ok.2⟩,by simp,by simp⟩
    intro r mem
    obtain ⟨deadline,assets,cap⟩ := ok.1 r mem
    have low := List.find?_eq_none.mp done r mem
    simp only [short,decide_eq_true_eq] at low
    exact ⟨deadline,assets,(r.satisfied_iff _).mpr ⟨Nat.le_of_not_gt low,cap⟩⟩
  · rename_i r _
    split at hit
    · contradiction
    cases fuel with
    | zero => contradiction
    | succ n =>
      obtain ⟨before,y,after,eq,success,_⟩ := List.findSome?_eq_some_iff.mp hit
      obtain ⟨tail,found,rfl⟩ := Option.map_eq_some_iff.mp success
      obtain ⟨pass,times,size⟩ := build_sound _ _ _ found
      have mem : y ∈ plan.choices start r := by
        apply distinctFirstBy_subset plan.patternOf
        change y ∈ plan.options start r
        rw [eq]
        simp
      obtain ⟨t,ht,member⟩ := List.mem_flatMap.mp mem
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp member
      have lower := (List.mem_filter.mp (List.mem_eraseDups.mp ht)).2
      simp only [Bool.and_eq_true,decide_eq_true_eq] at lower
      exact ⟨plan.permute through List.perm_middle pass, List.forall_mem_cons.mpr ⟨lower.1.1,times⟩,
        Nat.succ_le_succ size⟩

private theorem replace_event (x y : Output E C I) (trace : Timeline Nat (Cue E C I))
    (ok : plan.accepts through (x::trace))
    (same : ∀ r ∈ plan.rules, r.accepts y = r.accepts x) :
    plan.accepts through (y::trace) := by
  obtain ⟨rules,events⟩ := (plan.accepts_iff _ _).mp ok
  apply (plan.accepts_iff _ _).mpr
  constructor
  · intro r mem
    obtain ⟨deadline,assets,check⟩ := rules r mem
    exact ⟨deadline,assets,by simpa only [CueRule.satisfied,List.countP_cons,same r mem] using check⟩
  · rw [List.forall_mem_cons] at events ⊢
    obtain ⟨⟨_,r,mem,hit⟩,tail⟩ := events
    have accepted := (same r mem).trans hit
    refine ⟨⟨Nat.le_trans ?_ (rules r mem).1,r,mem,accepted⟩,tail⟩
    simp [CueRule.accepts,Interval.contains] at accepted
    omega

private theorem build_complete (trace extra : Timeline Nat (Cue E C I)) (fuel : Nat)
    (enough : deficit plan.rules trace ≤ fuel ∨ extra.length ≤ fuel)
    (ok : plan.accepts through (extra ++ trace)) (times : ∀ y ∈ extra, start ≤ y.atTime) :
    (plan.buildTrace start through trace fuel).isSome := by
  have valid := plan.allowed_of_accepts through (List.suffix_append extra trace).sublist ok
  have rules := ((plan.accepts_iff _ _).mp ok).1
  rw [buildTrace,ite_eq_right (by simp [valid])]
  split
  · rfl
  · rename_i r found
    have mem := List.mem_of_find?_eq_some found
    have need := List.find?_some found
    have low := ((r.satisfied_iff _).mp (rules r mem).2.2).1
    rw [List.countP_append] at low
    have miss := of_decide_eq_true need
    have lower := deficit_ge plan.rules trace r mem
    have upper : extra.countP r.accepts ≤ extra.length := List.countP_le_length
    rw [ite_eq_right (by omega)]
    obtain ⟨x,hx,hit⟩ := List.countP_pos_iff.mp (show 0 < extra.countP r.accepts by omega)
    obtain ⟨z,hz,_,_,matchZ⟩ := plan.representative start r mem x (times x hx) hit
    have cover := distinctFirstBy_cover plan.patternOf (plan.choices start r)
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp (cover (List.mem_map_of_mem hz))
    have same (s : CueRule E C I) (hs : s ∈ plan.rules) : s.accepts y = s.accepts x :=
      (List.map_inj_left.mp eq s hs).trans (matchZ s hs)
    have dec := (decrease plan.rules trace y).2 r mem need ((same r mem).trans hit)
    have size := List.length_erase_of_mem hx
    have pos := List.length_pos_of_mem hx
    cases fuel with
    | zero => omega
    | succ n =>
      apply List.findSome?_isSome_iff.mpr
      refine ⟨y,hy,?_⟩
      have head := plan.permute through ((List.perm_cons_erase hx).append_right trace) ok
      have changed := plan.replace_event through x y _ head same
      have rest := plan.permute through List.perm_middle.symm changed
      have result := build_complete (y::trace) (extra.erase x) n (by omega) rest
        (fun z hz => times z (List.mem_of_mem_erase hz))
      simpa using result

private def canFill (fixed : Timeline Nat (Cue E C I)) (n : Nat) :=
  (plan.buildTrace start through fixed n).isSome

private theorem canFill_mono (fixed : Timeline Nat (Cue E C I)) {m n : Nat}
    (ok : plan.canFill start through fixed m) (le : m ≤ n) :
    plan.canFill start through fixed n := by
  obtain ⟨extra,hit⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨pass,times,len⟩ := plan.build_sound start through fixed m extra hit
  exact plan.build_complete start through fixed extra n (.inr (Nat.le_trans len le)) pass times

private def minimumAtMost (fixed : Timeline Nat (Cue E C I)) (cap : Nat) :=
  Threshold.leastFrom (plan.canFill start through fixed) (plan.completionLowerBound start fixed) cap

private theorem minimumAtMost_spec (fixed : Timeline Nat (Cue E C I)) (cap : Nat)
    (bound : plan.canFill start through fixed cap) :
    plan.canFill start through fixed (plan.minimumAtMost start through fixed cap) ∧
    ∀ n, plan.canFill start through fixed n → plan.minimumAtMost start through fixed cap ≤ n := by
  apply Threshold.leastFrom_spec _ (fun n => plan.canFill start through fixed n = true)
    (fun _ => Iff.rfl) (plan.canFill_mono start through fixed) _ _ bound
  intro n ok
  obtain ⟨ys,hit⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨valid,after,size⟩ := plan.build_sound start through fixed _ ys hit
  exact Nat.le_trans (plan.completionLowerBound_le start through fixed ys
    (plan.permute through List.perm_append_comm valid) after) size

private def minimumSize (fixed : Timeline Nat (Cue E C I)) :=
  plan.minimumAtMost start through fixed (plan.unmetCount fixed)

private theorem minimumSize_le (fixed extra : Timeline Nat (Cue E C I))
    (pass : plan.accepts through (fixed ++ extra)) (times : ∀ y ∈ extra, start ≤ y.atTime) :
    plan.canFill start through fixed (plan.minimumSize start through fixed) ∧
      plan.minimumSize start through fixed ≤ extra.length ∧
      plan.minimumSize start through fixed ≤ deficit plan.rules fixed := by
  have ok := plan.permute through List.perm_append_comm pass
  have bound := plan.build_complete start through fixed extra _ (.inl (Nat.le_refl _)) ok times
  have h := plan.minimumAtMost_spec start through fixed _ bound
  exact ⟨h.1,h.2 _ (plan.build_complete start through fixed extra _ (.inr (Nat.le_refl _)) ok times),
    h.2 _ bound⟩

-- Return just the new outputs. Fixed entries can also describe scheduled future cues.
/-- Extend a fixed recording with outputs in the inclusive range from start to through.
Return a shortest time-ordered list of additions. -/
def completion? (fixed : Timeline Nat (Cue E C I)) :=
  (plan.buildTrace start through fixed (plan.minimumSize start through fixed)).map
    (fun extra => extra.mergeSort Timed.noLater)

theorem completion_spec (fixed : Timeline Nat (Cue E C I)) :
    match plan.completion? start through fixed with
    | none => ∀ extra : Timeline Nat (Cue E C I), (∀ y ∈ extra, start ≤ y.atTime) →
        ¬ plan.accepts through (fixed ++ extra)
    | some extra => plan.accepts through (fixed ++ extra) ∧
        (∀ y ∈ extra, start ≤ y.atTime ∧ y.atTime ≤ through) ∧
        extra.Pairwise (fun a b => a.atTime ≤ b.atTime) ∧
        extra.length ≤ (plan.rules.map fun r => r.count.first - fixed.countP r.accepts).sum := by
  unfold completion?
  cases hit : plan.buildTrace start through fixed (plan.minimumSize start through fixed) with
  | none =>
    intro extra times ok
    have possible := (plan.minimumSize_le start through fixed extra ok times).1
    simp [canFill, hit] at possible
  | some extra =>
    obtain ⟨ok,times,len⟩ := plan.build_sound start through fixed _ _ hit
    have perm := List.mergeSort_perm extra Timed.noLater
    have pass := plan.permute through
      (List.perm_append_comm.trans (List.Perm.append_left fixed perm.symm)) ok
    refine ⟨pass,?_,Timed.sort_ordered _,?_⟩
    · intro y hy
      exact ⟨times y (perm.mem_iff.mp hy),
        (((plan.accepts_iff _ _).mp pass).2 y (List.mem_append_right _ hy)).1⟩
    · have best := (plan.minimumSize_le start through fixed extra
        (plan.permute through List.perm_append_comm ok) times).2.2
      exact Nat.le_trans (Nat.le_of_eq perm.length_eq) (Nat.le_trans len best)

/-- No valid extension starting at the requested tick or later uses fewer outputs. -/
theorem completion_shortest (fixed extra other : Timeline Nat (Cue E C I))
    (hit : plan.completion? start through fixed = some extra)
    (pass : plan.accepts through (fixed ++ other)) (times : ∀ y ∈ other, start ≤ y.atTime) :
    extra.length ≤ other.length := by
  obtain ⟨xs,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have len := (plan.build_sound start through fixed _ xs found).2.2
  rw [List.length_mergeSort]
  exact Nat.le_trans len (plan.minimumSize_le start through fixed other pass times).2.1

/-- Last inclusive deadline, or zero for an empty plan. -/
def lastDeadline :=
  (0 :: plan.rules.map fun r => r.trigger.atTime + r.delay.last).max (by simp)

theorem accepts_at_deadline (trace : Timeline Nat (Cue E C I)) (ok : plan.accepts through trace) :
    plan.accepts plan.lastDeadline trace := by
  obtain ⟨rules,events⟩ := (plan.accepts_iff _ _).mp ok
  have le (r : CueRule E C I) (mem : r ∈ plan.rules) :
      r.trigger.atTime + r.delay.last ≤ plan.lastDeadline := by
    apply List.le_max_of_mem
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem mem)
  apply (plan.accepts_iff _ _).mpr
  refine ⟨fun r hr => ⟨le r hr,(rules r hr).2⟩,?_⟩
  intro x mem
  obtain ⟨_,r,hr,hit⟩ := events x mem
  refine ⟨Nat.le_trans ?_ (le r hr),r,hr,hit⟩
  simp [CueRule.accepts,Interval.contains] at hit
  omega

/-- Construct one complete recording, or rule out every recording at every deadline. -/
def synthesize? := plan.completion? 0 plan.lastDeadline []

theorem synthesize_spec :
    match plan.synthesize? with
    | none => ∀ t trace, ¬ plan.accepts t trace
    | some trace => plan.accepts plan.lastDeadline trace ∧
        trace.Pairwise (fun a b => a.atTime ≤ b.atTime) ∧
        trace.length ≤ (plan.rules.map fun r => r.count.first).sum := by
  have h := plan.completion_spec 0 plan.lastDeadline []
  unfold synthesize?
  cases hit : plan.completion? 0 plan.lastDeadline [] with
  | none =>
    rw [hit] at h
    intro t trace ok
    exact h trace (fun _ _ => Nat.zero_le _) (plan.accepts_at_deadline t trace ok)
  | some trace =>
    rw [hit] at h
    exact ⟨h.1,h.2.2.1,by simpa using h.2.2.2⟩

/-- Compare the synthesized trace with any accepted recording, regardless of its horizon. -/
theorem synthesize_shortest (trace other : Timeline Nat (Cue E C I))
    (hit : plan.synthesize? = some trace) (pass : plan.accepts through other) :
    trace.length ≤ other.length :=
  plan.completion_shortest 0 plan.lastDeadline [] trace other hit
    (plan.accepts_at_deadline through other pass) (fun _ _ => Nat.zero_le _)

/-- Test existence without minimizing the number of new outputs. -/
def canComplete (fixed : Timeline Nat (Cue E C I)) :=
  plan.canFill start through fixed (deficit plan.rules fixed)

theorem canComplete_iff (fixed : Timeline Nat (Cue E C I)) :
    plan.canComplete start through fixed ↔
      ∃ extra : Timeline Nat (Cue E C I), plan.accepts through (fixed ++ extra) ∧
        ∀ x ∈ extra, start ≤ x.atTime := by
  constructor
  · intro feasible
    obtain ⟨extra,hit⟩ := Option.isSome_iff_exists.mp feasible
    obtain ⟨pass,times,_⟩ := plan.build_sound start through fixed _ extra hit
    exact ⟨extra,plan.permute through List.perm_append_comm pass,times⟩
  · rintro ⟨extra,pass,times⟩
    exact plan.build_complete start through fixed extra _ (.inl (Nat.le_refl _))
      (plan.permute through List.perm_append_comm pass) times

theorem canComplete_earlier (fixed : Timeline Nat (Cue E C I)) {a b : Nat}
    (le : a ≤ b) (ok : plan.canComplete b through fixed) :
    plan.canComplete a through fixed := by
  obtain ⟨xs,pass,times⟩ := (plan.canComplete_iff b through fixed).mp ok
  exact (plan.canComplete_iff a through fixed).mpr
    ⟨xs,pass,fun x mem => Nat.le_trans le (times x mem)⟩

/-- Check whether at most `budget` additions suffice. Reject budgets below the
disjoint-rule bound and stop increasing the search depth at the total unmet count. -/
def canCompleteWithin (budget : Nat) (fixed : Timeline Nat (Cue E C I)) :=
  if plan.unmetCount fixed ≤ budget then plan.canComplete start through fixed
  else plan.completionLowerBound start fixed ≤ budget && plan.canFill start through fixed budget

theorem canCompleteWithin_saturated (budget : Nat) (fixed : Timeline Nat (Cue E C I))
    (enough : plan.unmetCount fixed ≤ budget) :
    plan.canCompleteWithin start through budget fixed = plan.canComplete start through fixed :=
  ite_eq_left enough

private theorem canCompleteWithin_eq (budget : Nat) (fixed : Timeline Nat (Cue E C I)) :
    plan.canCompleteWithin start through budget fixed =
      plan.canFill start through fixed (min budget (plan.unmetCount fixed)) := by
  by_cases enough : plan.unmetCount fixed ≤ budget
  · rw [plan.canCompleteWithin_saturated start through budget fixed enough, Nat.min_eq_right enough]
    rfl
  rw [canCompleteWithin, ite_eq_right enough, Nat.min_eq_left (by omega)]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨And.right, fun ok => ⟨?_,ok⟩⟩
  obtain ⟨extra,hit⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨pass,times,len⟩ := plan.build_sound start through fixed budget extra hit
  exact Nat.le_trans (plan.completionLowerBound_le start through fixed extra
    (plan.permute through List.perm_append_comm pass) times) len

theorem canCompleteWithin_iff (budget : Nat) (fixed : Timeline Nat (Cue E C I)) :
    plan.canCompleteWithin start through budget fixed ↔
      ∃ extra : Timeline Nat (Cue E C I), plan.accepts through (fixed ++ extra) ∧
        (∀ x ∈ extra, start ≤ x.atTime) ∧ extra.length ≤ budget := by
  rw [canCompleteWithin_eq]
  constructor
  · intro feasible
    obtain ⟨extra,hit⟩ := Option.isSome_iff_exists.mp feasible
    obtain ⟨pass,times,len⟩ := plan.build_sound start through fixed _ extra hit
    exact ⟨extra,plan.permute through List.perm_append_comm pass,times,
      Nat.le_trans len (Nat.min_le_left _ _)⟩
  · rintro ⟨extra,pass,times,len⟩
    apply plan.build_complete start through fixed extra _ _
      (plan.permute through List.perm_append_comm pass) times
    change plan.unmetCount fixed ≤ _ ∨ _
    omega

theorem canCompleteWithin_mono (fixed : Timeline Nat (Cue E C I)) {a b m n : Nat}
    (earlier : a ≤ b) (more : m ≤ n) (ok : plan.canCompleteWithin b through m fixed) :
    plan.canCompleteWithin a through n fixed := by
  obtain ⟨xs,pass,times,len⟩ := (plan.canCompleteWithin_iff b through m fixed).mp ok
  exact (plan.canCompleteWithin_iff a through n fixed).mpr
    ⟨xs,pass,fun x mem => Nat.le_trans earlier (times x mem),Nat.le_trans len more⟩

/-- Return the shortest additions in time order, counting only new outputs against
the budget. Stop before searching if the lower bound already exceeds the budget. -/
def completionWithin? (budget : Nat) (fixed : Timeline Nat (Cue E C I)) :=
  let cap := min budget (plan.unmetCount fixed)
  if plan.canCompleteWithin start through budget fixed then
    (plan.buildTrace start through fixed (plan.minimumAtMost start through fixed cap)).map
      (fun extra => extra.mergeSort Timed.noLater)
  else none

theorem completionWithin?_eq (budget : Nat) (fixed : Timeline Nat (Cue E C I)) :
    plan.completionWithin? start through budget fixed =
      (plan.completion? start through fixed).filter (fun xs => xs.length ≤ budget) := by
  let cap := min budget (plan.unmetCount fixed)
  have spec := plan.completion_spec start through fixed
  unfold completionWithin?
  dsimp only
  split
  · rename_i ok
    obtain ⟨xs,pass,times,len⟩ := (plan.canCompleteWithin_iff start through budget fixed).mp ok
    rw [canCompleteWithin_eq] at ok
    have bound := plan.build_complete start through fixed xs (plan.unmetCount fixed)
      (.inl (Nat.le_refl _)) (plan.permute through List.perm_append_comm pass) times
    have a := plan.minimumAtMost_spec start through fixed cap ok
    have b := plan.minimumAtMost_spec start through fixed _ bound
    have same := Nat.le_antisymm (a.2 _ b.1) (b.2 _ a.1)
    rw [show plan.minimumAtMost start through fixed (min budget (plan.unmetCount fixed)) = _ from same]
    change plan.completion? start through fixed = _
    cases hit : plan.completion? start through fixed with
    | none => rfl
    | some ys =>
      have le := Nat.le_trans (plan.completion_shortest start through fixed ys xs hit pass times) len
      simp [Option.filter_some,le]
  · rename_i fail
    cases hit : plan.completion? start through fixed with
    | none => rfl
    | some xs =>
      rw [hit] at spec
      have after := fun x hx => (spec.2.1 x hx).1
      have large : ¬ xs.length ≤ budget := by
        intro le
        exact fail ((plan.canCompleteWithin_iff start through budget fixed).mpr
          ⟨xs,spec.1,after,le⟩)
      simp [Option.filter_some,large]

theorem completionWithin?_isSome (budget : Nat) (fixed : Timeline Nat (Cue E C I)) :
    (plan.completionWithin? start through budget fixed).isSome ↔
      plan.canCompleteWithin start through budget fixed := by
  rw [completionWithin?_eq,canCompleteWithin_iff]
  have spec := plan.completion_spec start through fixed
  cases hit : plan.completion? start through fixed <;> rw [hit] at spec
  · exact ⟨by simp,fun ⟨xs,pass,times,_⟩ => (spec xs times pass).elim⟩
  · rename_i xs
    simp only [Option.filter_some,Option.isSome_ite]
    constructor
    · intro ok
      exact ⟨xs,spec.1,fun x hx => (spec.2.1 x hx).1,by simpa using ok⟩
    · rintro ⟨ys,pass,times,len⟩
      have le := Nat.le_trans (plan.completion_shortest start through fixed xs ys hit pass times) len
      simp [le]

theorem completionWithin?_saturated (budget : Nat) (fixed : Timeline Nat (Cue E C I))
    (enough : plan.unmetCount fixed ≤ budget) :
    plan.completionWithin? start through budget fixed = plan.completion? start through fixed := by
  rw [completionWithin?_eq]
  have spec := plan.completion_spec start through fixed
  cases hit : plan.completion? start through fixed with
  | none => rfl
  | some xs =>
    rw [hit] at spec
    have le := Nat.le_trans spec.2.2.2 enough
    simp [Option.filter_some,le]

end Gamelib.CuePlan
