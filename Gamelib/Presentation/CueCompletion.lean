import Gamelib.Core.Grouping
import Gamelib.Core.Threshold
import Gamelib.Presentation.Feedback

namespace Gamelib.CueRule

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]

/-- Can both rules count a single output at or after the given tick?
Counts and catalog validity are separate checks. -/
def sharesAfter (r s : CueRule E C I) (start : Nat) :=
  r.trigger.event == s.trigger.event && r.channel == s.channel &&
    r.variants.any s.variants.contains &&
    max start (max (r.trigger.atTime+r.delay.first) (s.trigger.atTime+s.delay.first)) ≤
      min (r.trigger.atTime+r.delay.last) (s.trigger.atTime+s.delay.last)

theorem sharesAfter_iff (r s : CueRule E C I) (start : Nat) :
    r.sharesAfter s start ↔ ∃ x : Timed Nat (Cue E C I),
      start ≤ x.atTime ∧ r.accepts x ∧ s.accepts x := by
  simp only [sharesAfter, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.contains_iff_mem,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨event,channel⟩,v,vr,vs⟩,bound⟩
    let t := max start (max (r.trigger.atTime+r.delay.first) (s.trigger.atTime+s.delay.first))
    refine ⟨⟨t,r.trigger.event,r.channel,v⟩,Nat.le_max_left _ _,?_,?_⟩ <;>
      simp [accepts,Interval.contains,vr,vs,event,channel,t] <;> omega
  · rintro ⟨x,after,left,right⟩
    simp [accepts,Interval.contains] at left right
    obtain ⟨⟨⟨⟨er,cr⟩,vr⟩,_⟩,_,_⟩ := left
    obtain ⟨⟨⟨⟨es,cs⟩,vs⟩,_⟩,_,_⟩ := right
    exact ⟨⟨⟨er.symm.trans es,cr.symm.trans cs⟩,x.event.asset,vr,vs⟩,by omega⟩

end Gamelib.CueRule

namespace Gamelib.CuePlan

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

private abbrev Output (E C I : Type) := Timed Nat (Cue E C I)

-- A rule's acceptance can change only at its opening or just after its deadline.
private def changes (start : Nat) :=
  start :: plan.rules.flatMap fun r =>
    [r.trigger.atTime + r.delay.first, r.trigger.atTime + r.delay.last + 1]

private theorem sameBetween (base : Nat) (x : Output E C I) (t : Nat)
    (same : ∀ n ∈ plan.changes base, n ≤ x.atTime ↔ n ≤ t)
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
  let times := (plan.changes start).filter fun t =>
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
  let times := (plan.changes start).filter (· ≤ x.atTime)
  have initial : start ∈ times := by simp [times,changes,after]
  let t := times.max (List.ne_nil_of_mem initial)
  have bound (k) (m : k ∈ plan.changes start) (le : k ≤ x.atTime) : k ≤ t :=
    List.le_max_of_mem (List.mem_filter.mpr ⟨m,decide_eq_true le⟩)
  have first : start ≤ t := List.le_max_of_mem initial
  have sub := List.mem_filter.mp (List.max_mem (l := times) (List.ne_nil_of_mem initial))
  have last : t ≤ x.atTime := of_decide_eq_true sub.2
  have same := plan.sameBetween start x t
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

/-- A partial recording must already respect deadlines, bindings and upper counts.
Missing outputs can still be supplied later. -/
def allowed (trace : Timeline Nat (Cue E C I)) :=
  plan.rules.all (fun r => r.trigger.atTime + r.delay.last ≤ through &&
    r.variants.all (fun v => (plan.catalog.issue v r.channel).isNone) &&
    trace.countP r.accepts ≤ r.count.last) &&
    trace.all (fun c => c.atTime ≤ through && plan.rules.any (fun r => r.accepts c))

theorem allowed_iff (trace : Timeline Nat (Cue E C I)) :
    plan.allowed through trace ↔
      (∀ r ∈ plan.rules, r.trigger.atTime + r.delay.last ≤ through ∧
        (∀ v ∈ r.variants, plan.catalog.issue v r.channel = none) ∧
        trace.countP r.accepts ≤ r.count.last) ∧
      ∀ x ∈ trace, x.atTime ≤ through ∧ ∃ r ∈ plan.rules, r.accepts x := by
  simp [allowed,List.any_eq_true,and_assoc]

theorem allowed_of_accepts {xs ys : Timeline Nat (Cue E C I)} (sub : xs.Sublist ys)
    (pass : plan.accepts through ys) : plan.allowed through xs := by
  obtain ⟨rules,events⟩ := (plan.accepts_iff _ _).mp pass
  apply (plan.allowed_iff _ _).mpr
  refine ⟨?_,fun x hx => events x (sub.subset hx)⟩
  intro r hr
  obtain ⟨d,assets,sat⟩ := rules r hr
  exact ⟨d,assets,Nat.le_trans sub.countP_le ((r.satisfied_iff _).mp sat).2⟩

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

-- Keep unmet rules that cannot count the same future output. Later rules
-- are considered first, so a broad cap with no deficit never displaces a need.
private def pack (trace : Timeline Nat (Cue E C I)) : List (CueRule E C I) → List (CueRule E C I)
  | [] => []
  | r::rs =>
    let kept := pack trace rs
    if short trace r && !kept.any (fun s => r.sharesAfter s start) then r::kept else kept

private theorem pack_spec (trace : Timeline Nat (Cue E C I)) (rs : List (CueRule E C I)) :
    (pack start trace rs).Sublist rs ∧
    (pack start trace rs).Pairwise (fun r s => ¬r.sharesAfter s start) := by
  induction rs with
  | nil => simp [pack]
  | cons r rs ih =>
    rw [pack]
    split
    · rename_i kept
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at kept
      exact ⟨ih.1.cons_cons _, List.pairwise_cons.mpr ⟨fun s mem => by
        simpa using kept.2 s mem,ih.2⟩⟩
    · exact ⟨ih.1.cons _,ih.2⟩

private theorem disjoint_count (rs : List (CueRule E C I))
    (apart : rs.Pairwise fun r s => ¬r.sharesAfter s start)
    (extra : Timeline Nat (Cue E C I)) (times : ∀ x ∈ extra, start ≤ x.atTime) :
    (rs.map fun r => extra.countP r.accepts).sum ≤ extra.length := by
  induction rs generalizing extra with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp apart
    let rest := extra.filter fun x => !r.accepts x
    have same : (rs.map fun s => extra.countP s.accepts) =
        (rs.map fun s => rest.countP s.accepts) := by
      apply List.map_congr_left
      intro s mem
      unfold rest
      rw [List.countP_filter]
      apply List.countP_congr
      intro x hx
      simp only [Bool.and_eq_true,Bool.not_eq_true']
      exact ⟨fun hit => ⟨hit,Bool.eq_false_iff.mpr fun both =>
        head s mem ((r.sharesAfter_iff s start).mpr ⟨x,times x hx,both,hit⟩)⟩,And.left⟩
    have partition : extra.countP r.accepts + rest.length = extra.length := by
      unfold rest
      clear times same rest
      induction extra with
      | nil => rfl
      | cons x xs ih =>
        cases h : r.accepts x <;> simp [h] <;> omega
    have bound := ih tail rest (fun x hx => times x (List.mem_filter.mp hx).1)
    rw [List.map_cons,List.sum_cons,same]
    omega

/-- A lower bound on the number of new outputs. Overlapping rules can make
the bound depend on declaration order. -/
def completionLowerBound (fixed : Timeline Nat (Cue E C I)) :=
  deficit (pack start fixed plan.rules) fixed

theorem completionLowerBound_le (fixed extra : Timeline Nat (Cue E C I))
    (pass : plan.accepts through (fixed ++ extra)) (times : ∀ x ∈ extra, start ≤ x.atTime) :
    plan.completionLowerBound start fixed ≤ extra.length := by
  obtain ⟨sub,apart⟩ := pack_spec start fixed plan.rules
  apply Nat.le_trans _ (disjoint_count start _ apart extra times)
  unfold completionLowerBound
  generalize pack start fixed plan.rules = rs at *
  clear apart
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    have mem := sub.subset (List.mem_cons_self (a := r) (l := rs))
    have low := ((r.satisfied_iff _).mp (((plan.accepts_iff _ _).mp pass).1 r mem).2.2).1
    rw [List.countP_append] at low
    apply Nat.add_le_add _ (ih (((List.Sublist.refl rs).cons r).trans sub))
    exact Nat.sub_le_iff_le_add.mpr (Nat.le_trans low (Nat.le_of_eq (Nat.add_comm _ _)))

private def minimumSize (fixed : Timeline Nat (Cue E C I)) :=
  let low := plan.completionLowerBound start fixed
  low + Threshold.least (fun n => plan.canFill start through fixed (low+n))
    (deficit plan.rules fixed - low)

private theorem minimumSize_le (fixed extra : Timeline Nat (Cue E C I))
    (pass : plan.accepts through (fixed ++ extra)) (times : ∀ y ∈ extra, start ≤ y.atTime) :
    plan.canFill start through fixed (plan.minimumSize start through fixed) ∧
      plan.minimumSize start through fixed ≤ extra.length ∧
      plan.minimumSize start through fixed ≤ deficit plan.rules fixed := by
  have ok := plan.permute through List.perm_append_comm pass
  have bound := plan.build_complete start through fixed extra _ (.inl (Nat.le_refl _)) ok times
  let low := plan.completionLowerBound start fixed
  let high := deficit plan.rules fixed
  let test := fun n => plan.canFill start through fixed (low+n)
  have lower : low ≤ extra.length := plan.completionLowerBound_le start through fixed extra pass times
  have le : low ≤ high := by
    obtain ⟨ys,hit⟩ := Option.isSome_iff_exists.mp bound
    obtain ⟨valid,after,size⟩ := plan.build_sound start through fixed _ ys hit
    exact Nat.le_trans (plan.completionLowerBound_le start through fixed ys
      (plan.permute through List.perm_append_comm valid) after) size
  have upper : test (high-low) := by
    unfold test
    rw [Nat.add_sub_of_le le]
    exact bound
  have goal : test (extra.length-low) := by
    unfold test
    rw [Nat.add_sub_of_le lower]
    exact plan.build_complete start through fixed extra _ (.inr (Nat.le_refl _)) ok times
  have h := Threshold.least_spec test (fun n => test n = true) (fun _ => Iff.rfl)
    (fun passed larger => plan.canFill_mono start through fixed passed
      (Nat.add_le_add_left larger low)) _ upper
  refine ⟨h.1,?_,?_⟩
  · exact Nat.le_trans (Nat.add_le_add_left (h.2 _ goal) low) (Nat.le_of_eq (Nat.add_sub_of_le lower))
  · exact Nat.le_trans (Nat.add_le_add_left (h.2 _ upper) low) (Nat.le_of_eq (Nat.add_sub_of_le le))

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

/-- Check whether at most `budget` additional outputs suffice. Fixed entries are free. -/
def canCompleteWithin (budget : Nat) (fixed : Timeline Nat (Cue E C I)) :=
  plan.canFill start through fixed budget

theorem canCompleteWithin_iff (budget : Nat) (fixed : Timeline Nat (Cue E C I)) :
    plan.canCompleteWithin start through budget fixed ↔
      ∃ extra : Timeline Nat (Cue E C I), plan.accepts through (fixed ++ extra) ∧
        (∀ x ∈ extra, start ≤ x.atTime) ∧ extra.length ≤ budget := by
  constructor
  · intro feasible
    obtain ⟨extra,hit⟩ := Option.isSome_iff_exists.mp feasible
    obtain ⟨pass,times,len⟩ := plan.build_sound start through fixed budget extra hit
    exact ⟨extra,plan.permute through List.perm_append_comm pass,times,len⟩
  · rintro ⟨extra,pass,times,len⟩
    exact plan.build_complete start through fixed extra budget (.inr len)
      (plan.permute through List.perm_append_comm pass) times

theorem canCompleteWithin_mono (fixed : Timeline Nat (Cue E C I)) {a b m n : Nat}
    (earlier : a ≤ b) (more : m ≤ n) (ok : plan.canCompleteWithin b through m fixed) :
    plan.canCompleteWithin a through n fixed := by
  obtain ⟨xs,pass,times,len⟩ := (plan.canCompleteWithin_iff b through m fixed).mp ok
  exact (plan.canCompleteWithin_iff a through n fixed).mpr
    ⟨xs,pass,fun x mem => Nat.le_trans earlier (times x mem),Nat.le_trans len more⟩

inductive CompletionTiming (E C I : Type) where
  | complete
  | impossible
  | latest (tick : Nat) (additions : Timeline Nat (Cue E C I))
  deriving Repr, DecidableEq

-- Each interval ends just before a rule opens or just as a rule closes.
private def ends :=
  (distinctFirst ((plan.changes (through+1)).map (· - 1))).filter (fun n => start ≤ n && n ≤ through)

private theorem delayToEnd (budget : Nat) (fixed : Timeline Nat (Cue E C I)) (k : Nat)
    (lo : start ≤ k) (hi : k ≤ through) (ok : plan.canCompleteWithin k through budget fixed) :
    ∃ t ∈ plan.ends start through, k ≤ t ∧ plan.canCompleteWithin t through budget fixed := by
  let ts := (plan.ends start through).filter (k ≤ ·)
  have horizon : through ∈ ts := by simp [ts,ends,distinctFirst_eq,changes,hi,Nat.le_trans lo hi]
  let t := ts.min (List.ne_nil_of_mem horizon)
  obtain ⟨mem,kt⟩ := List.mem_filter.mp (List.min_mem (l := ts) (List.ne_nil_of_mem horizon))
  have ht : t ≤ through := List.min_le_of_mem horizon
  have bound (n : Nat) (m : n ∈ plan.changes (through+1)) (later : k < n) : t < n := by
    by_cases h : n ≤ through
    · have mn : n-1 ∈ ts := by
        apply List.mem_filter.mpr
        refine ⟨List.mem_filter.mpr ⟨?_,?_⟩,?_⟩
        · rw [distinctFirst_eq]
          exact List.mem_eraseDups.mpr (List.mem_map_of_mem m)
        all_goals simp only [Bool.and_eq_true,decide_eq_true_eq]; omega
      exact Nat.lt_of_le_of_lt (List.min_le_of_mem mn) (by omega)
    omega
  let shift := fun x : Output E C I => {x with atTime := max x.atTime t}
  obtain ⟨xs,pass,times,len⟩ := (plan.canCompleteWithin_iff k through budget fixed).mp ok
  have same (r : CueRule E C I) (hr : r ∈ plan.rules) (x : Output E C I) (hx : x ∈ xs) :
      r.accepts (shift x) ↔ r.accepts x := by
    apply Bool.eq_iff_iff.mp
    apply plan.sameBetween (through+1) x (max x.atTime t) _ r hr
    intro n mn
    have := times x hx
    have := bound n mn
    omega
  refine ⟨t,mem,of_decide_eq_true kt,(plan.canCompleteWithin_iff _ _ _ _).mpr
    ⟨xs.map shift,?_,?_,by simpa using len⟩⟩
  · obtain ⟨rules,events⟩ := (plan.accepts_iff _ _).mp pass
    apply (plan.accepts_iff _ _).mpr
    constructor
    · intro r hr
      obtain ⟨d,v,c⟩ := rules r hr
      refine ⟨d,v,?_⟩
      simpa only [CueRule.satisfied,List.countP_append,List.countP_map,
        List.countP_congr (p := r.accepts ∘ shift) (same r hr)] using c
    · intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact events y (List.mem_append_left _ h)
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      obtain ⟨le,r,hr,hit⟩ := events x (List.mem_append_right _ hx)
      exact ⟨Nat.max_le.mpr ⟨le,ht⟩,r,hr,(same r hr x hx).mpr hit⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    exact Nat.le_max_right ..

/-- Delay the first new output within the count budget, then minimize the number of additions. -/
def latestCompletionWithin (budget : Nat) (fixed : Timeline Nat (Cue E C I)) : CompletionTiming E C I :=
  if plan.accepts through fixed then .complete else
    match Threshold.greatestAmong? (fun n => plan.canCompleteWithin n through budget fixed)
        (plan.ends start through) with
    | none => .impossible
    | some n =>
      match plan.completion? n through fixed with
      | none => .impossible
      | some xs => .latest n xs

theorem latestCompletionWithin_spec (budget : Nat) (fixed : Timeline Nat (Cue E C I)) :
    match plan.latestCompletionWithin start through budget fixed with
    | .complete => plan.accepts through fixed
    | .impossible => ¬ plan.canCompleteWithin start through budget fixed
    | .latest t xs => ¬ plan.accepts through fixed ∧ start ≤ t ∧ t ≤ through ∧
        plan.completion? t through fixed = some xs ∧ plan.accepts through (fixed ++ xs) ∧
        xs.length ≤ budget ∧
        (∃ x tail, xs = x :: tail ∧ x.atTime = t) ∧
        (∀ k, plan.canCompleteWithin k through budget fixed ↔ k ≤ t) ∧
        (∀ other : Timeline Nat (Cue E C I), plan.accepts through (fixed ++ other) →
          (∀ x ∈ other, t ≤ x.atTime) → xs.length ≤ other.length) := by
  unfold latestCompletionWithin
  by_cases missing : plan.accepts through fixed
  · rw [ite_eq_left missing]
    exact missing
  rw [ite_eq_right missing]
  have bound (k : Nat) (ok : plan.canCompleteWithin k through budget fixed) : k ≤ through := by
    obtain ⟨xs,pass,times,_⟩ := (plan.canCompleteWithin_iff k through budget fixed).mp ok
    cases xs with
    | nil => exact False.elim (missing (by simpa using pass))
    | cons x tail =>
      exact Nat.le_trans (times x (by simp))
        (((plan.accepts_iff through _).mp pass).2 x (List.mem_append_right _ (by simp))).1
  have h := Threshold.greatestAmong_spec (fun n => plan.canCompleteWithin n through budget fixed)
    (fun n => plan.canCompleteWithin n through budget fixed = true) (fun _ => Iff.rfl)
    (plan.ends start through)
    (fun _ _ ok le => plan.canCompleteWithin_mono through fixed le (Nat.le_refl _) ok)
  cases eq : Threshold.greatestAmong? _ _ with
  | none =>
    rw [eq] at h
    intro ok
    obtain ⟨t,mem,_,pass⟩ := plan.delayToEnd start through budget fixed start
      (Nat.le_refl _) (bound _ ok) ok
    exact h t mem pass
  | some n =>
    rw [eq] at h
    obtain ⟨mem,ok,last⟩ := h
    have lo : start ≤ n := by
      have h := (List.mem_filter.mp mem).2
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.1
    have upper (k : Nat) (pass : plan.canCompleteWithin k through budget fixed) : k ≤ n := by
      by_cases early : k ≤ start
      · omega
      obtain ⟨t,m,le,hit⟩ :=
        plan.delayToEnd start through budget fixed k (by omega) (bound _ pass) pass
      exact Nat.le_trans le (last t m hit)
    have spec := plan.completion_spec n through fixed
    simp only
    cases hit : plan.completion? n through fixed with
    | none =>
      rw [hit] at spec
      obtain ⟨xs,pass,times,_⟩ := (plan.canCompleteWithin_iff _ _ _ _).mp ok
      exact False.elim (spec xs times pass)
    | some xs =>
      rw [hit] at spec
      obtain ⟨pass,times,sorted,_⟩ := spec
      obtain ⟨ys,valid,after,size⟩ := (plan.canCompleteWithin_iff _ _ _ _).mp ok
      have fits := Nat.le_trans (plan.completion_shortest _ _ _ _ ys hit valid after) size
      refine ⟨missing,lo,bound _ ok,hit,pass,fits,?_,
        fun k => ⟨upper k,fun le => plan.canCompleteWithin_mono through fixed le (Nat.le_refl _) ok⟩,
        fun other => plan.completion_shortest _ _ _ _ other hit⟩
      cases xs with
      | nil => exact False.elim (missing (by simpa using pass))
      | cons x tail =>
        refine ⟨x,tail,rfl,Nat.le_antisymm (upper _ ?_) (times x (by simp)).1⟩
        apply (plan.canCompleteWithin_iff _ _ _ _).mpr
        refine ⟨x :: tail,pass,?_,fits⟩
        intro y mem
        rcases List.mem_cons.mp mem with rfl | hy
        · exact Nat.le_refl _
        · exact (List.pairwise_cons.mp sorted).1 y hy

/-- Delay the first new output as long as possible, then minimize the number of additions. -/
def latestCompletion (fixed : Timeline Nat (Cue E C I)) : CompletionTiming E C I :=
  plan.latestCompletionWithin start through (deficit plan.rules fixed) fixed

theorem latestCompletion_spec (fixed : Timeline Nat (Cue E C I)) :
    match plan.latestCompletion start through fixed with
    | .complete => plan.accepts through fixed
    | .impossible => ¬ plan.canComplete start through fixed
    | .latest t xs => ¬ plan.accepts through fixed ∧ start ≤ t ∧ t ≤ through ∧
        plan.completion? t through fixed = some xs ∧ plan.accepts through (fixed ++ xs) ∧
        (∃ x tail, xs = x :: tail ∧ x.atTime = t) ∧
        (∀ k, plan.canComplete k through fixed ↔ k ≤ t) ∧
        (∀ other : Timeline Nat (Cue E C I), plan.accepts through (fixed ++ other) →
          (∀ x ∈ other, t ≤ x.atTime) → xs.length ≤ other.length) := by
  have h := plan.latestCompletionWithin_spec start through (deficit plan.rules fixed) fixed
  unfold latestCompletion
  cases hit : plan.latestCompletionWithin _ _ _ _ <;> rw [hit] at h
  · exact h
  · exact h
  · obtain ⟨missing,lo,hi,found,pass,_,first,last,shortest⟩ := h
    exact ⟨missing,lo,hi,found,pass,first,last,shortest⟩

private theorem timing_flat (fixed : Timeline Nat (Cue E C I)) (a b k : Nat)
    (ak : a ≤ k) (kb : k ≤ b)
    (eq : plan.latestCompletionWithin start through a fixed =
      plan.latestCompletionWithin start through b fixed) :
    plan.latestCompletionWithin start through k fixed =
      plan.latestCompletionWithin start through a fixed := by
  have ha := plan.latestCompletionWithin_spec start through a fixed
  have hb := plan.latestCompletionWithin_spec start through b fixed
  have hk := plan.latestCompletionWithin_spec start through k fixed
  rw [← eq] at hb
  cases left : plan.latestCompletionWithin start through a fixed <;> rw [left] at ha hb
  · simp only [latestCompletionWithin,ite_eq_left ha]
  · have no : ¬ plan.canCompleteWithin start through k fixed :=
      fun ok => hb (plan.canCompleteWithin_mono through fixed (Nat.le_refl _) kb ok)
    cases mid : plan.latestCompletionWithin start through k fixed <;> rw [mid] at hk
    · exact False.elim (no ((plan.canCompleteWithin_iff _ _ _ _).mpr
        ⟨[],by simpa using hk,by simp,by simp⟩))
    · obtain ⟨_,lo,_,_,_,_,_,last,_⟩ := hk
      exact False.elim (no ((last start).mpr lo))
  · rename_i t xs
    obtain ⟨missing,lo,_,hit,_,_,_,first,_⟩ := ha
    obtain ⟨_,_,_,_,_,_,_,last,_⟩ := hb
    have feasible := plan.canCompleteWithin_mono through fixed (Nat.le_refl _) ak
      ((first t).mpr (Nat.le_refl _))
    cases mid : plan.latestCompletionWithin start through k fixed <;> rw [mid] at hk
    · exact False.elim (missing hk)
    · exact False.elim (hk (plan.canCompleteWithin_mono through fixed lo (Nat.le_refl _) feasible))
    · rename_i u ys
      obtain ⟨_,_,_,found,_,_,_,middle,_⟩ := hk
      have tu := (middle t).mp feasible
      have ut := (last u).mp (plan.canCompleteWithin_mono through fixed (Nat.le_refl _) kb
        ((middle u).mpr (Nat.le_refl _)))
      cases Nat.le_antisymm tu ut
      rw [hit] at found
      cases found
      rfl

/-- Report budget zero and each increase that changes the latest feasible schedule.
The total unmet count bounds the useful budget. -/
def completionCurve (fixed : Timeline Nat (Cue E C I)) :=
  Threshold.changePoints (fun n => plan.latestCompletionWithin start through n fixed)
    (deficit plan.rules fixed)

theorem completionCurve_spec (fixed : Timeline Nat (Cue E C I)) :
    (plan.completionCurve start through fixed).Pairwise (fun x y => x.1 < y.1) ∧
    ∀ n v, (n,v) ∈ plan.completionCurve start through fixed ↔
      n ≤ (plan.rules.map fun r => r.count.first - fixed.countP r.accepts).sum ∧
      v = plan.latestCompletionWithin start through n fixed ∧
      (n = 0 ∨ plan.latestCompletionWithin start through (n-1) fixed ≠
        plan.latestCompletionWithin start through n fixed) :=
  Threshold.changePoints_spec _ (plan.timing_flat start through fixed) _

/-- Once the budget covers all unmet counts, extra capacity cannot change the result. -/
theorem latestCompletionWithin_saturated (budget : Nat) (fixed : Timeline Nat (Cue E C I))
    (enough : (plan.rules.map fun r => r.count.first - fixed.countP r.accepts).sum ≤ budget) :
    plan.latestCompletionWithin start through budget fixed =
      plan.latestCompletion start through fixed := by
  have same : (fun k => plan.canCompleteWithin k through budget fixed) =
      (fun k => plan.canCompleteWithin k through (deficit plan.rules fixed) fixed) := by
    funext k
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro ok
      obtain ⟨xs,pass,times,_⟩ := (plan.canCompleteWithin_iff _ _ _ _).mp ok
      exact (plan.canComplete_iff _ _ _).mpr ⟨xs,pass,times⟩
    · exact plan.canCompleteWithin_mono through fixed (Nat.le_refl _) enough
  unfold latestCompletion latestCompletionWithin
  rw [same]

end Gamelib.CuePlan
