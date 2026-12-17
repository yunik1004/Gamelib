import Gamelib.Core.Foundation.Types
import Gamelib.Core.Threshold.Witness
import Gamelib.Presentation.CueCompletion.Bounds
import Gamelib.Presentation.CuePool.Basic

/-! Find a shortest feasible subsequence of offered cues. -/

namespace Gamelib
variable {E C I : Type}
namespace CuePlan

variable [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I) (through : Nat) (constraint : CueConstraint E C I)

private abbrev Recording (E C I : Type) := Timeline Nat (Cue E C I)

private def ValidChoice (fixed options : Recording E C I) (budget : Nat)
    (ys : Recording E C I) :=
  ys.Sublist options ∧ ys.length ≤ budget ∧ plan.accepts through (fixed ++ ys) ∧
    constraint.test (fixed ++ ys)

-- Extra cues cannot repair invalid bindings, missed deadlines or exceeded maxima.
-- Even taking every remaining offer must suffice for each individual minimum.
private def enoughOffers (fixed options : Recording E C I) (budget : Nat) :=
  plan.rules.all (fun r =>
    let n := fixed.countP r.accepts
    r.count.first ≤ n + budget &&
      (r.count.first ≤ n || r.count.first ≤ n + options.countP r.accepts)) &&
  plan.allowed through fixed &&
  plan.completionLowerBound 0 fixed ≤ min budget options.length

private theorem enoughOffers_of_valid {fixed options ys : Recording E C I} {budget : Nat}
    (valid : plan.ValidChoice through constraint fixed options budget ys) :
    plan.enoughOffers through fixed options budget := by
  obtain ⟨sub,len,pass,_⟩ := valid
  have lower := plan.completionLowerBound_le 0 through fixed ys pass (fun _ _ => Nat.zero_le _)
  have safe := plan.allowed_of_accepts through (List.prefix_append fixed ys).sublist pass
  obtain ⟨rules,_⟩ := (plan.accepts_iff _ _).mp pass
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,safe⟩,
    decide_eq_true (Nat.le_trans lower (Nat.le_min.mpr ⟨len,sub.length_le⟩))⟩
  intro r hr
  have bounds := (r.satisfied_iff _).mp (rules r hr).2.2
  rw [List.countP_append] at bounds
  have supply := sub.countP_le (p := r.accepts)
  have used : ys.countP r.accepts ≤ budget := Nat.le_trans List.countP_le_length len
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  omega

-- A shortest extension never adds a cue that serves only fulfilled rules.
private def useful (fixed : Recording E C I) :=
  let unmet := plan.rules.filter fun r => fixed.countP r.accepts < r.count.first
  fun x => unmet.any fun r => r.accepts x

private theorem filter_valid {fixed options ys : Recording E C I} {budget : Nat}
    (valid : plan.ValidChoice through constraint fixed options budget ys) :
    plan.ValidChoice through constraint fixed (options.filter (plan.useful fixed)) budget
      (ys.filter (plan.useful fixed)) := by
  obtain ⟨sub,len,pass,fits⟩ := valid
  have smaller := (List.filter_sublist (p := plan.useful fixed) (l := ys)).append_left fixed
  obtain ⟨rules,events⟩ := (plan.accepts_iff _ _).mp pass
  refine ⟨sub.filter _,Nat.le_trans List.filter_sublist.length_le len,(plan.accepts_iff _ _).mpr
    ⟨?_,fun y hy => events y (smaller.subset hy)⟩,
    constraint.down smaller fits⟩
  intro r hr
  obtain ⟨d,assets,sat⟩ := rules r hr
  have bounds := (r.satisfied_iff _).mp sat
  refine ⟨d,assets,(r.satisfied_iff _).mpr ⟨?_,Nat.le_trans smaller.countP_le bounds.2⟩⟩
  rw [List.countP_append] at bounds ⊢
  by_cases full : r.count.first ≤ fixed.countP r.accepts
  · exact Nat.le_trans full (Nat.le_add_right ..)
  rw [List.countP_filter]
  have same (x : Timed Nat (Cue E C I)) (_ : x ∈ ys) :
      (r.accepts x && plan.useful fixed x) ↔ r.accepts x := by
    rw [Bool.and_eq_true]
    exact ⟨And.left,fun hit => ⟨hit,List.any_eq_true.mpr
      ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true (Nat.lt_of_not_ge full)⟩,hit⟩⟩⟩
  exact (List.countP_congr (p := fun x => r.accepts x && plan.useful fixed x)
    (q := r.accepts) same).symm ▸ bounds.1

private def chooseFrom (fixed : Recording E C I) (budget : Nat) (options : Recording E C I) :
    Option (Recording E C I) :=
  if constraint.test fixed then
    if plan.accepts through fixed then some []
    else if !plan.enoughOffers through fixed options budget then none
    else match options,budget with
      | x::xs,n+1 =>
        match (if plan.useful fixed x then chooseFrom (fixed ++ [x]) n xs else none) with
        | some ys => some (x::ys)
        | none => chooseFrom fixed (n+1) xs
      | [],_ => none
      | _::_,0 => none
  else none

private theorem chooseFrom_spec (fixed : Recording E C I) (budget : Nat) (options : Recording E C I) :
    match plan.chooseFrom through constraint fixed budget options with
    | none => ∀ ys, ¬ plan.ValidChoice through constraint fixed options budget ys
    | some ys => plan.ValidChoice through constraint fixed options budget ys := by
  induction options generalizing fixed budget <;> (
    rw [chooseFrom.eq_def]
    by_cases fits : constraint.test fixed
    case neg =>
      rw [ite_eq_right fits]
      intro ys valid
      exact fits (constraint.down (List.prefix_append fixed ys).sublist valid.2.2.2)
    rw [ite_eq_left fits]
    by_cases miss : plan.accepts through fixed
    case pos =>
      rw [ite_eq_left miss]
      exact ⟨List.nil_sublist _,Nat.zero_le _,by simpa using miss,
        by simpa using fits⟩
    rw [ite_eq_right miss]
    generalize eq : plan.enoughOffers through fixed _ budget = possible
    by_cases ok : possible = true
    case neg =>
      rw [ite_eq_left (by simp [ok])]
      intro ys valid
      exact ok (eq.symm.trans (plan.enoughOffers_of_valid through constraint valid))
    rw [ite_eq_right (by simp [ok])])
  · intro ys valid
    have emp := List.sublist_nil.mp valid.1
    exact miss (by simpa [emp] using valid.2.2.1)
  · rename_i x xs ih
    cases budget with
    | zero =>
      intro ys valid
      have emp := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero valid.2.1)
      exact miss (by simpa [emp] using valid.2.2.1)
    | succ n =>
      simp only
      have take := ih (fixed ++ [x]) n
      cases hit : (if plan.useful fixed x then
          plan.chooseFrom through constraint (fixed ++ [x]) n xs else none) with
      | some ys =>
        split at hit
        · rw [hit] at take
          obtain ⟨sub,len,pass,ok⟩ := take
          exact ⟨sub.cons_cons x,Nat.succ_le_succ len,by simpa using pass,by simpa using ok⟩
        · contradiction
      | none =>
        have drop := ih fixed (n+1)
        simp only
        cases eq : plan.chooseFrom through constraint fixed (n+1) xs with
        | some ys =>
          rw [eq] at drop
          exact ⟨drop.1.cons x,drop.2⟩
        | none =>
          rw [eq] at drop
          rintro ys ⟨sub,len,pass,ok⟩
          have valid : plan.ValidChoice through constraint fixed (x::xs) (n+1) ys := ⟨sub,len,pass,ok⟩
          rcases List.sublist_cons_iff.mp sub with tail | ⟨zs,rfl,tail⟩
          · exact drop ys ⟨tail,len,pass,ok⟩
          · split at hit
            · rw [hit] at take
              exact take zs ⟨tail,Nat.le_of_succ_le_succ len,by simpa using pass,by simpa using ok⟩
            · rename_i skip
              have kept := plan.filter_valid through constraint valid
              simp only [List.filter_cons,ite_eq_right skip] at kept
              exact drop _ ⟨kept.1.trans List.filter_sublist,kept.2⟩

/-- Choose a shortest subsequence of the offered outputs that completes the fixed
recording and passes the supplied check. The result retains the supplied order. -/
def chooseCuesWhere? (fixed options : Timeline Nat (Cue E C I)) :
    Option (Timeline Nat (Cue E C I)) :=
  let options := options.filter (plan.useful fixed)
  (Threshold.findWith? (fun n => plan.chooseFrom through constraint fixed n options)
    options.length).map Prod.snd

theorem chooseCuesWhere_spec (fixed options : Timeline Nat (Cue E C I)) :
    match plan.chooseCuesWhere? through constraint fixed options with
    | none => ∀ ys, ys.Sublist options → plan.accepts through (fixed ++ ys) →
        ¬ (constraint.test (fixed ++ ys))
    | some ys => ys.Sublist options ∧ plan.accepts through (fixed ++ ys) ∧
        (constraint.test (fixed ++ ys)) ∧
        ∀ zs, zs.Sublist options → plan.accepts through (fixed ++ zs) →
          (constraint.test (fixed ++ zs)) → ys.length ≤ zs.length := by
  let kept := options.filter (plan.useful fixed)
  let run := fun n => plan.chooseFrom through constraint fixed n kept
  let feasible := fun n => ∃ ys, plan.ValidChoice through constraint fixed kept n ys
  have check (n : Nat) : (run n).isSome ↔ feasible n := by
    have h := plan.chooseFrom_spec through constraint fixed n kept
    unfold run
    cases hit : plan.chooseFrom through constraint fixed n kept <;> rw [hit] at h
    · exact ⟨by simp,fun ⟨ys,ok⟩ => False.elim (h ys ok)⟩
    · exact ⟨fun _ => ⟨_,h⟩,fun _ => rfl⟩
  have mono {a b : Nat} (ok : feasible a) (le : a ≤ b) : feasible b := by
    obtain ⟨ys,sub,len,pass,fits⟩ := ok
    exact ⟨ys,sub,Nat.le_trans len le,pass,fits⟩
  have spec := Threshold.findWith_spec feasible run check mono kept.length
  unfold chooseCuesWhere?
  dsimp only
  cases hit : Threshold.findWith? run kept.length with
  | none =>
    rw [hit] at spec
    intro ys sub pass fits
    have ok := plan.filter_valid through constraint (options := options) (ys := ys)
      (budget := ys.length) ⟨sub,Nat.le_refl _,pass,fits⟩
    exact spec kept.length (Nat.le_refl _) ⟨_,ok.1,ok.1.length_le,ok.2.2⟩
  | some result =>
    obtain ⟨n,ys⟩ := result
    rw [hit] at spec
    obtain ⟨found,_,_,best⟩ := spec
    have h := plan.chooseFrom_spec through constraint fixed n kept
    unfold run at found
    rw [found] at h
    obtain ⟨sub,len,pass,fits⟩ := h
    refine ⟨sub.trans List.filter_sublist,pass,fits,?_⟩
    intro zs m ok safe
    exact Nat.le_trans len (best zs.length ⟨_,plan.filter_valid through constraint
      (ys := zs) (options := options) ⟨m,Nat.le_refl _,ok,safe⟩⟩)

/-- Check feasibility with an inclusive limit on the number of new outputs. -/
def canChooseCuesWithin (cap : Nat) (fixed options : Timeline Nat (Cue E C I)) :=
  let kept := options.filter (plan.useful fixed)
  (plan.chooseFrom through constraint fixed cap kept).isSome

theorem canChooseCuesWithin_iff (cap : Nat) (fixed options : Timeline Nat (Cue E C I)) :
    plan.canChooseCuesWithin through constraint cap fixed options ↔
      ∃ xs, xs.Sublist options ∧ plan.accepts through (fixed ++ xs) ∧
        constraint.test (fixed ++ xs) ∧ xs.length ≤ cap := by
  let kept := options.filter (plan.useful fixed)
  have h := plan.chooseFrom_spec through constraint fixed cap kept
  unfold canChooseCuesWithin
  dsimp only
  cases hit : plan.chooseFrom through constraint fixed cap kept <;> rw [hit] at h
  · refine iff_of_false (by simp) ?_
    rintro ⟨xs,sub,pass,safe,len⟩
    have v := plan.filter_valid through constraint (options := options) (ys := xs)
      (budget := cap) ⟨sub,len,pass,safe⟩
    exact h _ v
  · obtain ⟨sub,len,pass,safe⟩ := h
    exact iff_of_true rfl ⟨_,sub.trans List.filter_sublist,pass,safe,len⟩

/-- Test feasibility without minimizing the number of additions. -/
def canChooseCuesWhere (fixed options : Timeline Nat (Cue E C I)) :=
  plan.canChooseCuesWithin through constraint options.length fixed options

theorem canChooseCuesWhere_iff (fixed options : Timeline Nat (Cue E C I)) :
    plan.canChooseCuesWhere through constraint fixed options ↔
      ∃ xs, xs.Sublist options ∧ plan.accepts through (fixed ++ xs) ∧
        constraint.test (fixed ++ xs) := by
  rw [canChooseCuesWhere,canChooseCuesWithin_iff]
  exact ⟨fun ⟨xs,m,ok,safe,_⟩ => ⟨xs,m,ok,safe⟩,
    fun ⟨xs,m,ok,safe⟩ => ⟨xs,m,ok,safe,m.length_le⟩⟩

variable (pools : List (CuePool E C I))

/-- Choose a shortest subsequence of the offered outputs that completes the fixed
recording and respects every pool. The result retains the supplied order. -/
def chooseCues? (fixed options : Timeline Nat (Cue E C I)) :
    Option (Timeline Nat (Cue E C I)) :=
  plan.chooseCuesWhere? through (.pools pools) fixed options

theorem chooseCues_spec (fixed options : Timeline Nat (Cue E C I)) :
    match plan.chooseCues? through pools fixed options with
    | none => ∀ ys, ys.Sublist options → plan.accepts through (fixed ++ ys) →
        ¬ (∀ p ∈ pools, p.fits (fixed ++ ys))
    | some ys => ys.Sublist options ∧ plan.accepts through (fixed ++ ys) ∧
        (∀ p ∈ pools, p.fits (fixed ++ ys)) ∧
        ∀ zs, zs.Sublist options → plan.accepts through (fixed ++ zs) →
          (∀ p ∈ pools, p.fits (fixed ++ zs)) → ys.length ≤ zs.length := by
  have h := plan.chooseCuesWhere_spec through (.pools pools) fixed options
  unfold chooseCues?
  cases eq : plan.chooseCuesWhere? through (.pools pools) fixed options <;>
    rw [eq] at h <;> simpa [CueConstraint.pools] using h

variable {L : Type} (pool : L → CuePool E C I) (labels : List L)
  (fixed options : Timeline Nat (Cue E C I))

/-- A choice uses only offered occurrences and meets every named pool limit. -/
def FitsPools (xs : Timeline Nat (Cue E C I)) :=
  xs.Sublist options ∧ plan.accepts through (fixed ++ xs) ∧
    ∀ label ∈ labels, (pool label).fits (fixed ++ xs)

/-- Check whether any offered subsequence satisfies every labeled pool. -/
def canChooseCuesWithPools :=
  plan.canChooseCuesWhere through (.pools (labels.map pool)) fixed options

theorem canChooseCuesWithPools_iff :
    plan.canChooseCuesWithPools through pool labels fixed options ↔
      ∃ xs, plan.FitsPools through pool labels fixed options xs := by
  simp [canChooseCuesWithPools,canChooseCuesWhere_iff,CueConstraint.pools,FitsPools]

end CuePlan
end Gamelib
