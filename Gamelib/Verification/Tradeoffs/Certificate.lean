import Gamelib.Verification.Tradeoffs.Spec
import Gamelib.Core.Frontier
import Std.Data.HashMap

/-! Certify a proposed frontier from per-state lower bounds. -/

namespace Gamelib.System
variable {S A E : Type} (m : System S A E)
    (cost spend : S → A → Change S E → Nat) (actions : List A) (choices : S → List A) (goal : S → Bool)

variable [DecidableEq S] [Hashable S]

private abbrev Labels (S : Type) [DecidableEq S] [Hashable S] :=
  Std.HashMap S (List (Nat × Nat))

private def covered (labels : Labels S) (s : S) (p u : Nat) :=
  (labels.getD s []).any fun x => x.1 ≤ p && x.2 ≤ u

-- A label is a lower bound for a path to its state. Only returned plans need replay.
private def checkCoverage (labels : Labels S) (atState : S → Nat → Nat → Bool)
    (atGoal : Nat → Nat → Bool) :=
  atState m.initial 0 0 &&
  labels.toList.all fun (s,xs) => xs.all fun x =>
    atGoal x.1 x.2 ||
      (!goal s && (choices s).all fun a => (m.step s a).all fun c =>
        atState c.state (x.1 + cost s a c) (x.2 + spend s a c))

private def closedLabels (labels : Labels S) (plans : List (Tradeoff A)) :=
  m.checkCoverage cost spend choices goal labels (covered labels)
    (fun p u => plans.any fun x => x.covers p u)

private def indexedCover (idx : BudgetIndex (Tradeoff A)) (p u : Nat) :=
  (idx.lookup u).any fun x => x.price ≤ p

private theorem indexedCover_eq (xs : List (Tradeoff A)) (p u : Nat) :
    indexedCover (Tradeoff.index xs) p u = xs.any (fun x => x.covers p u) :=
  BudgetIndex.lookup_any_le Tradeoff.price Tradeoff.usage xs p u

private def caches (labels : Labels S) :=
  labels.map fun _ xs => BudgetIndex.build Prod.fst Prod.snd xs

private def cachedCover (cache : Std.HashMap S (BudgetIndex (Nat × Nat))) (s : S) (p u : Nat) :=
  cache[s]?.any fun idx => (idx.lookup u).any fun x => x.1 ≤ p

private theorem cachedCover_eq (labels : Labels S) (s : S) (p u : Nat) :
    cachedCover (caches labels) s p u = covered labels s p u := by
  rw [cachedCover,caches,Std.HashMap.getElem?_map,covered,Std.HashMap.getD_eq_getD_getElem?]
  cases labels[s]? <;> simp [BudgetIndex.lookup_any_le]

private def checkedLabels (labels : Labels S) (plans : List (Tradeoff A)) :=
  m.checkCoverage cost spend choices goal labels (cachedCover (caches labels))
    (indexedCover (Tradeoff.index plans))

private theorem checkedLabels_eq (labels : Labels S) (plans : List (Tradeoff A)) :
    m.checkedLabels cost spend choices goal labels plans =
      m.closedLabels cost spend choices goal labels plans := by
  unfold checkedLabels closedLabels
  rw [show cachedCover (caches labels) = covered labels from
    funext fun s => funext fun p => funext fun u => cachedCover_eq labels s p u]
  rw [show indexedCover (Tradeoff.index plans) = fun p u => plans.any (fun x => x.covers p u)
    from funext fun p => funext fun u => indexedCover_eq plans p u]

private theorem label_run {labels : Labels S} {plans : List (Tradeoff A)}
    (checked : m.closedLabels cost spend choices goal labels plans)
    {s t v : S} {paid used price usage : Nat} (start : covered labels s paid used)
    {path : List A} (allowed : m.Permitted choices s path)
    (run : m.pricedFrom cost s paid path = some (t,price))
    (resource : m.pricedFrom spend s used path = some (v,usage)) (yes : goal t) :
    ∃ p ∈ plans, p.price ≤ price ∧ p.usage ≤ usage := by
  obtain ⟨x,mem,le⟩ := List.any_eq_true.mp start
  simp only [Bool.and_eq_true,decide_eq_true_eq] at le
  rw [Std.HashMap.getD_eq_getD_getElem?] at mem
  cases h : labels[s]? with
  | none => simp [h] at mem
  | some xs =>
    rw [h] at mem
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 (s,xs)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h)
    have check := List.all_eq_true.mp row x mem
    rcases Bool.or_eq_true_iff.mp check with done | more
    · obtain ⟨p,mp,hp⟩ := List.any_eq_true.mp done
      have := m.priced_mono cost run
      have := m.priced_mono spend resource
      simp [Tradeoff.covers] at hp
      exact ⟨p,mp,by omega,by omega⟩
    obtain ⟨notGoal,edges⟩ := Bool.and_eq_true_iff.mp more
    cases path with
    | nil => simp [pricedFrom] at run; grind
    | cons a rest =>
      have edge := List.all_eq_true.mp edges a allowed.1
      cases hs : m.step s a with
      | none => simp [pricedFrom,hs] at run
      | some c =>
        simp [pricedFrom,hs] at run resource
        simp [hs,covered] at edge
        obtain ⟨p,u,mem,hy⟩ := edge
        exact label_run checked (List.any_eq_true.mpr ⟨(p,u),mem,by simp; omega⟩)
          (allowed.2 c hs) run resource yes

variable [DecidableEq A]

private def validPlan (p : Tradeoff A) :=
  (m.pricedFromBy cost choices m.initial 0 p.path).any (fun x => goal x.1 && x.2 == p.price) &&
  (m.pricedFrom spend m.initial 0 p.path).any (fun x => goal x.1 && x.2 == p.usage)

omit [DecidableEq S] [Hashable S] in
private theorem validPlan_sound (p : Tradeoff A) (h : m.validPlan cost spend choices goal p) :
    m.PricedBy cost choices goal p.path p.price ∧ m.PricedBy spend choices goal p.path p.usage := by
  simp only [validPlan,Bool.and_eq_true,pricedFromBy_iff,
    Option.any_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨s,n⟩,⟨allowed,run⟩,yes,eq⟩,⟨⟨t,u⟩,spent,hit,same⟩⟩ := h
  exact ⟨⟨allowed,s,by rw [run,← eq],yes⟩,allowed,t,by rw [spent,← same],hit⟩

/-- Keep incomparable candidates, replay the survivors, and check coverage
using lower bounds on (price, usage) at each state. Equal pairs keep the last
candidate. A failed check returns invalidCertificate. This never returns cutoff. -/
def certifyTradeoffsBy (labels : Std.HashMap S (List (Nat × Nat)))
    (candidates : List (Tradeoff A)) : Tradeoffs A :=
  let plans := Pareto.frontier₂ Tradeoff.price Tradeoff.usage candidates
  if plans.all (m.validPlan cost spend choices goal) &&
      m.checkedLabels cost spend choices goal labels plans then .complete plans
  else .invalidCertificate

theorem certifyTradeoffsBy_sound {labels : Std.HashMap S (List (Nat × Nat))}
    {candidates plans : List (Tradeoff A)}
    (hit : m.certifyTradeoffsBy cost spend choices goal labels candidates = .complete plans) :
    m.FrontierBySpec cost spend choices goal plans := by
  unfold certifyTradeoffsBy at hit
  dsimp only at hit
  split at hit
  · rename_i ok
    cases hit
    obtain ⟨valid,closed⟩ := Bool.and_eq_true_iff.mp ok
    rw [checkedLabels_eq] at closed
    refine ⟨fun p h => m.validPlan_sound cost spend choices goal p (List.all_eq_true.mp valid p h),
      ?_,by rw [Pareto.frontier₂_eq]; exact Pareto.pairwise _ _⟩
    rintro path price usage ⟨allowed,t,run,yes⟩ ⟨_,v,res,_⟩
    exact m.label_run cost spend choices goal closed (Bool.and_eq_true_iff.mp closed).1
      allowed run res yes
  · contradiction

/-- Certify candidates with the same available actions at every state. -/
def certifyTradeoffs (labels : Std.HashMap S (List (Nat × Nat)))
    (candidates : List (Tradeoff A)) : Tradeoffs A :=
  m.certifyTradeoffsBy cost spend (fun _ => actions) goal labels candidates

theorem certifyTradeoffs_sound {labels : Std.HashMap S (List (Nat × Nat))}
    {candidates plans : List (Tradeoff A)}
    (hit : m.certifyTradeoffs cost spend actions goal labels candidates = .complete plans) :
    m.FrontierSpec cost spend actions goal plans :=
  (m.frontierBySpec_fixed cost spend actions goal plans).mp
    (m.certifyTradeoffsBy_sound cost spend (fun _ => actions) goal hit)

end Gamelib.System
