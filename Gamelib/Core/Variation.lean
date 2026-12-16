import Gamelib.Core.Probability
import Gamelib.Core.Foundation

namespace Gamelib.Distribution
variable {A : Type}

theorem expectation_add (d : Distribution A) (f g : A → Rat) :
    d.expectation (fun a => f a + g a) = d.expectation f + d.expectation g := by
  unfold expectation
  dsimp only
  rw [Rat.div_def,Rat.div_def,Rat.div_def,← Rat.add_mul]
  congr 1
  generalize d.entries = xs
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [Rat.add_mul]
    grind

theorem probability_compl (d : Distribution A) (event : A → Bool) :
    d.probability (fun a => !event a) + d.probability event = 1 := by
  rw [probability,probability,← expectation_add]
  have eq : (fun a => (if (!event a) then (1 : Rat) else 0) + (if event a then 1 else 0)) =
      fun _ => (1 : Rat) + 0 := by
    funext a
    cases event a <;> simp [Rat.add_zero,Rat.zero_add]
  rw [eq,expectation_add_const,expectation_zero,Rat.add_zero]

variable [DecidableEq A]

private def terms (xs : List A) (f : A → Rat) (x : A) :=
  (xs.map fun a => f a * (if x == a then (1 : Rat) else 0)).sum

private theorem terms_eq (xs : List A) (nd : xs.Nodup) (f : A → Rat) (x : A) :
    terms xs f x = if x ∈ xs then f x else 0 := by
  induction xs with
  | nil => simp [terms]
  | cons a xs ih =>
    rw [List.nodup_cons] at nd
    change f a * (if x == a then (1 : Rat) else 0) + terms xs f x = _
    rw [ih nd.2]
    by_cases h : x = a
    · simp [h,nd.1,Rat.add_zero]
    · simp [h,Rat.zero_add]

/-- Evaluate a score over any duplicate-free list covering the table.
Outcomes that only occur in another version of the table contribute zero. -/
theorem expectation_on (d : Distribution A) (xs : List A) (nd : xs.Nodup)
    (covers : ∀ a ∈ d.entries.map Prod.fst, a ∈ xs) (f : A → Rat) :
    d.expectation f = (xs.map fun a => f a * d.probability (· == a)).sum := by
  have same (x : A) (mem : x ∈ d.entries.map Prod.fst) : terms xs f x = f x := by
    rw [terms_eq xs nd,ite_eq_left (covers x mem)]
  rw [show d.expectation f = d.expectation (terms xs f) from
    Rat.le_antisymm (d.expectation_mono fun x h => by rw [same x h]; exact Rat.le_refl)
      (d.expectation_mono fun x h => by rw [same x h]; exact Rat.le_refl)]
  clear same nd covers
  induction xs with
  | nil => exact d.expectation_zero
  | cons a xs ih =>
    change d.expectation (fun x => f a * (if x == a then (1 : Rat) else 0) + terms xs f x) = _
    rw [expectation_add,expectation_mul_const,ih]
    rfl

variable (before after : Distribution A)

/-- Outcomes that became more likely, in the new table's first occurrence order. -/
def increases : List A :=
  (after.rates.filter fun x => before.probability (· == x.1) < x.2).map Prod.fst

theorem mem_increases_iff (a : A) :
    a ∈ before.increases after ↔ before.probability (· == a) < after.probability (· == a) := by
  constructor
  · intro h
    obtain ⟨⟨x,p⟩,row,rfl⟩ := List.mem_map.mp h
    obtain ⟨hit,lt⟩ := List.mem_filter.mp row
    rw [(after.mem_rates_iff x p).mp hit |>.2]
    exact of_decide_eq_true lt
  · intro lt
    have pos : 0 < after.probability (· == a) := by
      have := (before.probability_bounds (· == a)).1
      grind
    exact List.mem_map.mpr ⟨(a,_),List.mem_filter.mpr
      ⟨(after.mem_rates_iff a _).mpr ⟨pos,rfl⟩,decide_eq_true lt⟩,rfl⟩

theorem increases_nodup : (before.increases after).Nodup :=
  List.Nodup.sublist (List.filter_sublist.map Prod.fst) after.rates_nodup

/-- Largest change in probability over all sets of outcomes. -/
def totalVariation : Rat :=
  let gain := before.increases after
  after.probability gain.contains - before.probability gain.contains

private theorem step_bound (x y t : Rat) (lo : 0 ≤ t) (hi : t ≤ 1) :
    t * y - t * x ≤ (if x < y then (1 : Rat) else 0) * y -
      (if x < y then (1 : Rat) else 0) * x := by
  by_cases h : x < y
  · have le := Rat.mul_le_mul_of_nonneg_right hi (show 0 ≤ y - x by grind)
    rw [Rat.sub_eq_add_neg,Rat.mul_add,Rat.mul_neg,Rat.one_mul] at le
    simpa [h,Rat.sub_eq_add_neg] using le
  · have le := Rat.mul_le_mul_of_nonneg_left (Rat.not_lt.mp h) lo
    simp [h]
    grind

/-- Any score between zero and one gains at most the total variation in expectation. -/
theorem expectation_gain_le (f : A → Rat) (bounded : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    after.expectation f - before.expectation f ≤ before.totalVariation after := by
  let keys := (before.entries.map Prod.fst ++ after.entries.map Prod.fst).eraseDups
  have nd : keys.Nodup := eraseDups_nodup _
  have old : ∀ a ∈ before.entries.map Prod.fst, a ∈ keys := by simp [keys]; grind
  have new : ∀ a ∈ after.entries.map Prod.fst, a ∈ keys := by simp [keys]; grind
  unfold totalVariation probability
  dsimp only
  rw [after.expectation_on keys nd new,before.expectation_on keys nd old,
    after.expectation_on keys nd new,before.expectation_on keys nd old]
  clear old new nd
  induction keys with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,List.contains_iff_mem,mem_increases_iff] at ih ⊢
    have h := step_bound (before.probability (· == a)) (after.probability (· == a))
      (f a) (bounded a).1 (bounded a).2
    grind

theorem probability_gain_le (event : A → Bool) :
    after.probability event - before.probability event ≤ before.totalVariation after := by
  apply expectation_gain_le
  intro a
  split <;> decide

theorem expectation_loss_le (f : A → Rat) (bounded : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    before.expectation f - after.expectation f ≤ before.totalVariation after := by
  have h := before.expectation_gain_le after (fun a => 1 + (-1) * f a) (by
    intro a
    have := bounded a
    grind)
  rw [expectation_add_const,expectation_add_const,expectation_mul_const,expectation_mul_const] at h
  grind

theorem probability_loss_le (event : A → Bool) :
    before.probability event - after.probability event ≤ before.totalVariation after := by
  apply expectation_loss_le
  intro a
  split <;> decide

theorem totalVariation_symm : before.totalVariation after = after.totalVariation before :=
  Rat.le_antisymm (after.probability_loss_le before (before.increases after).contains)
    (before.probability_loss_le after (after.increases before).contains)

theorem totalVariation_bounds : 0 ≤ before.totalVariation after ∧ before.totalVariation after ≤ 1 := by
  constructor
  · have h := before.expectation_gain_le after (fun _ => 0) (by intro; decide)
    rw [expectation_zero,expectation_zero] at h
    grind
  · have lo := (before.probability_bounds (before.increases after).contains).1
    have hi := (after.probability_bounds (before.increases after).contains).2
    unfold totalVariation
    grind

/-- The distance meets a tolerance exactly when every event does. -/
theorem totalVariation_le_iff (limit : Rat) :
    before.totalVariation after ≤ limit ↔
      ∀ event : A → Bool, after.probability event - before.probability event ≤ limit ∧
        before.probability event - after.probability event ≤ limit := by
  exact ⟨fun h e => ⟨Rat.le_trans (before.probability_gain_le after e) h,
    Rat.le_trans (before.probability_loss_le after e) h⟩,
    fun h => (h (before.increases after).contains).1⟩

theorem totalVariation_eq_zero_iff : before.totalVariation after = 0 ↔
    ∀ event : A → Bool, before.probability event = after.probability event := by
  constructor
  · intro h e
    have := (before.totalVariation_le_iff after 0).mp (by rw [h]; exact Rat.le_refl) e
    grind
  · intro h
    unfold totalVariation
    dsimp only
    rw [h]
    grind

/-- Distance one means no pair of valid tickets can yield the same outcome. -/
theorem totalVariation_eq_one_iff : before.totalVariation after = 1 ↔
    ∀ t u a, before.draw? t = some a → after.draw? u ≠ some a := by
  let e := (before.increases after).contains
  have bounds := before.totalVariation_bounds after
  constructor
  · intro h t u a old new
    change after.probability e - before.probability e = 1 at h
    have := (after.probability_bounds e).2
    have := (before.probability_bounds e).1
    have := after.probability_compl e
    by_cases hit : e a
    · have pos := (before.probability_pos_iff_draw e).mpr ⟨t,by simp [old,hit]⟩
      grind
    · have pos := (after.probability_pos_iff_draw (fun x => !e x)).mpr ⟨u,by simp [new,hit]⟩
      grind
  · intro disjoint
    let seen (a : A) := decide (0 < after.probability (· == a))
    have reachable (a : A) : seen a ↔ ∃ u, after.draw? u = some a := by
      simp [seen,probability_pos_iff_draw,Option.any_eq_true]
    have zero : ¬ 0 < before.probability seen := by
      rw [probability_pos_iff_draw]
      rintro ⟨t,ok⟩
      obtain ⟨a,old,hit⟩ := (Option.any_eq_true _ _).mp ok
      obtain ⟨u,new⟩ := (reachable a).mp hit
      exact disjoint t u a old new
    have full : ¬ 0 < after.probability (fun a => !seen a) := by
      rw [probability_pos_iff_draw]
      rintro ⟨u,ok⟩
      obtain ⟨a,new,miss⟩ := (Option.any_eq_true _ _).mp ok
      have hit := (reachable a).mpr ⟨u,new⟩
      simp [hit] at miss
    have := after.probability_compl seen
    have := before.probability_gain_le after seen
    grind

theorem totalVariation_triangle (next : Distribution A) :
    before.totalVariation next ≤ before.totalVariation after + after.totalVariation next := by
  let event := (before.increases next).contains
  have := before.probability_gain_le after event
  have := after.probability_gain_le next event
  change next.probability event - before.probability event ≤ _
  grind

variable {B : Type} [DecidableEq B]

/-- Grouping rewards by the same rule cannot increase the distance. -/
theorem totalVariation_map (group : A → B) :
    (before.map group).totalVariation (after.map group) ≤ before.totalVariation after := by
  let event := ((before.map group).increases (after.map group)).contains
  change (after.map group).probability event - (before.map group).probability event ≤ _
  rw [probability,probability,expectation_map,expectation_map]
  exact before.probability_gain_le after (fun a => event (group a))

/-- Applying the same random follow-up to both tables cannot increase the distance. -/
theorem totalVariation_bind (step : A → Distribution B) :
    (before.bind step).totalVariation (after.bind step) ≤ before.totalVariation after := by
  let event := ((before.bind step).increases (after.bind step)).contains
  change (after.bind step).probability event - (before.bind step).probability event ≤ _
  rw [probability_bind,probability_bind]
  exact before.expectation_gain_le after _ (fun a => (step a).probability_bounds event)

/-- When both stages change, charge each branch's distance at its original
probability. Changes to an unreachable branch add no cost to this term. -/
theorem totalVariation_bind_le (oldStep newStep : A → Distribution B) :
    (before.bind oldStep).totalVariation (after.bind newStep) ≤
      before.totalVariation after +
      before.expectation (fun a => (oldStep a).totalVariation (newStep a)) := by
  let e := ((before.bind oldStep).increases (after.bind newStep)).contains
  have outer := before.expectation_gain_le after (fun a => (newStep a).probability e)
    (fun a => (newStep a).probability_bounds e)
  have inner := before.expectation_mono (f := fun a => (newStep a).probability e)
    (g := fun a => (oldStep a).probability e + (oldStep a).totalVariation (newStep a)) (by
      intro a _
      have := (oldStep a).probability_gain_le (newStep a) e
      grind)
  rw [expectation_add] at inner
  change (after.bind newStep).probability e - (before.bind oldStep).probability e ≤ _
  rw [probability_bind,probability_bind]
  grind

/-- If every old draw still replays, only the extra tickets can shift the law. -/
theorem totalVariation_le_of_replay (safe : before.firstReplayFailure after = none) :
    before.totalVariation after ≤
      1 - ((before.entries.map Prod.snd).sum : Rat) / (after.entries.map Prod.snd).sum := by
  let gain := (before.increases after).contains
  let loss := fun a => !gain a
  let m : Rat := (before.entries.map Prod.snd).sum
  let n : Rat := (after.entries.map Prod.snd).sum
  have pos : 0 < n := Rat.natCast_pos.mpr after.positive
  have le : m ≤ n := Rat.natCast_le_natCast.mpr (before.total_le_of_replay after safe)
  have mass : before.probability loss * m ≤ after.probability loss * n := by
    unfold m n
    rw [probability_eq_tickets,probability_eq_tickets,
      Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr before.positive)),
      Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.natCast_le_natCast]
    exact before.matchingTickets_le_of_replay loss after safe
  have upper := Rat.mul_le_mul_of_nonneg_right (before.probability_bounds loss).2
    (show 0 ≤ n - m by grind)
  rw [Rat.one_mul,Rat.sub_eq_add_neg,Rat.mul_add,Rat.mul_neg] at upper
  have old : before.probability loss + before.probability gain = 1 := before.probability_compl _
  have new : after.probability loss + after.probability gain = 1 := after.probability_compl _
  change after.probability gain - before.probability gain ≤ 1 - m / n
  have h : m / n ≤ 1 + after.probability loss - before.probability loss := by
    apply Rat.not_lt.mp
    rw [Rat.lt_div_iff pos,Rat.sub_eq_add_neg,Rat.add_mul,Rat.add_mul,Rat.neg_mul,Rat.one_mul]
    grind
  grind

theorem totalVariation_eq_zero_of_no_change (same : before.firstTicketChange after = none) :
    before.totalVariation after = 0 := by
  have safe := before.replay_of_no_change after same
  have eq := before.total_eq_of_no_change after same
  have bound := before.totalVariation_le_of_replay after safe
  rw [eq,Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr after.positive))] at bound
  have := before.totalVariation_bounds after
  grind

end Gamelib.Distribution
