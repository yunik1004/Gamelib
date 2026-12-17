import Gamelib.Core.SublistCost
import Gamelib.Presentation.Captions.Playback
import Gamelib.Presentation.CaptionPanel

namespace Gamelib.Caption
open VoicePool

variable {T C A : Type} (ds : List (Voice T × Nat)) (start : Voice T → Nat)
  (required : Voice T → Bool) (lead linger : Nat)

private def fits (rows : List (Caption C)) :=
  (auditDurations rows ds start (fun _ => false) lead linger).outside.isEmpty

private def covers (rows : List (Caption C)) :=
  (auditDurations rows ds start required 0 0).gaps.isEmpty

private theorem covers_iff (rows : List (Caption C)) :
    covers ds start required rows ↔
      ∀ v n, (v,n) ∈ ds → required v → ∀ t, start v ≤ t → t < start v + n →
        ∃ c ∈ rows, c.booking = v.index ∧ c.slot.active t := by
  exact gaps_empty_iff rows ds start required 0 0

private theorem fits_iff (rows : List (Caption C)) :
    fits ds start lead linger rows ↔ ∀ c ∈ rows, ∃ p ∈ ds,
      p.1.index = c.booking ∧ 0 < p.2 ∧ start p.1 ≤ c.slot.start + lead ∧
      c.slot.stop ≤ start p.1 + p.2 + linger := by
  simp [fits,auditDurations,List.filter_eq_nil_iff,and_assoc]

variable (rows : List (Caption C)) (add : A → List (Caption C))

private theorem covers_up (xs ys : List A) (sub : xs.Sublist ys)
    (ok : covers ds start required (rows ++ xs.flatMap add)) :
    covers ds start required (rows ++ ys.flatMap add) := by
  rw [covers_iff] at ok ⊢
  intro v n mem req t lo hi
  obtain ⟨c,m,h⟩ := ok v n mem req t lo hi
  refine ⟨c,?_,h⟩
  simp only [List.mem_append,List.mem_flatMap] at m ⊢
  rcases m with m | ⟨a,ma,mc⟩
  · exact .inl m
  · exact .inr ⟨a,sub.subset ma,mc⟩

private theorem audit_add_iff (xs : List A) :
    (auditDurations (rows ++ xs.flatMap add) ds start required lead linger).ok ↔
    fits ds start lead linger rows ∧
    (∀ a ∈ xs, fits ds start lead linger (add a)) ∧
    covers ds start required (rows ++ xs.flatMap add) := by
  change (covers ds start required _ && fits ds start lead linger _) = true ↔ _
  simp only [Bool.and_eq_true,fits_iff,List.mem_append,List.mem_flatMap]
  constructor
  · rintro ⟨covered,valid⟩
    exact ⟨fun c m => valid c (.inl m),
      fun a m c mc => valid c (.inr ⟨a,m,mc⟩),covered⟩
  · rintro ⟨base,extra,covered⟩
    refine ⟨covered,?_⟩
    rintro c (m | ⟨a,ma,mc⟩)
    · exact base c m
    · exact extra a ma c mc

variable (cost : A → Nat) (catalog : List A) (budget : Nat)

/-- Keep the current captions and buy whole bundles of extra rows. Reject a
bundle if any row falls outside the playback margins. -/
def completeDurations? : Option (List A) :=
  if fits ds start lead linger rows then
    let valid := catalog.filter fun a => fits ds start lead linger (add a)
    SublistCost.cheapestUpward? cost valid
      (fun xs => covers ds start required (rows ++ xs.flatMap add)) budget
      (covers_up ds start required rows add)
  else none

theorem completeDurations_spec :
    let works := fun xs : List A =>
      (auditDurations (rows ++ xs.flatMap add) ds start required lead linger).ok
    match completeDurations? ds start required lead linger rows add cost catalog budget with
    | none => ∀ xs, xs.Sublist catalog → works xs → budget < (xs.map cost).sum
    | some xs => xs.Sublist catalog ∧ works xs ∧ (xs.map cost).sum ≤ budget ∧
        ∀ ys, ys.Sublist catalog → works ys → (xs.map cost).sum ≤ (ys.map cost).sum := by
  let allowed := fun a => fits ds start lead linger (add a)
  let test := fun xs : List A => covers ds start required (rows ++ xs.flatMap add)
  have reduce (xs : List A) (sub : xs.Sublist catalog)
      (ok : (auditDurations (rows ++ xs.flatMap add) ds start required lead linger).ok) :
      xs.Sublist (catalog.filter allowed) ∧ test xs := by
    obtain ⟨_,valid,covered⟩ := (audit_add_iff ds start required lead linger rows add xs).mp ok
    have keep := sub.filter allowed
    rw [List.filter_eq_self.mpr valid] at keep
    exact ⟨keep,covered⟩
  simp only [completeDurations?,SublistCost.cheapestUpward_eq]
  by_cases base : fits ds start lead linger rows
  · rw [ite_eq_left base]
    have h := SublistCost.cheapest_spec cost (catalog.filter allowed) test budget
    cases e : SublistCost.cheapest? cost (catalog.filter allowed) test budget <;> rw [e] at h
    · intro xs sub ok
      obtain ⟨keep,covered⟩ := reduce xs sub ok
      exact h xs keep covered
    · rename_i xs
      obtain ⟨sub,covered,within,least⟩ := h
      refine ⟨sub.trans List.filter_sublist,?_,within,?_⟩
      · apply (audit_add_iff ds start required lead linger rows add xs).mpr
        exact ⟨base,fun _ m => (List.mem_filter.mp (sub.subset m)).2,covered⟩
      · intro ys s ok
        obtain ⟨keep,pass⟩ := reduce ys s ok
        exact least ys keep pass
  · rw [ite_eq_right base]
    intro xs _ ok
    exact absurd ((audit_add_iff ds start required lead linger rows add xs).mp ok).1 base

section Playback
variable {I : Type} [DecidableEq I] (pool : VoicePool T) (bus : I)
  (bookings : List (Booking I T))

/-- Choose a least-cost set of additions after voice allocation and interruption. -/
def completePlayback? (need : Voice T → Bool) (early late : Nat)
    (base : List (Caption C)) (bundle : A → List (Caption C)) (price : A → Nat)
    (choices : List A) (cap : Nat) :=
  completeDurations? (pool.durations bus bookings) (·.slot.start) need early late
    base bundle price choices cap

theorem completePlayback_spec (required : Voice T → Bool) (lead linger : Nat)
    (rows : List (Caption C)) (add : A → List (Caption C)) (cost : A → Nat)
    (catalog : List A) (budget : Nat) :
    let works := fun xs : List A =>
      Aligned (rows ++ xs.flatMap add) pool bus bookings required lead linger
    match completePlayback? pool bus bookings required lead linger rows add cost catalog budget with
    | none => ∀ xs, xs.Sublist catalog → works xs → budget < (xs.map cost).sum
    | some xs => xs.Sublist catalog ∧ works xs ∧ (xs.map cost).sum ≤ budget ∧
        ∀ ys, ys.Sublist catalog → works ys → (xs.map cost).sum ≤ (ys.map cost).sum := by
  simpa only [completePlayback?,← audit_iff,audit] using
    completeDurations_spec (pool.durations bus bookings) (·.slot.start) required lead linger
      rows add cost catalog budget

variable {U : Type}

private theorem rows_sublist (xs ys : List A) (sub : xs.Sublist ys) :
    (rows ++ xs.flatMap add).Sublist (rows ++ ys.flatMap add) := by
  apply List.Sublist.append_left
  induction sub with
  | slnil => exact List.Sublist.refl _
  | cons a _ ih =>
    rw [List.flatMap_cons]
    exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact ih.append_left _

/-- Combine playback coverage with a check that remains true when rows are removed. -/
def completeWith? (need : Voice T → Bool) (early late : Nat)
    (check : List (Caption C) → Bool)
    (down : ∀ xs ys : List (Caption C), xs.Sublist ys → check ys → check xs)
    (base : List (Caption C)) (bundle : A → List (Caption C))
    (price : A → Nat) (choices : List A) (cap : Nat) :=
  let trace := pool.durations bus bookings
  let valid := choices.filter fun a => check (bundle a)
  SublistCost.cheapestBetween? price valid
    (fun xs => covers trace (·.slot.start) need (base ++ xs.flatMap bundle))
    (fun xs =>
      let rs := base ++ xs.flatMap bundle
      fits trace (·.slot.start) early late rs && check rs)
    cap (covers_up trace _ need base bundle) (by
      intro xs ys sub ok
      have keep := rows_sublist base bundle xs ys sub
      simp only [Bool.and_eq_true,fits_iff] at ok ⊢
      exact ⟨fun c m => ok.1 c (keep.subset m),down _ _ keep ok.2⟩)

theorem completeWith_spec (required : Voice T → Bool) (lead linger : Nat)
    (check : List (Caption C) → Bool)
    (down : ∀ xs ys : List (Caption C), xs.Sublist ys → check ys → check xs)
    (rows : List (Caption C)) (add : A → List (Caption C))
    (cost : A → Nat) (catalog : List A) (budget : Nat) :
    let works := fun xs : List A =>
      let rs := rows ++ xs.flatMap add
      Aligned rs pool bus bookings required lead linger ∧ check rs
    match completeWith? pool bus bookings required lead linger check down rows add cost catalog budget with
    | none => ∀ xs, xs.Sublist catalog → works xs → budget < (xs.map cost).sum
    | some xs => xs.Sublist catalog ∧ works xs ∧ (xs.map cost).sum ≤ budget ∧
        ∀ ys, ys.Sublist catalog → works ys → (xs.map cost).sum ≤ (ys.map cost).sum := by
  let trace := pool.durations bus bookings
  let test := fun xs : List A =>
    let rs := rows ++ xs.flatMap add
    covers trace (·.slot.start) required rs &&
      (fits trace (·.slot.start) lead linger rs && check rs)
  have iff (xs : List A) :
      test xs ↔ Aligned (rows ++ xs.flatMap add) pool bus bookings required lead linger ∧
        check (rows ++ xs.flatMap add) := by
    simp only [test,Bool.and_eq_true,← audit_iff,audit,Report.ok,and_assoc]
    rfl
  simp only [completeWith?,SublistCost.cheapestBetween_eq,← iff]
  let allowed := fun a => check (add a)
  have keep (xs : List A) (sub : xs.Sublist catalog) (pass : test xs) :
      xs.Sublist (catalog.filter allowed) := by
    have valid : ∀ a ∈ xs, allowed a := by
      intro a m
      have part := rows_sublist rows add [a] xs (List.singleton_sublist.mpr m)
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at part
      exact down _ _ ((List.sublist_append_right _ _).trans part) ((iff xs).mp pass).2
    have selected := sub.filter allowed
    rw [List.filter_eq_self.mpr valid] at selected
    exact selected
  have h := SublistCost.cheapest_spec cost (catalog.filter allowed) test budget
  cases e : SublistCost.cheapest? cost (catalog.filter allowed) test budget <;> rw [e] at h
  · exact fun xs sub pass => h xs (keep xs sub pass) pass
  · exact ⟨h.1.trans List.filter_sublist,h.2.1,h.2.2.1,
      fun ys sub pass => h.2.2.2 ys (keep ys sub pass) pass⟩

private def checkPanels (screens : List (Panel C U × Nat)) (rs : List (Caption C)) :=
  screens.all fun (p,w) => p.check rs w

private theorem checkPanels_down (screens : List (Panel C U × Nat))
    (xs ys : List (Caption C)) (sub : xs.Sublist ys) (ok : checkPanels screens ys) :
    checkPanels screens xs := by
  simp only [checkPanels,List.all_eq_true,Prod.forall,Panel.check_iff] at ok ⊢
  exact fun p w mem => (ok p w mem).sublist sub

/-- Choose one set of additions that covers playback and fits every supplied
panel at its own width. Each panel uses the same caption slots. -/
def completePanels? (need : Voice T → Bool) (early late : Nat)
    (screens : List (Panel C U × Nat)) (base : List (Caption C))
    (bundle : A → List (Caption C)) (price : A → Nat) (choices : List A) (cap : Nat) :=
  completeWith? pool bus bookings need early late (checkPanels screens)
    (checkPanels_down screens) base bundle price choices cap

theorem completePanels_spec (required : Voice T → Bool) (lead linger : Nat)
    (screens : List (Panel C U × Nat)) (rows : List (Caption C)) (add : A → List (Caption C))
    (cost : A → Nat) (catalog : List A) (budget : Nat) :
    let works := fun xs : List A =>
      let rs := rows ++ xs.flatMap add
      Aligned rs pool bus bookings required lead linger ∧
        ∀ p w, (p,w) ∈ screens → p.Fits rs w
    match completePanels? pool bus bookings required lead linger screens rows add cost catalog budget with
    | none => ∀ xs, xs.Sublist catalog → works xs → budget < (xs.map cost).sum
    | some xs => xs.Sublist catalog ∧ works xs ∧ (xs.map cost).sum ≤ budget ∧
        ∀ ys, ys.Sublist catalog → works ys → (xs.map cost).sum ≤ (ys.map cost).sum := by
  simpa only [completePanels?,checkPanels,List.all_eq_true,Prod.forall,Panel.check_iff] using
    completeWith_spec pool bus bookings required lead linger (checkPanels screens)
      (checkPanels_down screens) rows add cost catalog budget

end Playback
end Gamelib.Caption
