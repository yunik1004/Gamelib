import Gamelib.Core.Foundation.Sum
import Gamelib.Presentation.Captions.Basic
import Gamelib.Presentation.Wrapping
import Gamelib.Core.Threshold.Basic
import Gamelib.Time.Capacity.Overload

namespace Gamelib.Caption

/-- A panel stacks simultaneous captions. The caller supplies the layout metric,
legal lines and minimum exposure time for each text. -/
structure Panel (C T : Type) where
  limit : Nat
  tokens : C → List T
  measure : List T → Nat
  allowed : List T → Bool := fun _ => true
  ticks : C → Nat := fun _ => 0

namespace Panel
variable {C T : Type} (p : Panel C T) (rows : List (Caption C))

def accepts (width : Nat) (line : List T) := p.allowed line && p.measure line ≤ width

def render (width : Nat) (r : Caption C) :=
  LineWrap.wrap (p.accepts width) (p.tokens r.content)

/-- Keep the original row with its layout so a crowded interval identifies all contributors. -/
structure Entry (C T : Type) where
  row : Caption C
  lines : Option (List (List T))
  deriving Repr

def schedule (width : Nat) : List (Booking Unit (Entry C T)) :=
  rows.map fun r => ⟨(),⟨r,p.render width r⟩,r.slot⟩

def capacity : Capacity (Entry C T) :=
  ⟨p.limit,fun e => (e.lines.getD []).length⟩

def tooBrief := rows.filter fun r => r.slot.stop - r.slot.start < p.ticks r.content

/-- Dropping deficits keeps every short row in input order, including duplicates. -/
theorem readingShortfalls_rows :
    (readingShortfalls p.ticks rows).map Prod.fst = p.tooBrief rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have pos : 0 < p.ticks r.content - (r.slot.stop - r.slot.start) ↔
        r.slot.stop - r.slot.start < p.ticks r.content := by omega
    by_cases h : r.slot.stop - r.slot.start < p.ticks r.content <;>
      simp [readingShortfalls,tooBrief,pos,h] at ih ⊢ <;> exact ih

def unwrappable (width : Nat) := rows.filter fun r => (p.render width r).isNone

/-- Unwrappable rows contribute zero lines. Check them separately with unwrappable. -/
def crowded (width : Nat) := p.capacity.overloadWindows () (p.schedule rows width)

def check (width : Nat) : Bool :=
  let bs := p.schedule rows width
  (p.tooBrief rows).isEmpty && bs.all (fun b => b.task.lines.isSome) &&
    (p.capacity.overloads () bs).isEmpty

def demand (layout : Caption C → List (List T)) (t : Nat) :=
  sumBy (fun r => (layout r).length) (rows.filter fun r => r.slot.active t)

/-- Some choice of line breaks respects the panel limit at every tick. -/
def Fits (width : Nat) : Prop :=
  (∀ r ∈ rows, p.ticks r.content ≤ r.slot.stop - r.slot.start) ∧
  ∃ layout, (∀ r ∈ rows, LineWrap.Valid (p.accepts width) (p.tokens r.content) (layout r)) ∧
    ∀ t, demand rows layout t ≤ p.limit

/-- Removing rows preserves reading time, wrapping and the line limit. -/
theorem Fits.sublist {p : Panel C T} {xs ys : List (Caption C)} {width : Nat}
    (ok : p.Fits ys width) (sub : xs.Sublist ys) : p.Fits xs width := by
  obtain ⟨time,layout,wrap,load⟩ := ok
  refine ⟨fun r m => time r (sub.subset m),layout,fun r m => wrap r (sub.subset m),fun t => ?_⟩
  apply Nat.le_trans _ (load t)
  have sums {as bs : List Nat} (s : as.Sublist bs) : as.sum ≤ bs.sum := by
    induction s with
    | slnil => exact Nat.le_refl _
    | cons _ _ ih => simp only [List.sum_cons]; omega
    | cons_cons _ _ ih => simp only [List.sum_cons]; omega
  exact sums ((sub.filter (fun r => r.slot.active t)).map (fun r => (layout r).length))

/-- The line count in the capacity profile equals the demand from active rows. -/
theorem load_eq (width t : Nat) :
    p.capacity.load (Capacity.activeAt () (p.schedule rows width) t) =
      demand rows (fun r => (p.render width r).getD []) t := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    unfold Capacity.load Capacity.activeAt schedule demand at *
    cases h : r.slot.active t <;> simp [h,capacity] at * <;> exact ih

private theorem demand_le (a b : Caption C → List (List T))
    (le : ∀ r ∈ rows, (a r).length ≤ (b r).length) (t : Nat) :
    demand rows a t ≤ demand rows b t := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp le
    specialize ih tail
    simp only [demand,sumBy_eq] at *
    cases h : r.slot.active t <;> simp [h] <;> omega

/-- The panel's own wrapping realizes the minimum line demand at each tick. -/
theorem check_render_iff (width : Nat) :
    p.check rows width ↔
    ((∀ r ∈ rows, p.ticks r.content ≤ r.slot.stop - r.slot.start) ∧
      ∀ r ∈ rows, (p.render width r).isSome) ∧
    ∀ t, demand rows (fun r => (p.render width r).getD []) t ≤ p.limit := by
  simp only [check,Bool.and_eq_true,List.isEmpty_iff,Capacity.overloads_iff,load_eq,
    tooBrief,List.filter_eq_nil_iff,decide_eq_true_eq,Nat.not_lt,List.all_eq_true]
  simp only [schedule,List.forall_mem_map,capacity]

theorem check_iff (width : Nat) : p.check rows width ↔ p.Fits rows width := by
  rw [check_render_iff,Fits]
  constructor
  · rintro ⟨⟨duration,wrapped⟩,bound⟩
    refine ⟨duration,fun r => (p.render width r).getD [],?_,bound⟩
    intro r m
    obtain ⟨ls,hit⟩ := Option.isSome_iff_exists.mp (wrapped r m)
    dsimp only
    rw [hit]
    exact (LineWrap.wrap_sound _ hit).1
  · rintro ⟨duration,layout,valid,bound⟩
    have opt (r) (m : r ∈ rows) : (p.render width r).isSome ∧
        ((p.render width r).getD []).length ≤ (layout r).length := by
      cases h : p.render width r with
      | none => exact ((LineWrap.wrap_none_iff _ _).mp h _ (valid r m)).elim
      | some ls => exact ⟨rfl,(LineWrap.wrap_sound _ h).2 _ (valid r m)⟩
    exact ⟨⟨duration,fun r m => (opt r m).1⟩,fun t =>
      Nat.le_trans (demand_le rows _ layout (fun r m => (opt r m).2) t) (bound t)⟩

instance instDecidableFits (width : Nat) : Decidable (p.Fits rows width) :=
  decidable_of_iff _ (p.check_iff rows width)

theorem Fits.mono {p : Panel C T} {rows : List (Caption C)} {a b : Nat}
    (h : p.Fits rows a) (le : a ≤ b) : p.Fits rows b := by
  obtain ⟨duration,layout,valid,bound⟩ := h
  refine ⟨duration,layout,?_,bound⟩
  intro r m
  obtain ⟨flat,each⟩ := valid r m
  refine ⟨flat,?_⟩
  intro line mem
  have ok := each line mem
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  exact ⟨ok.1,ok.2.1,Nat.le_trans ok.2.2 le⟩

/-- Search widths from zero through the inclusive screen limit. -/
def minimumWidth (screen : Nat) := Threshold.find? (p.check rows) screen

theorem minimumWidth_spec (screen : Nat) :
    match p.minimumWidth rows screen with
    | none => ∀ w, w ≤ screen → ¬ p.Fits rows w
    | some w => p.Fits rows w ∧ w ≤ screen ∧ ∀ k, p.Fits rows k → w ≤ k :=
  Threshold.find_spec (p.check rows) (p.Fits rows) (p.check_iff rows)
    (fun h le => h.mono le) screen

theorem crowded_iff (width t : Nat) (entries : List (Entry C T)) :
    (∃ w : Window, (w,entries) ∈ p.crowded rows width ∧ w.active t) ↔
      p.limit < demand rows (fun r => (p.render width r).getD []) t ∧
      entries = Capacity.activeAt () (p.schedule rows width) t := by
  rw [crowded,Capacity.overloadWindows_iff,Capacity.loadAt,load_eq]
  rfl

section Shared
variable {L E : Type} (panel : L → Panel C T)
    (track : L → Except E (List (Caption C))) (locales : List L)

inductive Shared (L E C : Type) where
  | empty
  | blocked (failures : List (L × Except E (List (Caption C))))
  | sized (width : Nat)
  deriving Repr

def FitsAll (w : Nat) : Prop :=
  ∀ l ∈ locales, ∃ rs, track l = .ok rs ∧ (panel l).Fits rs w

private def passes (w : Nat) (x : L × Except E (List (Caption C))) :=
  match x.2 with
  | .error _ => false
  | .ok rs => (panel x.1).check rs w

/-- Prepare each track once. Retain every failing locale in input order. -/
def sharedWidth (screen : Nat) : Shared L E C :=
  if locales.isEmpty then .empty else
    let samples := locales.map fun l => (l,track l)
    let failures := samples.filter fun x => !passes panel screen x
    if failures.isEmpty then
      .sized (Threshold.least (fun w => samples.all (passes panel w)) screen)
    else .blocked failures

private theorem passes_iff (w : Nat) (l : L) :
    passes panel w (l,track l) ↔ ∃ rs, track l = .ok rs ∧ (panel l).Fits rs w := by
  cases track l <;> simp [passes,check_iff]

instance instDecidableFitsAll (w : Nat) : Decidable (FitsAll panel track locales w) :=
  decidable_of_iff ((locales.all fun l => passes panel w (l,track l)) = true) (by
    simp only [FitsAll,List.all_eq_true,passes_iff])

theorem sharedWidth_spec (screen : Nat) :
    match sharedWidth panel track locales screen with
    | .empty => locales = []
    | .blocked failures =>
      failures ≠ [] ∧
      (∀ l result, (l,result) ∈ failures ↔ l ∈ locales ∧ track l = result ∧
        ∀ w, w ≤ screen → ¬ ∃ rs, track l = .ok rs ∧ (panel l).Fits rs w)
    | .sized w => locales ≠ [] ∧ FitsAll panel track locales w ∧ w ≤ screen ∧
        ∀ k, FitsAll panel track locales k → w ≤ k := by
  have mono : ∀ {a b}, FitsAll panel track locales a → a ≤ b → FitsAll panel track locales b := by
    intro a b h le l m
    obtain ⟨rs,eq,ok⟩ := h l m
    exact ⟨rs,eq,ok.mono le⟩
  unfold sharedWidth
  by_cases ne : locales.isEmpty
  · rw [ite_eq_left ne]
    exact List.isEmpty_iff.mp ne
  · rw [ite_eq_right ne]
    let samples := locales.map fun l => (l,track l)
    by_cases all : (samples.filter fun x => !passes panel screen x).isEmpty
    · rw [ite_eq_left all]
      unfold samples at all
      have fits : FitsAll panel track locales screen := by
        simp [List.filter_eq_nil_iff,passes_iff] at all
        exact all
      have bound := Threshold.least_spec
        (fun w => (locales.map fun l => (l,track l)).all (passes panel w))
        (FitsAll panel track locales) (by intro w; simp [passes_iff,FitsAll]) mono screen fits
      exact ⟨fun h => ne (List.isEmpty_iff.mpr h),bound.1,bound.2 screen fits,bound.2⟩
    · rw [ite_eq_right all]
      refine ⟨fun h => all (List.isEmpty_iff.mpr h),?_⟩
      intro l result
      simp only [List.mem_filter,List.mem_map,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i,m,rfl,rfl⟩,fail⟩
        refine ⟨m,rfl,?_⟩
        rintro w le ⟨rs,eq,ok⟩
        have pass := (passes_iff panel track screen i).mpr ⟨rs,eq,ok.mono le⟩
        simp [pass] at fail
      · rintro ⟨m,rfl,no⟩
        refine ⟨⟨l,m,rfl,rfl⟩,?_⟩
        have fail : ¬passes panel screen (l,track l) := fun h =>
          no screen (Nat.le_refl _) ((passes_iff panel track screen l).mp h)
        simp [fail]

end Shared
end Panel
end Gamelib.Caption
