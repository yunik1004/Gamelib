import Gamelib.Core.Threshold.Witness
import Gamelib.Presentation.CaptionSchedule.Retime

namespace Gamelib.Caption.Panel

variable {C T : Type} (p : Panel C T) (lead linger : Nat)

section Locales

variable {L E : Type} (panel : L → Panel C T)
    (track : L → Except E (List (Caption C))) (locales : List L)

inductive TimedTracks (L E C : Type) where
  | empty
  | blocked (failures : List (L × Except E (List (Caption C))))
  | sized (width : Nat) (tracks : List (L × List (Caption C)))
  deriving Repr

private def adjust (w : Nat) (x : L × Except E (List (Caption C))) :=
  match x.2 with
  | .error _ => none
  | .ok rows => (panel x.1).retime lead linger w rows

def CanShare (w : Nat) :=
  ∀ l ∈ locales, ∃ rows, track l = .ok rows ∧ (panel l).CanRetime lead linger rows w

private theorem adjust_iff (w : Nat) (l : L) :
    (adjust lead linger panel w (l,track l)).isSome ↔
      ∃ rows, track l = .ok rows ∧ (panel l).CanRetime lead linger rows w := by
  cases track l <;> simp [adjust,retime_iff]

instance instDecidableCanShare (w : Nat) :
    Decidable (CanShare lead linger panel track locales w) :=
  decidable_of_iff ((locales.all fun l => (adjust lead linger panel w (l,track l)).isSome) = true)
    (by simp only [CanShare,List.all_eq_true,adjust_iff])

private def atWidth (samples : List (L × Except E (List (Caption C)))) (w : Nat) :=
  samples.mapM fun x => (adjust lead linger panel w x).map (x.1,·)

private theorem atWidth_eq (samples : List (L × Except E (List (Caption C)))) (w : Nat) :
    atWidth lead linger panel samples w =
      if samples.all fun x => (adjust lead linger panel w x).isSome then
        some (samples.map fun x => (x.1,(adjust lead linger panel w x).getD []))
      else none := by
  unfold atWidth
  induction samples with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons,List.map_cons,List.all_cons,ih]
    cases adjust lead linger panel w x <;>
      cases xs.all (fun y => (adjust lead linger panel w y).isSome) <;> rfl

/-- Translate once per locale occurrence. Keep all failures at the screen limit,
then reuse the passing tracks during binary search. Preserve locale order and duplicates. -/
def sharedRetime (screen : Nat) : TimedTracks L E C :=
  if locales.isEmpty then .empty else
    let samples := locales.map fun l => (l,track l)
    let checked := samples.map fun x => (x,adjust lead linger panel screen x)
    let failures := (checked.filter fun x => !x.2.isSome).map Prod.fst
    if failures.isEmpty then
      let upper := checked.map fun x => (x.1.1,x.2.getD [])
      let best := Threshold.leastWith (atWidth lead linger panel samples) screen upper
      .sized best.1 best.2
    else .blocked failures

private theorem sharedRetime_eq (screen : Nat) :
    sharedRetime lead linger panel track locales screen =
      if locales.isEmpty then .empty else
        let samples := locales.map fun l => (l,track l)
        let failures := samples.filter fun x => !(adjust lead linger panel screen x).isSome
        if failures.isEmpty then
          let w := Threshold.least (fun k =>
            samples.all fun x => (adjust lead linger panel k x).isSome) screen
          .sized w (samples.map fun x => (x.1,(adjust lead linger panel w x).getD []))
        else .blocked failures := by
  unfold sharedRetime
  simp only [List.filter_map,List.map_map,Function.comp_def]
  split
  · rfl
  let samples := locales.map fun l => (l,track l)
  let test := fun k => samples.all fun x => (adjust lead linger panel k x).isSome
  let output := fun k => samples.map fun x => (x.1,(adjust lead linger panel k x).getD [])
  let run := atWidth lead linger panel samples
  have runs (k) : run k = if test k then some (output k) else none :=
    atWidth_eq lead linger panel samples k
  have tests : (fun k => (run k).isSome) = test := by
    funext k
    rw [runs]
    cases test k <;> rfl
  split
  · rename_i all
    have ok : test screen := by
      simp [test,samples,List.filter_eq_nil_iff] at all ⊢
      exact fun l m => Option.isSome_iff_ne_none.mpr (all l m)
    have best := Threshold.leastWith_eq run screen (output screen) (by rw [runs,ite_eq_left ok])
    dsimp only at best
    rw [tests,runs] at best
    split at best
    · simp only [Option.map_some,Option.some.injEq] at best
      simp only [output,samples,List.map_map,Function.comp_def] at best
      rw [best]
    · contradiction
  · rfl

theorem sharedRetime_spec (screen : Nat) :
    match sharedRetime lead linger panel track locales screen with
    | .empty => locales = []
    | .blocked failures =>
      failures ≠ [] ∧ ∀ l result, (l,result) ∈ failures ↔ l ∈ locales ∧ track l = result ∧
        ∀ w, w ≤ screen → ¬ ∃ rows, track l = .ok rows ∧ (panel l).CanRetime lead linger rows w
    | .sized w tracks =>
      locales ≠ [] ∧ tracks.map Prod.fst = locales ∧ w ≤ screen ∧
      CanShare lead linger panel track locales w ∧
      (∀ k, CanShare lead linger panel track locales k → w ≤ k) ∧
      ∀ l out, (l,out) ∈ tracks → ∃ rows, track l = .ok rows ∧
        Retimed lead linger rows out ∧ (panel l).Fits out w := by
  let samples := locales.map fun l => (l,track l)
  let passes := fun k => samples.all fun x => (adjust lead linger panel k x).isSome
  have iff (k) : passes k ↔ CanShare lead linger panel track locales k := by
    simp [passes,samples,adjust_iff,CanShare]
  have mono : ∀ {a b}, CanShare lead linger panel track locales a → a ≤ b →
      CanShare lead linger panel track locales b := by
    intro a b ok le l m
    obtain ⟨rows,h,fit⟩ := ok l m
    exact ⟨rows,h,fit.mono le⟩
  rw [sharedRetime_eq]
  by_cases ne : locales.isEmpty
  · rw [ite_eq_left ne]
    exact List.isEmpty_iff.mp ne
  rw [ite_eq_right ne]
  by_cases all : (samples.filter fun x => !(adjust lead linger panel screen x).isSome).isEmpty
  · rw [ite_eq_left all]
    have fits : CanShare lead linger panel track locales screen := by
      simp [samples,List.filter_eq_nil_iff] at all
      intro l m
      apply (adjust_iff lead linger panel track screen l).mp
      exact Option.isSome_iff_ne_none.mpr (all l m)
    let w := Threshold.least passes screen
    obtain ⟨ok,best⟩ := Threshold.least_spec passes _ iff mono screen fits
    refine ⟨fun h => ne (List.isEmpty_iff.mpr h),by simp [Function.comp_def],
      best screen fits,ok,best,?_⟩
    intro l out m
    simp only [List.mem_map,Prod.mk.injEq] at m
    obtain ⟨_,⟨i,mi,rfl⟩,rfl,rfl⟩ := m
    obtain ⟨rows,h,can⟩ := ok i mi
    obtain ⟨ys,hit⟩ := Option.isSome_iff_exists.mp
      (((panel i).retime_iff lead linger w rows).mpr can)
    have spec := (panel i).retime_spec lead linger w rows
    rw [hit] at spec
    refine ⟨rows,h,?_⟩
    change Retimed lead linger rows ((adjust lead linger panel w (i,track i)).getD []) ∧
      (panel i).Fits ((adjust lead linger panel w (i,track i)).getD []) w
    rw [h]
    simpa [adjust,hit] using spec
  · rw [ite_eq_right all]
    refine ⟨fun h => all (List.isEmpty_iff.mpr h),?_⟩
    intro l result
    simp only [List.mem_filter,List.mem_map,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i,m,rfl,rfl⟩,fail⟩
      refine ⟨m,rfl,?_⟩
      rintro w le ⟨rs,eq,ok⟩
      have pass := (adjust_iff lead linger panel track screen i).mpr ⟨rs,eq,ok.mono le⟩
      simp [pass] at fail
    · rintro ⟨m,rfl,no⟩
      refine ⟨⟨l,m,rfl,rfl⟩,?_⟩
      have fail : ¬ (adjust lead linger panel screen (l,track l)).isSome :=
        fun h => no screen (Nat.le_refl _) ((adjust_iff lead linger panel track screen l).mp h)
      simp [fail]

end Locales

end Gamelib.Caption.Panel
