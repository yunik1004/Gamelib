import Gamelib.Core.Grouping.Memo
import Gamelib.Presentation.CaptionLocale.Translation
import Gamelib.Presentation.CaptionRepair

namespace Gamelib.Caption
open VoicePool

variable {I T L K V U A : Type} [DecidableEq I] (pool : VoicePool T) (bus : I)
  (bookings : List (Booking I T)) (required : Voice T → Bool) (lead linger : Nat)
  (text : Localizer L K V) (values : L → Caption K → V → Option String)
  (screens : List (L × Panel String U × Nat))

private def localized (rs : List (Caption K)) :=
  screens.all fun (l,p,w) =>
    (translate text values l rs).toOption.any fun out => p.check out w

private theorem localized_iff (rs : List (Caption K)) :
    localized text values screens rs ↔
      ∀ l p w, (l,p,w) ∈ screens →
        ∃ out, translate text values l rs = .ok out ∧ p.Fits out w := by
  simp only [localized,List.all_eq_true,Prod.forall]
  apply forall_congr'
  intro l
  cases translate text values l rs <;> simp [Except.toOption,Panel.check_iff]

private theorem localized_down (xs ys : List (Caption K)) (sub : xs.Sublist ys)
    (ok : localized text values screens ys) : localized text values screens xs := by
  rw [localized_iff] at ok ⊢
  intro l p w mem
  obtain ⟨out,hit,valid⟩ := ok l p w mem
  obtain ⟨kept,eq,s⟩ := translate_sublist text values l sub hit
  exact ⟨kept,eq,valid.sublist s⟩

variable (rows : List (Caption K)) (add : A → List (Caption K))
  (cost : A → Nat) (catalog : List A) (budget : Nat)

/-- Choose one affordable set of caption keys for all requested locale,
panel and width combinations. Substitutions can depend on the occurrence. -/
def completeLocales? :=
  completeWith? pool bus bookings required lead linger (localized text values screens)
    (localized_down text values screens) rows add cost catalog budget

theorem completeLocales_spec :
    let works := fun xs : List A =>
      let rs := rows ++ xs.flatMap add
      Aligned rs pool bus bookings required lead linger ∧
        ∀ l p w, (l,p,w) ∈ screens →
          ∃ out, translate text values l rs = .ok out ∧ p.Fits out w
    match completeLocales? pool bus bookings required lead linger text values screens
        rows add cost catalog budget with
    | none => ∀ xs, xs.Sublist catalog → works xs → budget < (xs.map cost).sum
    | some xs => xs.Sublist catalog ∧ works xs ∧ (xs.map cost).sum ≤ budget ∧
        ∀ ys, ys.Sublist catalog → works ys → (xs.map cost).sum ≤ (ys.map cost).sum := by
  simpa only [completeLocales?,localized_iff] using!
    completeWith_spec pool bus bookings required lead linger (localized text values screens)
      (localized_down text values screens) rows add cost catalog budget

section Prepared

variable (locale : L) (panel : Panel String U) (width : Nat)

private def entry (r : Caption K) : Option (Booking Unit (Panel.Entry String U)) := do
  let s ← (text.substitute locale r.content (values locale r)).toOption
  let row : Caption String := ⟨r.booking,s,r.slot⟩
  return ⟨(),⟨row,panel.render width row⟩,r.slot⟩

private theorem entries_eq (rs : List (Caption K)) :
    rs.mapM (entry text values locale panel width) =
      (translate text values locale rs).toOption.map (fun out => panel.schedule out width) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.mapM_cons,ih]
    unfold translate at *
    rw [List.mapM_cons]
    cases h : text.substitute locale r.content (values locale r) with
    | error => simp [entry,h,Except.toOption]; rfl
    | ok s =>
      cases tail : translate text values locale rs <;> unfold translate at tail <;>
        rw [tail] <;> simp [entry,h,Except.toOption,Panel.schedule] <;> rfl

private def checkEntries (bs : List (Booking Unit (Panel.Entry String U))) :=
  bs.all (fun b => panel.ticks b.task.row.content ≤ b.slot.stop - b.slot.start) &&
    bs.all (fun b => b.task.lines.isSome) && (panel.capacity.overloads () bs).isEmpty

private theorem checkEntries_eq (out : List (Caption String)) :
    checkEntries panel (panel.schedule out width) = panel.check out width := by
  apply Bool.eq_iff_iff.mpr
  simp [checkEntries,Panel.check,Panel.schedule,Panel.tooBrief,List.all_eq_true,
    List.filter_eq_nil_iff]

end Prepared

private def identityOf (r : Caption K) := (r.content,r.booking,r.slot.start,r.slot.stop)

private theorem sameRow {x y : Caption K} (h : identityOf x = identityOf y) : x = y := by
  obtain ⟨a,b,⟨c,d,_⟩⟩ := x
  obtain ⟨e,f,⟨g,i,_⟩⟩ := y
  simp [identityOf] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  rfl

variable [BEq K] [LawfulBEq K] [Hashable K]

-- Keep table construction outside the per-candidate loop in native code.
@[noinline] private def prepareOne (source : List (Caption K)) (l : L)
    (p : Panel String U) (w : Nat) : Memoized (List (Caption K)) Bool :=
  let lookup := memoBy identityOf source (entry text values l p w)
    (fun _ _ h => congrArg _ (sameRow h))
  ⟨fun rs => (rs.mapM lookup.run).any (checkEntries p)⟩

private def prepareChecks (source : List (Caption K)) : Memoized (List (Caption K)) Bool :=
  let checks := screens.map fun (l,p,w) => prepareOne text values source l p w
  ⟨fun rs => checks.all (fun check => check.run rs)⟩

private theorem prepareChecks_eq (source : List (Caption K)) :
    (prepareChecks text values screens source).run = localized text values screens := by
  funext rs
  apply Bool.eq_iff_iff.mpr
  simp only [prepareChecks,prepareOne,localized,List.all_eq_true,List.forall_mem_map,Prod.forall,
    memoBy_eq,entries_eq]
  apply forall_congr'
  intro l
  cases translate text values l rs <;> simp [Except.toOption,checkEntries_eq]

/-- Reuse translation and wrapping results across candidate sets. Each screen
has its own table indexed by content, booking and both slot endpoints. -/
def completeLocalesCached? :=
  completeWith? pool bus bookings required lead linger
    (prepareChecks text values screens (rows ++ catalog.flatMap add)).run
    (by rw [prepareChecks_eq]; exact localized_down text values screens)
    rows add cost catalog budget

theorem completeLocalesCached_eq :
    completeLocalesCached? pool bus bookings required lead linger text values screens
      rows add cost catalog budget =
    completeLocales? pool bus bookings required lead linger text values screens
      rows add cost catalog budget := by
  simp only [completeLocalesCached?,completeLocales?,prepareChecks_eq]

end Gamelib.Caption
