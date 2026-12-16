import Gamelib.Presentation.Captions
import Gamelib.Presentation.Localization

namespace Gamelib.Caption

section Translation
variable {L K V : Type} (text : Localizer L K V) (values : L → Caption K → V → Option String)
    (locale : L)

/-- Preserve the booking and time of each row. Report the first failed substitution. -/
def translate (rows : List (Caption K)) :
    Except (Caption K × TextError V) (List (Caption String)) :=
  rows.mapM fun r =>
    match text.substitute locale r.content (values locale r) with
    | .error e => .error (r,e)
    | .ok s => .ok ⟨r.booking,s,r.slot⟩

theorem translate_spec (rows : List (Caption K)) :
    match translate text values locale rows with
    | .error (r,e) => r ∈ rows ∧ text.substitute locale r.content (values locale r) = .error e
    | .ok out =>
      (∀ r ∈ rows, ∃ s, text.substitute locale r.content (values locale r) = .ok s) ∧
      out = rows.map fun r =>
        ⟨r.booking,(text.substitute locale r.content (values locale r)).toOption.getD "",r.slot⟩ := by
  induction rows with
  | nil => exact ⟨by simp,rfl⟩
  | cons r rows ih =>
    unfold translate at *
    rw [List.mapM_cons]
    cases h : text.substitute locale r.content (values locale r) with
    | error e => exact ⟨by simp,h⟩
    | ok s =>
      cases tail : translate text values locale rows with
      | error e =>
        unfold translate at tail
        rw [tail] at ih ⊢
        exact ⟨List.mem_cons_of_mem _ ih.1,ih.2⟩
      | ok rest =>
        unfold translate at tail
        rw [tail] at ih ⊢
        exact ⟨List.forall_mem_cons.mpr ⟨⟨s,h⟩,ih.1⟩,by simp [h,ih.2,Except.toOption]⟩

/-- Removing source rows preserves successful substitutions in order. -/
theorem translate_sublist {xs ys : List (Caption K)} {out : List (Caption String)}
    (sub : xs.Sublist ys) (ok : translate text values locale ys = .ok out) :
    ∃ kept, translate text values locale xs = .ok kept ∧ kept.Sublist out := by
  have full := translate_spec text values locale ys
  rw [ok] at full
  have part := translate_spec text values locale xs
  cases e : translate text values locale xs <;> rw [e] at part
  · obtain ⟨_,hit⟩ := full.1 _ (sub.subset part.1)
    rw [part.2] at hit
    contradiction
  · exact ⟨_,rfl,by rw [part.2,full.2]; exact sub.map _⟩

/-- One timing check suffices for every successful translation of the same schedule. -/
theorem translate_audit_ok {I T : Type} [DecidableEq I] {rows : List (Caption K)}
    {out : List (Caption String)} (hit : translate text values locale rows = .ok out)
    (pool : VoicePool T) (bus : I) (bookings : List (Booking I T))
    (required : VoicePool.Voice T → Bool) (lead linger : Nat) :
    (audit out pool bus bookings required lead linger).ok =
      (audit rows pool bus bookings required lead linger).ok := by
  have spec := translate_spec text values locale rows
  rw [hit] at spec
  rw [spec.2, audit_map rows pool bus bookings required lead linger
    (fun r => (text.substitute locale r.content (values locale r)).toOption.getD "")]
  simp [Report.ok]

end Translation
end Gamelib.Caption
