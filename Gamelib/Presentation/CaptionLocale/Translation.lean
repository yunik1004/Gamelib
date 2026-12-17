import Gamelib.Core.Memo
import Gamelib.Presentation.Captions.Basic
import Gamelib.Presentation.Localization

/-! Translate caption rows and report substitution failures before scheduling. -/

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

/-- Successful translation keeps every booking and display interval in row order. -/
theorem translate_timing {rows : List (Caption K)} {out : List (Caption String)}
    (hit : translate text values locale rows = .ok out) :
    out.map timing = rows.map timing := by
  have spec := translate_spec text values locale rows
  rw [hit] at spec
  simp [spec.2,timing,Function.comp_def]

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

/-- Report every failed occurrence in locale order, then row order.
Repeated locales and repeated rows contribute separate entries. -/
def translationErrors (locales : List L) (rows : List (Caption K)) :=
  locales.flatMap fun l => rows.filterMap fun r =>
    match text.substitute l r.content (values l r) with
    | .error e => some (l,r,e)
    | .ok _ => none

theorem mem_translationErrors (locales : List L) (rows : List (Caption K))
    (l : L) (r : Caption K) (e : TextError V) :
    (l,r,e) ∈ translationErrors text values locales rows ↔
      l ∈ locales ∧ r ∈ rows ∧ text.substitute l r.content (values l r) = .error e := by
  simp only [translationErrors,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨k,hk,a,ha,hit⟩
    split at hit <;> simp_all
  · rintro ⟨hl,hr,h⟩
    exact ⟨l,hl,r,hr,by simp [h]⟩

end Translation

namespace Sync
variable {L K V : Type}

abbrev Cue (L K V : Type) := Caption K × (L → Except (TextError V) String)

variable [DecidableEq L] (text : Localizer L K V) (values : L → Caption K → V → Option String)
    (ls : List L) (rows : List (Caption K))

/-- Evaluate each substitution against its original row before trying alternative times. -/
def prepare : List (Caption (Cue L K V)) :=
  let locales := ls.eraseDups
  rows.map fun r =>
    let saved := memoList locales fun l => text.substitute l r.content (values l r)
    ⟨r.booking,(r,saved.run),r.slot⟩

/-- The locale list controls precomputation. It does not restrict later queries. -/
theorem prepare_locales_eq (other : List L) :
    prepare text values ls rows = prepare text values other rows := by
  simp only [prepare,memoList_eq]

def failures (locales : List L) (cs : List (Caption (Cue L K V))) :=
  locales.flatMap fun l => cs.filterMap fun r =>
    match r.content.2 l with
    | .error e => some (l,r.content.1,e)
    | .ok _ => none

/-- Prepared cues give the same ordered diagnostics as direct substitution,
even when the requested locales differ from those in the cache. -/
theorem failures_prepare (locales : List L) :
    failures locales (prepare text values ls rows) = translationErrors text values locales rows := by
  simp [failures,prepare,translationErrors,memoList_eq,List.filterMap_map,Function.comp_def]

theorem mem_failures (l : L) (r : Caption K) (e : TextError V) :
    (l,r,e) ∈ failures ls (prepare text values ls rows) ↔
      l ∈ ls ∧ r ∈ rows ∧ text.substitute l r.content (values l r) = .error e := by
  rw [failures_prepare,mem_translationErrors]

def render (l : L) (c : Cue L K V) := (c.2 l).toOption.getD ""

def track (l : L) (cs : List (Caption (Cue L K V))) : List (Caption String) :=
  cs.map (Caption.map (render l))

theorem translated (ok : failures ls (prepare text values ls rows) = []) (l : L) (hl : l ∈ ls) :
    translate text values l rows = .ok (track l (prepare text values ls rows)) := by
  have spec := translate_spec text values l rows
  cases h : translate text values l rows with
  | error e =>
    rw [h] at spec
    have bad := (mem_failures text values ls rows l e.1 e.2).mpr ⟨hl,spec⟩
    simp [ok] at bad
  | ok out =>
    rw [h] at spec
    simp [spec.2,track,Caption.map,prepare,List.map_map,Function.comp_def,render,memoList_eq]

/-- Check the requested locales before using their rendered tracks. An empty
string from a failed substitution cannot pass as a successful translation. -/
theorem failures_empty_iff (locales : List L) :
    failures locales (prepare text values ls rows) = [] ↔
      ∀ l ∈ locales, translate text values l rows = .ok (track l (prepare text values ls rows)) := by
  rw [prepare_locales_eq text values ls rows locales]
  constructor
  · exact translated text values locales rows
  · intro ok
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨l,r,e⟩ mem
    obtain ⟨hl,hr,err⟩ := (mem_failures text values locales rows l r e).mp mem
    have spec := translate_spec text values l rows
    rw [ok l hl] at spec
    obtain ⟨_,hit⟩ := spec.1 r hr
    rw [err] at hit
    contradiction

end Sync
end Gamelib.Caption
