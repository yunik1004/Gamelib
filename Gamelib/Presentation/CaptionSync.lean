import Gamelib.Presentation.CaptionFade
import Gamelib.Presentation.CaptionLocale.Translation
import Gamelib.Presentation.CaptionSchedule.Solver

namespace Gamelib.Caption

variable {L K V T : Type}

/-- Keep one error per failed locale and occurrence, in input order. -/
inductive SyncResult (L K V : Type) where
  | empty
  | errors (issues : List (L × Caption K × TextError V))
  | infeasible
  | sized (width : Nat) (tracks : List (L × List (Caption String)))
  deriving Repr

namespace Sync

def panels (panel : L → Panel String T) (locales : List L) : List (Panel (Cue L K V) T) :=
  locales.map fun l => (panel l).onContent (render l)

theorem track_retimed {lead linger : Nat} {cs out : List (Caption (Cue L K V))}
    (h : Panel.Retimed lead linger cs out) (l : L) :
    Panel.Retimed lead linger (track l cs) (track l out) :=
  h.map (render l)

def fadePanels (style : L → FadePanel String T) (locales : List L) :
    List (FadePanel (Cue L K V) T) :=
  locales.map fun l => (style l).onContent (render l)

variable [DecidableEq L] (text : Localizer L K V) (values : L → Caption K → V → Option String)
    (ls : List L) (rows : List (Caption K))
variable (solve : List (Caption (Cue L K V)) → Option (Nat × List (Caption (Cue L K V))))

private def resolve : SyncResult L K V :=
  if ls.isEmpty then .empty else
  let cs := prepare text values ls rows
  let issues := failures ls cs
  if issues.isEmpty then
    match solve cs with
    | none => .infeasible
    | some (w,out) => .sized w (ls.map fun l => (l,track l out))
  else .errors issues

private theorem resolve_spec (lead linger screen : Nat) (possible : Nat → Prop)
    (fits : L → List (Caption String) → Nat → Prop)
    (correct :
      let cs := prepare text values ls rows
      match solve cs with
      | none => ∀ w, w ≤ screen → ¬ possible w
      | some (w,out) => Panel.Retimed lead linger cs out ∧
          (∀ l ∈ ls, fits l (track l out) w) ∧
          w ≤ screen ∧ ∀ k, possible k → w ≤ k) :
    let cs := prepare text values ls rows
    let ready := ls ≠ [] ∧ ∀ l ∈ ls, translate text values l rows = .ok (track l cs)
    match resolve text values ls rows solve with
    | .empty => ls = []
    | .errors issues => issues ≠ [] ∧ ∀ l r e, (l,r,e) ∈ issues ↔
        l ∈ ls ∧ r ∈ rows ∧ text.substitute l r.content (values l r) = .error e
    | .infeasible => ready ∧ ∀ w, w ≤ screen → ¬ possible w
    | .sized w tracks => ready ∧ w ≤ screen ∧ (∀ k, possible k → w ≤ k) ∧
        ∃ out, Panel.Retimed lead linger cs out ∧
          tracks = ls.map (fun l => (l,track l out)) ∧
          ∀ l ∈ ls, fits l (track l out) w ∧
            Panel.Retimed lead linger (track l cs) (track l out) := by
  unfold resolve
  simp only [List.isEmpty_iff]
  by_cases nonempty : ls = []
  · rw [ite_eq_left nonempty]; exact nonempty
  rw [ite_eq_right nonempty]
  by_cases ok : failures ls (prepare text values ls rows) = []
  · rw [ite_eq_left ok]
    have ready := translated text values ls rows ok
    dsimp only at correct
    cases h : solve (prepare text values ls rows) with
    | none =>
      rw [h] at correct
      exact ⟨⟨nonempty,ready⟩,correct⟩
    | some pair =>
      obtain ⟨w,out⟩ := pair
      rw [h] at correct
      refine ⟨⟨nonempty,ready⟩,correct.2.2.1,correct.2.2.2,out,correct.1,rfl,?_⟩
      intro l hl
      exact ⟨correct.2.1 l hl,track_retimed correct.1 l⟩
  · rw [ite_eq_right ok]
    exact ⟨ok,mem_failures text values ls rows⟩

end Sync

open Sync
variable [DecidableEq L] (text : Localizer L K V) (values : L → Caption K → V → Option String)
    (panel : L → Panel String T) (style : L → FadePanel String T)
    (ls : List L) (rows : List (Caption K))
    (lead linger screen : Nat)

/-- Resolve all text first, then minimize width under a single timing plan. -/
def synchronize : SyncResult L K V :=
  resolve text values ls rows fun cs =>
    Panel.minimumTogether lead linger (panels panel ls) cs screen

theorem synchronize_spec :
    let cs := prepare text values ls rows
    let possible := Panel.CanSynchronize lead linger (panels panel ls) cs
    let ready := ls ≠ [] ∧ ∀ l ∈ ls, translate text values l rows = .ok (track l cs)
    match synchronize text values panel ls rows lead linger screen with
    | .empty => ls = []
    | .errors issues => issues ≠ [] ∧ ∀ l r e, (l,r,e) ∈ issues ↔
        l ∈ ls ∧ r ∈ rows ∧ text.substitute l r.content (values l r) = .error e
    | .infeasible => ready ∧ ∀ w, w ≤ screen → ¬ possible w
    | .sized w tracks => ready ∧ w ≤ screen ∧ (∀ k, possible k → w ≤ k) ∧
        ∃ out, Panel.Retimed lead linger cs out ∧
          tracks = ls.map (fun l => (l,track l out)) ∧
          ∀ l ∈ ls, (panel l).Fits (track l out) w ∧
            Panel.Retimed lead linger (track l cs) (track l out) := by
  unfold synchronize
  apply resolve_spec text values ls rows _ lead linger screen
    (Panel.CanSynchronize lead linger (panels panel ls) (prepare text values ls rows))
    (fun l => (panel l).Fits)
  dsimp only
  have spec := Panel.minimumTogether_spec lead linger (panels panel ls)
    (prepare text values ls rows) screen
  split at spec <;> rename_i h <;> rw [h]
  · exact spec
  · refine ⟨spec.1,?_,spec.2.2⟩
    intro l hl
    have fit := spec.2.1 _ (List.mem_map_of_mem (f := fun l =>
      (panel l).onContent (render l)) hl)
    rw [← Panel.check_iff,Panel.check_onContent] at fit
    exact (Panel.check_iff _ _ _).mp fit

/-- Substitute once per original occurrence and test each locale's fades at candidate times. -/
def synchronizeFades : SyncResult L K V :=
  resolve text values ls rows fun cs =>
    FadePanel.minimumTogether (fadePanels style ls) lead linger cs screen

theorem synchronizeFades_spec :
    let cs := prepare text values ls rows
    let possible := FadePanel.CanSynchronize (fadePanels style ls) lead linger cs
    let ready := ls ≠ [] ∧ ∀ l ∈ ls, translate text values l rows = .ok (track l cs)
    match synchronizeFades text values style ls rows lead linger screen with
    | .empty => ls = []
    | .errors issues => issues ≠ [] ∧ ∀ l r e, (l,r,e) ∈ issues ↔
        l ∈ ls ∧ r ∈ rows ∧ text.substitute l r.content (values l r) = .error e
    | .infeasible => ready ∧ ∀ w, w ≤ screen → ¬ possible w
    | .sized w tracks => ready ∧ w ≤ screen ∧ (∀ k, possible k → w ≤ k) ∧
        ∃ out, Panel.Retimed lead linger cs out ∧
          tracks = ls.map (fun l => (l,track l out)) ∧
          ∀ l ∈ ls,
            (style l).panel.checkFades (style l).contrast (style l).fade (track l out) w ∧
            Panel.Retimed lead linger (track l cs) (track l out) := by
  unfold synchronizeFades
  apply resolve_spec text values ls rows _ lead linger screen
    (FadePanel.CanSynchronize (fadePanels style ls) lead linger (prepare text values ls rows))
    (fun l rs w => (style l).panel.checkFades (style l).contrast (style l).fade rs w)
  dsimp only
  have spec := FadePanel.minimumTogether_spec (fadePanels style ls) lead linger
    (prepare text values ls rows) screen
  split at spec <;> rename_i h <;> rw [h]
  · exact spec
  · refine ⟨spec.1,?_,spec.2.2⟩
    intro l hl
    have fit := spec.2.1 _ (List.mem_map_of_mem (f := fun l =>
      (style l).onContent (render l)) hl)
    rw [FadePanel.check_onContent] at fit
    exact fit

end Gamelib.Caption
