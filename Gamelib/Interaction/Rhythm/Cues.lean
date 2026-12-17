import Gamelib.Core.Foundation.Types
import Gamelib.Interaction.Consumption
import Gamelib.Interaction.Rhythm.Tempo

namespace Gamelib

namespace TempoMap
variable (m : TempoMap)

private theorem limits {span : Interval Rat} {w : Interval Nat} (h : m.window? span = some w) :
    span.first ≤ m.beatAt w.first ∧ m.beatAt w.last ≤ span.last := by
  exact ⟨((m.window_iff span _).mp ⟨w,h,Nat.le_refl _,w.ordered⟩).1,
    ((m.window_iff span _).mp ⟨w,h,w.ordered,Nat.le_refl _⟩).2⟩

variable {K : Type} (key : K) (observe hit : Interval Rat)

/-- Convert the observation and hit spans to an input prompt. Reject a hit span
outside the observation span and any hit span without a sample. -/
def prompt? : Option (Prompt K) :=
  if h : observe.first ≤ hit.first ∧ hit.last ≤ observe.last then
    match hw : m.window? hit with
    | none => none
    | some target =>
      some { key, target, start := m.due observe.first, stop := (m.timeAt observe.last).floor.toNat
             begins := (m.due_le_iff ..).mpr (Rat.le_trans h.1 (m.limits hw).1)
             ends := by
               have := (m.le_floor_timeAt_iff ..).mpr (Rat.le_trans (m.limits hw).2 h.2)
               omega }
  else none

theorem prompt_iff :
    (m.prompt? key observe hit).isSome ↔
      observe.first ≤ hit.first ∧ hit.last ≤ observe.last ∧ ∃ t, hit.contains (m.beatAt t) := by
  unfold prompt?
  split
  · rename_i h
    split
    · rename_i no
      simp [h.1,h.2,m.window_none_iff _ |>.mp no]
    · rename_i target hw
      have yes := (m.window_iff hit _).mp ⟨_,hw,Nat.le_refl _,target.ordered⟩
      simp [h.1,h.2,show ∃ t, hit.contains (m.beatAt t) from ⟨_,yes⟩]
  · grind

theorem prompt_spec {p : Prompt K} (ok : m.prompt? key observe hit = some p) (t : Nat) :
    p.key = key ∧ (p.start ≤ t ∧ t ≤ p.stop ↔ observe.contains (m.beatAt t)) ∧
      (p.target.contains t ↔ hit.contains (m.beatAt t)) := by
  unfold prompt? at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i h target hw
  cases ok
  refine ⟨rfl,?_,?_⟩
  · have upper := (m.le_floor_timeAt_iff ..).mpr (Rat.le_trans (m.limits hw).2 h.2)
    simp only [Interval.contains, ← m.due_le_iff, ← m.le_floor_timeAt_iff]
    omega
  · change target.contains t ↔ hit.contains (m.beatAt t)
    rw [← m.window_iff, hw]
    constructor
    · exact fun mem => ⟨_,rfl,mem⟩
    · rintro ⟨_,eq,mem⟩
      cases eq
      exact mem

end TempoMap

namespace Tempo
variable (m : Tempo)
variable {K : Type} (key : K) (observe hit : Interval Rat)

/-- Require a sampled hit window within the observation span. -/
def prompt? := m.toMap.prompt? key observe hit

theorem prompt_iff :
    (m.prompt? key observe hit).isSome ↔
      observe.first ≤ hit.first ∧ hit.last ≤ observe.last ∧ ∃ t, hit.contains (m.beatAt t) :=
  m.toMap.prompt_iff key observe hit

theorem prompt_spec {p : Prompt K} (ok : m.prompt? key observe hit = some p) (t : Nat) :
    p.key = key ∧ (p.start ≤ t ∧ t ≤ p.stop ↔ observe.contains (m.beatAt t)) ∧
      (p.target.contains t ↔ hit.contains (m.beatAt t)) :=
  m.toMap.prompt_spec key observe hit ok t

end Tempo

/-- Press and rest spans use the same beat coordinates. -/
inductive BeatCue (K : Type) where
  | press (key : K) (observe hit : Interval Rat)
  | rest (key : K) (span : Interval Rat)

namespace BeatCue
variable {K : Type} (m : TempoMap)

def prepare? : BeatCue K → Option (InputCue K)
  | .press key observe hit => (m.prompt? key observe hit).map InputCue.press
  | .rest key span => (m.window? span).map (InputCue.rest key)

/-- Keep chart order. A failed chart reports all invalid zero-based row indices. -/
def compile (cs : List (BeatCue K)) : Except (List Nat) (List (InputCue K)) :=
  let rows := cs.map (prepare? m)
  if rows.all Option.isSome then .ok (rows.filterMap id)
  else .error (rows.zipIdx.filterMap fun (cue,i) => if cue.isNone then some i else none)

theorem compile_ok (cs : List (BeatCue K)) :
    (compile m cs).toOption.isSome ↔ ∀ c ∈ cs, (prepare? m c).isSome := by
  simp only [compile]
  split <;> simp_all [Except.toOption,List.all_eq_true]

theorem compile_length {cs : List (BeatCue K)} {out : List (InputCue K)}
    (ok : compile m cs = .ok out) : out.length = cs.length := by
  simp only [compile] at ok
  split at ok <;> try contradiction
  rename_i all
  cases ok
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.all_cons,Bool.and_eq_true] at all
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp all.1
    simp only [List.map_cons,hx,List.filterMap_cons,id_eq,List.length_cons,ih all.2]

/-- A row can violate either observation bound and also lack a sampled tick. -/
inductive Issue where
  | hitStartsEarly
  | hitEndsLate
  | noHitTick
  | noRestTick
  deriving DecidableEq, Repr

/-- List every failed check in start, end and sampling order. -/
def issues : BeatCue K → List Issue
  | .press _ observe hit =>
    (if hit.first < observe.first then [.hitStartsEarly] else []) ++
    (if observe.last < hit.last then [.hitEndsLate] else []) ++
    (if (m.window? hit).isNone then [.noHitTick] else [])
  | .rest _ span => if (m.window? span).isNone then [.noRestTick] else []

private theorem mem_if {P : Prop} [Decidable P] (a b : Issue) :
    a ∈ (if P then [b] else []) ↔ a = b ∧ P := by
  split <;> simp_all

theorem press_issues (key : K) (observe hit : Interval Rat) (reason : Issue) :
    reason ∈ issues m (.press key observe hit) ↔
      (reason = .hitStartsEarly ∧ hit.first < observe.first) ∨
      (reason = .hitEndsLate ∧ observe.last < hit.last) ∨
      (reason = .noHitTick ∧ ∀ t, ¬ hit.contains (m.beatAt t)) := by
  simp only [issues,List.mem_append,mem_if,Option.isNone_iff_eq_none,m.window_none_iff,or_assoc]

theorem rest_issues (key : K) (span : Interval Rat) (reason : Issue) :
    reason ∈ issues m (.rest key span) ↔
      reason = .noRestTick ∧ ∀ t, ¬ span.contains (m.beatAt t) := by
  simp only [issues,mem_if,Option.isNone_iff_eq_none,m.window_none_iff]

theorem issues_empty_iff (c : BeatCue K) :
    issues m c = [] ↔ (prepare? m c).isSome := by
  cases c with
  | rest key span =>
    cases h : m.window? span <;> simp [issues,prepare?,h]
  | press key observe hit =>
    rw [List.eq_nil_iff_forall_not_mem]
    simp only [press_issues,prepare?,Option.isSome_map,TempoMap.prompt_iff]
    grind

/-- One entry per invalid row, in chart order. Row indices start at zero. -/
def diagnostics (cs : List (BeatCue K)) : List (Nat × List Issue) :=
  cs.zipIdx.filterMap fun (c,i) =>
    let reasons := issues m c
    if reasons.isEmpty then none else some (i,reasons)

theorem mem_diagnostics (cs : List (BeatCue K)) (i : Nat) (reasons : List Issue) :
    (i,reasons) ∈ diagnostics m cs ↔
      ∃ c, cs[i]? = some c ∧ reasons = issues m c ∧ reasons ≠ [] := by
  simp only [diagnostics,List.mem_filterMap,Prod.exists,List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨c,j,atRow,h⟩
    split at h <;> simp_all
  · rintro ⟨c,atRow,rfl,bad⟩
    exact ⟨c,i,atRow,by simp [bad]⟩

theorem compile_error_rows {cs : List (BeatCue K)} {bad : List Nat}
    (err : compile m cs = .error bad) :
    (diagnostics m cs).map Prod.fst = bad := by
  simp only [compile] at err
  split at err <;> try contradiction
  cases err
  rw [diagnostics,List.map_filterMap,List.zipIdx_map,List.filterMap_map]
  congr 1
  funext ⟨c,i⟩
  simp [Function.comp,issues_empty_iff]
  cases h : prepare? m c <;> simp

theorem diagnostics_empty_iff (cs : List (BeatCue K)) :
    diagnostics m cs = [] ↔ (compile m cs).toOption.isSome := by
  rw [compile_ok,diagnostics,List.filterMap_eq_nil_iff]
  constructor
  · intro h c mem
    obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp mem
    have := h (c,i) (List.mem_zipIdx_iff_getElem?.mpr atRow)
    simpa [issues_empty_iff,Option.isSome_iff_ne_none] using this
  · rintro valid ⟨c,i⟩ mem
    have ok := valid c (List.mem_iff_getElem?.mpr ⟨i,List.mem_zipIdx_iff_getElem?.mp mem⟩)
    simp [issues_empty_iff,ok]

/-- Successful compilation preserves every row position, including duplicates. -/
theorem compile_row {cs : List (BeatCue K)} {out : List (InputCue K)}
    (ok : compile m cs = .ok out) (i : Nat) :
    out[i]? = cs[i]?.bind (prepare? m) := by
  simp only [compile] at ok
  split at ok <;> try contradiction
  rename_i all
  cases ok
  induction cs generalizing i with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.all_cons,Bool.and_eq_true] at all
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp all.1
    cases i with
    | zero => simp [hx]
    | succ i => simpa [hx] using ih i all.2

/-- Removing one valid beat row removes the corresponding compiled row. -/
theorem compile_eraseIdx {cs : List (BeatCue K)} {out : List (InputCue K)}
    (ok : compile m cs = .ok out) (i : Nat) :
    compile m (cs.eraseIdx i) = .ok (out.eraseIdx i) := by
  have all := (compile_ok m cs).mp (by rw [ok]; rfl)
  have good := (compile_ok m (cs.eraseIdx i)).mpr
    (fun c mem => all c ((List.eraseIdx_sublist cs i).subset mem))
  cases e : compile m (cs.eraseIdx i) with
  | error bad => rw [e] at good; contradiction
  | ok rest =>
    congr 1
    apply List.ext_getElem?
    intro j
    rw [compile_row m e,List.getElem?_eraseIdx,List.getElem?_eraseIdx]
    split <;> exact (compile_row m ok _).symm

end BeatCue

end Gamelib
