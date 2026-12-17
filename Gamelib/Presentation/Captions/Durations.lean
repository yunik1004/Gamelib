import Gamelib.Core.Grouping.Hashed
import Gamelib.Presentation.Captions.Basic
import Gamelib.Time.Coverage
import Gamelib.Time.Runs.Enclosure
import Gamelib.Time.Runs.Seek
import Gamelib.Time.Voices.Trace

/-! Check whole caption rows and find the first coverage gap for each supplied duration. -/

namespace Gamelib.Caption
open VoicePool

variable {T C : Type}

structure Report (C : Type) where
  /-- Booking index and first uncovered tick, in booking order. -/
  gaps : List (Nat × Nat)
  /-- Rows without a matching audible interval within tolerance, in input order. -/
  outside : List (Caption C)
  deriving Repr

def Report.ok (r : Report C) := r.gaps.isEmpty && r.outside.isEmpty

variable (rows : List (Caption C))
variable (ds : List (Voice T × Nat)) (start : Voice T → Nat)
    (required : Voice T → Bool) (lead linger : Nat)

/-- Tolerances allow extra display time. They never excuse a missing tick. -/
def auditDurations : Report C :=
  let ends := (ds.filter fun p => required p.1).map fun (v,n) =>
    ((v.index,Window.coveredUntil (slots rows v.index) (start v)),start v + n)
  let gaps := (ends.filter fun p => p.1.2 < p.2).map Prod.fst
  let outside := rows.filter fun c => !(ds.any fun (v,n) =>
    v.index == c.booking && 0 < n && start v ≤ c.slot.start + lead &&
    c.slot.stop ≤ start v + n + linger)
  ⟨gaps,outside⟩

/-- Preserve every reported gap and the ordered timing of all out-of-bounds
rows, even when corresponding rows have different content types. -/
theorem auditDurations_eq_of_timing_eq {D : Type} {other : List (Caption D)}
    (same : rows.map timing = other.map timing) :
    let a := auditDurations rows ds start required lead linger
    let b := auditDurations other ds start required lead linger
    a.gaps = b.gaps ∧ a.outside.map timing = b.outside.map timing := by
  let outside := fun p : Nat × Window => !(ds.any fun (v,n) =>
    v.index == p.1 && 0 < n && start v ≤ p.2.start + lead &&
    p.2.stop ≤ start v + n + linger)
  constructor
  · simp only [auditDurations,slots_eq_of_timing_eq same]
  · have eq := congrArg (List.filter outside) same
    rw [List.filter_map,List.filter_map] at eq
    exact eq

theorem gaps_empty_iff :
    (auditDurations rows ds start required lead linger).gaps.isEmpty ↔
      ∀ v n, (v,n) ∈ ds → required v → ∀ t, start v ≤ t → t < start v + n →
        ∃ c ∈ rows, c.booking = v.index ∧ c.slot.active t := by
  simp [auditDurations,List.filter_eq_nil_iff]
  constructor
  · intro ok v n mem req t lo hi
    have bound := ok _ _ _ v n mem req rfl rfl rfl
    exact (active_slots_iff rows v.index t).mp ((Window.coveredUntil_iff _ _ _).mp bound t lo hi)
  · rintro ok _ _ _ v n mem req rfl rfl rfl
    apply (Window.coveredUntil_iff _ _ _).mpr
    intro t lo hi
    exact (active_slots_iff rows v.index t).mpr (ok v n mem req t lo hi)

-- Store the function in a record so compilation keeps index construction
-- outside the loop that calls it.
private structure Reader (Q R : Type) where
  read : Q → R

-- A single duration per booking needs no per-booking search structures.
private def queries {A Q R : Type} (reuse : Bool) (groups : Std.HashMap Nat (List A))
    (direct : List A → Q → R) (prepare : Nat → List A → Reader Q R) : Reader Nat (Q → R) :=
  if reuse then
    let prepared := groups.map prepare
    ⟨fun k => (prepared.getD k ⟨direct []⟩).read⟩
  else ⟨fun k => direct (groups.getD k [])⟩

private theorem queries_eq {A Q R : Type} (reuse : Bool) (groups : Std.HashMap Nat (List A))
    (direct : List A → Q → R) (prepare : Nat → List A → Reader Q R)
    (eq : ∀ k xs q, (prepare k xs).read q = direct xs q) (k : Nat) (q : Q) :
    (queries reuse groups direct prepare).read k q = direct (groups.getD k []) q := by
  unfold queries
  split
  · dsimp only
    rw [Std.HashMap.getD_map,Std.HashMap.getD_eq_getD_getElem?]
    cases groups[k]? <;> simp [eq]
  · rfl

-- Small groups cost less to scan than to build two indexes for.
private def indexThreshold := 16

private def several {A : Type} : List A → Bool
  | _ :: _ :: _ => true
  | _ => false

private def prepareEnd (voices : Std.HashMap Nat (List (Voice T × Nat)))
    (i : Nat) (cs : List Window) : Reader Nat Nat :=
  if several cs && indexThreshold ≤ (voices.getD i []).length then
    let idx := Window.prepareRuns cs
    ⟨idx.coveredUntil⟩
  else ⟨Window.coveredUntil cs⟩

private theorem prepareEnd_eq (voices : Std.HashMap Nat (List (Voice T × Nat)))
    (i : Nat) (cs : List Window) (t : Nat) :
    (prepareEnd voices i cs).read t = Window.coveredUntil cs t := by
  unfold prepareEnd
  split
  · exact Window.prepareRuns_coveredUntil ..
  · rfl

private def permitted (vs : List (Voice T × Nat)) (q : Window) :=
  vs.any fun (v,n) =>
    0 < n && start v ≤ q.start + lead && q.stop ≤ start v + n + linger

private def preparePermit (captions : Std.HashMap Nat (List Window))
    (i : Nat) (vs : List (Voice T × Nat)) : Reader Window Bool :=
  if indexThreshold ≤ vs.length && several (captions.getD i []) then
    let allowed := vs.filterMap fun (v,n) =>
      if h : 0 < n then some (Window.mk (start v - lead) (start v + n + linger) (by omega))
      else none
    let idx := Window.prepareEnclosures allowed
    ⟨fun q => (idx.lookup? q).isSome⟩
  else ⟨permitted start lead linger vs⟩

private theorem preparePermit_eq (captions : Std.HashMap Nat (List Window))
    (i : Nat) (vs : List (Voice T × Nat)) (q : Window) :
    (preparePermit start lead linger captions i vs).read q = permitted start lead linger vs q := by
  unfold preparePermit
  split
  · simp only [Window.prepareEnclosures_isSome,List.any_filterMap,permitted]
    apply List.any_congr rfl
    rintro ⟨v,n⟩
    by_cases pos : 0 < n
    · simp [pos,Nat.sub_le_iff_le_add]
    · simp [pos]
  · rfl

private def preparedAudit : Report C :=
  let captions := groupValuesByKey Caption.booking Caption.slot rows
  let voices := groupValuesByKey (fun p => p.1.index) id ds
  let reuse := voices.size + indexThreshold - 1 ≤ ds.length &&
    voices.any fun _ vs => indexThreshold ≤ vs.length
  let endsAt := queries reuse captions Window.coveredUntil (prepareEnd voices)
  let allowed := queries reuse voices (permitted start lead linger)
    (preparePermit start lead linger captions)
  let ends := (ds.filter fun p => required p.1).map fun (v,n) =>
    ((v.index,endsAt.read v.index (start v)),start v + n)
  let gaps := (ends.filter fun p => p.1.2 < p.2).map Prod.fst
  ⟨gaps,rows.filter fun c => !(allowed.read c.booking c.slot)⟩

@[csimp] private theorem audit_prepared : @auditDurations = @preparedAudit := by
  funext T C rows ds start required lead linger
  simp only [preparedAudit,auditDurations,slots,groupValuesByKey_lookup,List.map_id,
    List.any_filter,Bool.and_assoc,
    queries_eq _ _ _ _ (prepareEnd_eq _),queries_eq _ _ _ _ (preparePermit_eq _ _ _ _),
    permitted]

/-- Changing content alone preserves all timing diagnostics and their order. -/
theorem auditDurations_map {D : Type} (f : Caption C → D) :
    let change := fun r : Caption C => (⟨r.booking,f r,r.slot⟩ : Caption D)
    let original := auditDurations rows ds start required lead linger
    auditDurations (rows.map change) ds start required lead linger =
      ⟨original.gaps,original.outside.map change⟩ := by
  simp [auditDurations,slots,List.filter_map,List.map_map,Function.comp_def]

variable (live : Voice T → Nat → Prop)
    (interval : ∀ {v n}, (v,n) ∈ ds → ∀ t, start v ≤ t ∧ t < start v + n ↔ live v t)
include interval

theorem auditDurations_iff :
    (auditDurations rows ds start required lead linger).ok ↔
    ((∀ v ∈ ds.map Prod.fst, required v → ∀ t, live v t →
      ∃ c ∈ rows, c.booking = v.index ∧ c.slot.active t) ∧
    ∀ c ∈ rows, ∃ p ∈ ds, p.1.index = c.booking ∧ 0 < p.2 ∧
      start p.1 ≤ c.slot.start + lead ∧ c.slot.stop ≤ start p.1 + p.2 + linger) := by
  simp [Report.ok,auditDurations,List.filter_eq_nil_iff,and_assoc]
  intro _
  constructor
  · intro ok w n mem req t playing
    obtain ⟨lo,hi⟩ := (interval mem t).mpr playing
    have bound := ok _ _ _ w n mem req rfl rfl rfl
    exact (active_slots_iff rows w.index t).mp ((Window.coveredUntil_iff _ _ _).mp bound t lo hi)
  · rintro ok _ _ _ v n mem req rfl rfl rfl
    apply (Window.coveredUntil_iff _ _ _).mpr
    intro t lo hi
    exact (active_slots_iff rows v.index t).mpr (ok v n mem req t
      ((interval mem t).mp ⟨lo,hi⟩))

/-- A gap identifies the first audible tick without a caption for that occurrence. -/
theorem gapDurations_spec {i t : Nat}
    (h : (i,t) ∈ (auditDurations rows ds start required lead linger).gaps) :
    ∃ v ∈ ds.map Prod.fst, v.index = i ∧ required v ∧
      live v t ∧
      (∀ c ∈ rows, c.booking = i → ¬c.slot.active t) ∧
      ∀ u, u < t → live v u →
        ∃ c ∈ rows, c.booking = i ∧ c.slot.active u := by
  obtain ⟨p,mp,eq⟩ := List.mem_map.mp h
  obtain ⟨m,lt⟩ := List.mem_filter.mp mp
  obtain ⟨⟨v,n⟩,mem,rfl⟩ := List.mem_map.mp m
  obtain ⟨mv,req⟩ := List.mem_filter.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨lo,cover,miss⟩ := Window.coveredUntil_spec (slots rows v.index) (start v)
  refine ⟨v,List.mem_map_of_mem mv,rfl,req,
    (interval mv _).mp ⟨lo,of_decide_eq_true lt⟩,?_,?_⟩
  · intro c mc same active
    obtain ⟨w,mw,a⟩ := (active_slots_iff rows v.index _).mpr ⟨c,mc,same,active⟩
    exact miss w mw a
  · intro u before heard
    exact (active_slots_iff rows v.index u).mp
      (cover u ((interval mv u).mpr heard).1 before)

end Gamelib.Caption
