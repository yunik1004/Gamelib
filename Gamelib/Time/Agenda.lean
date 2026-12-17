import Gamelib.Time.Schedule.Window
import Gamelib.Simulation.Dynamics.Reachability

namespace Gamelib

/-- The first editable tick and directed travel requirements for each
exclusive resource. A missing duration means the trip is impossible. -/
structure Agenda (R P : Type) where
  fromTick : Nat := 0
  travel : R → P → P → Option Nat := fun _ _ _ => some 0

namespace Agenda

structure Visit (R P : Type) where
  slot : Window
  place : P
  resources : List R
  deriving Repr

structure Request (I R P : Type) where
  id : I
  choices : List (Visit R P)
  deriving Repr

abbrev Entry (I R P : Type) := I × Visit R P

inductive Issue (I R : Type) where
  | frozen
  | duplicate (id : I)
  | conflict (id : I) (resource : R)
  deriving Repr, DecidableEq

structure Decision (I R P : Type) where
  id : I
  skipped : List (Issue I R)
  chosen : Option (Visit R P)
  deriving Repr

variable {I R P : Type} (plan : Agenda R P)

def fits (r : R) (a b : Visit R P) : Bool :=
  (plan.travel r a.place b.place).any fun ticks => a.slot.stop + ticks ≤ b.slot.start

variable [DecidableEq I] [DecidableEq R]

def compatible (a b : Entry I R P) : Bool :=
  a.1 != b.1 && a.2.resources.all fun r =>
    !b.2.resources.contains r || plan.fits r a.2 b.2 || plan.fits r b.2 a.2

theorem compatible_iff (a b : Entry I R P) :
    plan.compatible a b ↔ a.1 ≠ b.1 ∧ ∀ r ∈ a.2.resources, r ∈ b.2.resources →
      plan.fits r a.2 b.2 ∨ plan.fits r b.2 a.2 := by
  simp [compatible,List.all_eq_true]
  grind

/-- Compare with accepted entries in priority order, then use the first
conflicting resource in the earlier entry's list. -/
def conflict (a b : Entry I R P) : Option (Issue I R) :=
  if a.1 = b.1 then some (.duplicate a.1) else
  (a.2.resources.find? fun r => b.2.resources.contains r &&
    !plan.fits r a.2 b.2 && !plan.fits r b.2 a.2).map (.conflict a.1)

theorem conflict_none (a b : Entry I R P) :
    plan.conflict a b = none ↔ plan.compatible a b := by
  rw [compatible_iff]
  by_cases same : a.1 = b.1 <;> simp [conflict,same,List.find?_eq_none]
  grind

def issue (accepted : List (Entry I R P)) (id : I) (v : Visit R P) : Option (Issue I R) :=
  if v.slot.start < plan.fromTick then some .frozen else
    accepted.findSome? fun a => plan.conflict a (id,v)

theorem issue_none (accepted : List (Entry I R P)) (id : I) (v : Visit R P) :
    plan.issue accepted id v = none ↔ plan.fromTick ≤ v.slot.start ∧
      ∀ a ∈ accepted, plan.compatible a (id,v) := by
  by_cases h : v.slot.start < plan.fromTick
  · simp [issue,h,Nat.not_le.mpr h]
  · simp [issue,h,Nat.le_of_not_gt h,List.findSome?_eq_none_iff,conflict_none]

private def choose (accepted : List (Entry I R P)) (id : I) :
    List (Visit R P) → List (Issue I R) → Decision I R P
  | [], rev => ⟨id,rev.reverse,none⟩
  | v :: rest, rev =>
    match plan.issue accepted id v with
    | none => ⟨id,rev.reverse,some v⟩
    | some error => choose accepted id rest (error :: rev)

def decideRequest (accepted : List (Entry I R P)) (q : Request I R P) :=
  plan.choose accepted q.id q.choices []

private theorem choose_spec (accepted : List (Entry I R P)) (id : I)
    (choices : List (Visit R P)) (rev : List (Issue I R)) :
    let d := plan.choose accepted id choices rev
    d.id = id ∧
    d.chosen = choices.find? (fun v => (plan.issue accepted id v).isNone) ∧
    d.skipped = rev.reverse ++
      (choices.takeWhile fun v => (plan.issue accepted id v).isSome).filterMap
        (plan.issue accepted id) := by
  induction choices generalizing rev with
  | nil => simp [choose]
  | cons v rest ih =>
    cases h : plan.issue accepted id v with
    | none => simp [choose,h]
    | some e => simpa [choose,h,List.find?_cons] using ih (e::rev)

theorem decision_spec (accepted : List (Entry I R P)) (q : Request I R P) :
    let d := plan.decideRequest accepted q
    d.id = q.id ∧
    d.chosen = q.choices.find? (fun v => (plan.issue accepted q.id v).isNone) ∧
    d.skipped = (q.choices.takeWhile fun v => (plan.issue accepted q.id v).isSome).filterMap
      (plan.issue accepted q.id) := by
  simpa [decideRequest] using plan.choose_spec accepted q.id q.choices []

theorem dropped_iff (accepted : List (Entry I R P)) (q : Request I R P) :
    (plan.decideRequest accepted q).chosen = none ↔
    ∀ v ∈ q.choices, plan.issue accepted q.id v ≠ none := by
  rw [(plan.decision_spec accepted q).2.1]
  simp [List.find?_eq_none]

def frozen (entries : List (Entry I R P)) :=
  entries.filter fun a => a.2.slot.start < plan.fromTick

def Valid (entries : List (Entry I R P)) : Prop :=
  entries.Pairwise fun a b => plan.compatible a b

instance (entries : List (Entry I R P)) : Decidable (plan.Valid entries) := by
  unfold Valid
  infer_instance

def place (accepted : List (Entry I R P)) (q : Request I R P) :
    Change (List (Entry I R P)) (Decision I R P) :=
  let d := plan.decideRequest accepted q
  match d.chosen with
  | none => ⟨accepted,[d]⟩
  | some v => ⟨accepted ++ [(q.id,v)],[d]⟩

theorem place_spec (accepted : List (Entry I R P)) (q : Request I R P)
    (ok : plan.Valid accepted) :
    plan.Valid (plan.place accepted q).state ∧
    plan.frozen (plan.place accepted q).state = plan.frozen accepted := by
  cases h : (plan.decideRequest accepted q).chosen with
  | none => simpa [place,h] using ok
  | some v =>
    have eq := (plan.decision_spec accepted q).2.1
    rw [h] at eq
    obtain ⟨time,free⟩ := (plan.issue_none accepted q.id v).mp
      (Option.isNone_iff_eq_none.mp (List.find?_some
        (p := fun w => (plan.issue accepted q.id w).isNone) (a := v) eq.symm))
    simp only [place,h]
    constructor
    · exact List.pairwise_append.mpr ⟨ok,by simp,by simpa using free⟩
    · simp [frozen,Nat.not_lt.mpr time]

/-- Keep entries starting before the cutoff. The caller supplies all future
requests in priority order, including any existing plans to retain. -/
def system (previous : List (Entry I R P)) :
    System (List (Entry I R P)) (Request I R P) (Decision I R P) :=
  ⟨plan.frozen previous,fun s q => some (plan.place s q)⟩

/-- Reject inconsistent history. Each request produces one decision, even
if it has no available choices. -/
def revise (previous : List (Entry I R P)) (requests : List (Request I R P)) :=
  if plan.Valid (plan.frozen previous) then (plan.system previous).replay requests else none

theorem revise_spec {previous : List (Entry I R P)} {requests : List (Request I R P)}
    {out : Change (List (Entry I R P)) (Decision I R P)}
    (run : plan.revise previous requests = some out) :
    plan.Valid out.state ∧ plan.frozen out.state = plan.frozen previous := by
  unfold revise at run
  split at run
  · rename_i valid
    apply (plan.system previous).invariant
      (fun s => plan.Valid s ∧ plan.frozen s = plan.frozen previous) _ _
      ((plan.system previous).run_reachable .start run)
    · exact ⟨valid,by simp [system,frozen,List.filter_filter]⟩
    · intro s q c ih step
      cases step
      obtain ⟨good,same⟩ := plan.place_spec s q ih.1
      exact ⟨good,same.trans ih.2⟩
  · contradiction

/-- Sort by increasing cost, keeping the original order for ties. -/
def Request.prefer (q : Request I R P) (cost : Visit R P → Nat) : Request I R P :=
  {q with choices := q.choices.mergeSort fun a b => cost a ≤ cost b}

def Visit.shift (target : Nat) (v : Visit R P) : Nat :=
  (v.slot.start - target) + (target - v.slot.start)

theorem prefer_minimum (accepted : List (Entry I R P)) (q : Request I R P)
    (cost : Visit R P → Nat) {v : Visit R P}
    (selected : (plan.decideRequest accepted (q.prefer cost)).chosen = some v) :
    v ∈ q.choices ∧ plan.issue accepted q.id v = none ∧
    ∀ w ∈ q.choices, plan.issue accepted q.id w = none → cost v ≤ cost w := by
  rw [(plan.decision_spec accepted (q.prefer cost)).2.1] at selected
  obtain ⟨ok,pre,post,parts,skip⟩ := List.find?_eq_some_iff_append.mp selected
  have sorted : (q.prefer cost).choices.Pairwise (fun a b => cost a ≤ cost b) := by
    have h := List.pairwise_mergeSort (le := fun a b => decide (cost a ≤ cost b))
      (by simp; omega) (by simp; omega) q.choices
    simpa [Request.prefer] using h
  have mem (a : Visit R P) : a ∈ q.choices ↔ a ∈ pre ∨ a = v ∨ a ∈ post := by
    have eq : a ∈ (q.prefer cost).choices ↔ a ∈ q.choices := by
      simp [Request.prefer,List.mem_mergeSort]
    rw [← eq,parts]
    simp
  rw [parts] at sorted
  refine ⟨(mem v).mpr (by simp),Option.isNone_iff_eq_none.mp ok,?_⟩
  intro w inside free
  rcases (mem w).mp inside with past | rfl | later
  · have h := skip w past
    simp [Request.prefer,free] at h
  · exact Nat.le_refl _
  · exact List.rel_of_pairwise_cons (List.pairwise_append.mp sorted).2.1 later

private theorem run_ids (previous : List (Entry I R P)) (requests : List (Request I R P))
    (s : List (Entry I R P)) :
    ∃ out, (plan.system previous).runFrom s requests = some out ∧
      out.signals.map Decision.id = requests.map Request.id := by
  induction requests generalizing s with
  | nil => exact ⟨⟨s,[]⟩,rfl,rfl⟩
  | cons q rest ih =>
    obtain ⟨out,run,ids⟩ := ih (plan.place s q).state
    have step : (plan.system previous).step s q = some (plan.place s q) := rfl
    refine ⟨⟨out.state,(plan.place s q).signals ++ out.signals⟩,
      by simp [System.runFrom,step,run],?_⟩
    simp only [List.map_append,ids,List.map_cons]
    cases h : (plan.decideRequest s q).chosen <;> simp [place,h,(plan.decision_spec s q).1]

theorem revise_iff (previous : List (Entry I R P)) (requests : List (Request I R P)) :
    plan.Valid (plan.frozen previous) ↔ ∃ out, plan.revise previous requests = some out ∧
      out.signals.map Decision.id = requests.map Request.id := by
  constructor
  · intro valid
    rw [revise,ite_eq_left valid]
    exact plan.run_ids previous requests _
  · rintro ⟨out,run,_⟩
    unfold revise at run
    split at run <;> first | assumption | contradiction

end Agenda
end Gamelib
