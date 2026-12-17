import Gamelib.Core.Foundation.Types
import Gamelib.Verification.Cues.Basic

/-! Check one tick and retain responses through their inclusive deadlines. -/

namespace Gamelib

/-- All triggers and outputs of a single tick. A newly triggered response
can occur on this same tick at delay zero. -/
structure CueTick (E K C I : Type) where
  triggers : List (E × K) := []
  outputs : List (Cue E C I) := []
  deriving Repr, DecidableEq

/-- Delays are relative to one trigger. The game clock is absent from the key. -/
structure CueWindow (E K C I : Type) where
  id : E
  kind : K
  age : Nat
  outputs : List (Nat × C × I) := []
  deriving Repr, DecidableEq, Hashable

inductive CueTickIssue (E I : Type) where
  | duplicate (id : E)
  | orphan (index : Nat) (id : E)
  | response (id : E) (issues : List (CueIssue I))
  deriving Repr, DecidableEq

namespace CueWindow
variable {E K C I : Type} (w : CueWindow E K C I)

def trace : Timeline Nat (Cue E C I) :=
  w.outputs.map fun (delay,channel,asset) => ⟨delay,w.id,channel,asset⟩

def plan (program : CueProgram K C I) := program.plan [⟨0,w.id,w.kind⟩]

def pending (program : CueProgram K C I) : Bool :=
  (w.plan program).rules.any fun rule => w.age < rule.trigger.atTime + rule.delay.last

def record [DecidableEq E] (events : List (Cue E C I)) : CueWindow E K C I :=
  {w with outputs := w.outputs ++ events.filterMap fun e =>
    if e.cause == w.id then some (w.age,e.channel,e.asset) else none}

theorem pending_iff (program : CueProgram K C I) :
    w.pending program ↔ ∃ r ∈ program.responses w.kind, w.age < r.delay.last := by
  simp [pending,plan,CueProgram.plan,List.any_eq_true]

end CueWindow

namespace CueTick
variable {E K C I : Type} [DecidableEq E] (tick : CueTick E K C I)
  (previous : List (CueWindow E K C I))

def windows : List (CueWindow E K C I) :=
  let older := previous.map fun w => {w with age := w.age+1}
  let new := tick.triggers.map fun (id,kind) => (⟨id,kind,0,[]⟩ : CueWindow E K C I)
  (older ++ new).map fun w => w.record tick.outputs

variable (program : CueProgram K C I)

/-- Drop a window only after checking its last inclusive tick. -/
@[inline] def retain := (tick.windows previous).filter (·.pending program)

theorem retain_iff (w : CueWindow E K C I) :
    w ∈ tick.retain previous program ↔ w ∈ tick.windows previous ∧
      ∃ r ∈ program.responses w.kind, w.age < r.delay.last := by
  simp only [retain,List.mem_filter,CueWindow.pending_iff]

variable [DecidableEq C] [DecidableEq I]

private def checkWindow (closed : Bool) (w : CueWindow E K C I) : Option (CueTickIssue E I) :=
  let issues := (w.plan program).recordingIssues ⟨w.age,w.trace,closed⟩
  if issues.isEmpty then none else some (.response w.id issues)

private def duplicate : List E → Option E
  | [] => none
  | i :: rest => if i ∈ rest then some i else duplicate rest

private theorem duplicate_none (ids : List E) : duplicate ids = none ↔ ids.Nodup := by
  induction ids with
  | nil => simp [duplicate]
  | cons i ids ih => by_cases h : i ∈ ids <;> simp [duplicate,h,ih]

private def validate (active : List (CueWindow E K C I)) (closed : Bool) :
    Option (CueTickIssue E I) :=
  let ids := active.map CueWindow.id
  match duplicate ids with
  | some id => some (.duplicate id)
  | none =>
    match tick.outputs.zipIdx.find? (fun (c,_) => !ids.contains c.cause) with
    | some (c,i) => some (.orphan i c.cause)
    | none => active.findSome? (checkWindow program closed)

/-- Check the current tick before discarding expired windows. Set closed
on the last tick to report unfinished response windows. -/
@[inline] def check (closed : Bool := false) :=
  tick.validate program (tick.windows previous) closed

private def duplicates : List E → List E
  | [] => []
  | i :: rest => if i ∈ rest then i :: duplicates rest else duplicates rest

private theorem duplicates_head (ids : List E) : (duplicates ids).head? = duplicate ids := by
  induction ids with
  | nil => rfl
  | cons i rest ih => by_cases h : i ∈ rest <;> simp [duplicates,duplicate,h,ih]

private theorem mem_duplicates (id : E) (ids : List E) :
    id ∈ duplicates ids ↔ 1 < ids.count id := by
  induction ids with
  | nil => simp [duplicates]
  | cons i rest ih =>
    by_cases eq : i = id
    · subst i
      by_cases h : id ∈ rest
      · simp [duplicates,h,List.count_pos_iff.mpr h]
      · simp [duplicates,h,ih,List.count_eq_zero_of_not_mem h]
    · by_cases h : i ∈ rest <;> simp [duplicates,h,ih,eq,Ne.symm eq]

private def activeIssues (active : List (CueWindow E K C I)) (closed : Bool) :
    List (CueTickIssue E I) :=
  let ids := active.map CueWindow.id
  let repeated := duplicates ids
  let orphans := tick.outputs.zipIdx.filter fun (c,_) => !ids.contains c.cause
  let unique := active.filter fun w => !repeated.contains w.id
  repeated.map CueTickIssue.duplicate ++
    orphans.map (fun (c,i) => .orphan i c.cause) ++
    unique.filterMap (checkWindow program closed)

/-- Report each repeated ID with a later occurrence, then orphan outputs
in source order and failed responses in window order. Skip responses whose
IDs are ambiguous because their outputs cannot be attributed uniquely. -/
@[inline] def issues (closed : Bool := false) : List (CueTickIssue E I) :=
  tick.activeIssues program (tick.windows previous) closed

theorem issues_head (closed : Bool) :
    (tick.issues previous program closed).head? = tick.check previous program closed := by
  let ids := (tick.windows previous).map CueWindow.id
  unfold issues activeIssues check validate
  dsimp only
  rw [List.head?_append,List.head?_append,List.head?_map,duplicates_head,
    List.head?_map,List.head?_filter,List.head?_filterMap]
  cases h : duplicate ids with
  | some i => rfl
  | none =>
    have empty := List.head?_eq_none_iff.mp ((duplicates_head ids).trans h)
    dsimp [ids] at empty
    rw [empty]
    cases tick.outputs.zipIdx.find? (fun (c,_) => !ids.contains c.cause) <;> simp
    rw [List.filter_eq_self.mpr (by simp)]

theorem issues_empty_iff (closed : Bool) :
    tick.issues previous program closed = [] ↔ tick.check previous program closed = none := by
  rw [← List.head?_eq_none_iff,issues_head]

theorem duplicate_mem_issues (closed : Bool) (id : E) :
    .duplicate id ∈ tick.issues previous program closed ↔
      1 < ((tick.windows previous).map CueWindow.id).count id := by
  simp [issues,activeIssues,List.mem_filterMap,checkWindow,mem_duplicates]

theorem orphan_mem_issues (closed : Bool) (index : Nat) (id : E) :
    .orphan index id ∈ tick.issues previous program closed ↔
      (∃ c, tick.outputs[index]? = some c ∧ c.cause = id) ∧
        id ∉ (tick.windows previous).map CueWindow.id := by
  have indexed (a : Cue E C I) (i : Nat) : (a,i) ∈ tick.outputs.zipIdx ↔
      tick.outputs[i]? = some a := by
    simp [List.mem_iff_getElem?]
    grind
  simp [issues,activeIssues,List.mem_filterMap,checkWindow,indexed]
  grind

theorem response_mem_issues (closed : Bool) (id : E) (errors : List (CueIssue I)) :
    .response id errors ∈ tick.issues previous program closed ↔
      ((tick.windows previous).map CueWindow.id).count id ≤ 1 ∧ errors ≠ [] ∧
      ∃ w ∈ tick.windows previous, w.id = id ∧
        (w.plan program).recordingIssues ⟨w.age,w.trace,closed⟩ = errors := by
  simp [issues,activeIssues,List.mem_filterMap,checkWindow,mem_duplicates]
  grind

theorem check_iff (closed : Bool) :
    tick.check previous program closed = none ↔
      let active := tick.windows previous
      let ids := active.map CueWindow.id
      ids.Nodup ∧ (∀ c ∈ tick.outputs, c.cause ∈ ids) ∧
        ∀ w ∈ active, (w.plan program).recordingIssues ⟨w.age,w.trace,closed⟩ = [] := by
  let active := tick.windows previous
  let ids := active.map CueWindow.id
  have coverage :
      tick.outputs.zipIdx.find? (fun (c,_) => !ids.contains c.cause) = none ↔
        ∀ c ∈ tick.outputs, c.cause ∈ ids := by
    rw [List.find?_eq_none]
    simp [List.mem_iff_getElem?]
    grind
  have clean (w : CueWindow E K C I) : checkWindow program closed w = none ↔
      (w.plan program).recordingIssues ⟨w.age,w.trace,closed⟩ = [] := by simp [checkWindow]
  unfold check validate
  dsimp only
  rw [← duplicate_none,← coverage]
  cases duplicate ids <;> cases tick.outputs.zipIdx.find? (fun (c,_) => !ids.contains c.cause) <;>
    simp [List.findSome?_eq_none_iff,clean]

/-- Every discarded window on a successful tick satisfies the closed plan. -/
theorem retired_accepts {closed : Bool} (ok : tick.check previous program closed = none)
    {w : CueWindow E K C I} (active : w ∈ tick.windows previous)
    (retired : w ∉ tick.retain previous program) :
    (w.plan program).accepts w.age w.trace := by
  have clean := ((tick.check_iff previous program closed).mp ok).2.2 w active
  have deadlines : ∀ r ∈ (w.plan program).rules, r.trigger.atTime + r.delay.last ≤ w.age := by
    have done : ¬w.pending program := fun h => retired (List.mem_filter.mpr ⟨active,h⟩)
    simpa [CueWindow.pending,List.any_eq_true] using done
  simpa [CuePlan.recordingIssues,CuePlan.liveIssues_closed _ deadlines,CuePlan.issues_iff] using clean

end CueTick

end Gamelib
