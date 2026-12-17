import Gamelib.Time.TimedModifier.Admission

/-! Explain each admission using the original input indices. -/

namespace Gamelib.TimedEffect

variable {K A : Type} [DecidableEq K]

variable (rule : K → Rule)

/-- Indices refer to the original input, starting at zero. -/
inductive Decision where
  | accepted
  | replaced (previous : List Nat)
  | blocked (limit : Nat) (occupants : List Nat)
  deriving Repr, DecidableEq

structure Audit (K A : Type) where
  plan : Plan K (Nat × A)
  entries : List (Nat × Decision)

/-- Explain one admission using the group active immediately before it. -/
def decision (plan : Plan K (Nat × A)) (e : TimedEffect K (Nat × A)) : Decision :=
  let group := (active plan e.slot.start).filter (·.key == e.key)
  match rule e.key with
  | .stack => .accepted
  | .replace => if group.isEmpty then .accepted else .replaced (group.map (·.payload.1))
  | .limit n => if group.length < n then .accepted else .blocked n (group.map (·.payload.1))

theorem blocked_iff (plan : Plan K (Nat × A)) (e : TimedEffect K (Nat × A))
    (n : Nat) (ids : List Nat) :
    decision rule plan e = .blocked n ids ↔
      rule e.key = .limit n ∧ n ≤ count plan e.key e.slot.start ∧
      ids = ((active plan e.slot.start).filter (·.key == e.key)).map (·.payload.1) := by
  cases h : rule e.key <;> simp [decision,h,count] <;> split <;> simp_all <;> grind

theorem replaced_iff (plan : Plan K (Nat × A)) (e : TimedEffect K (Nat × A))
    (ids : List Nat) :
    decision rule plan e = .replaced ids ↔
      rule e.key = .replace ∧ ids ≠ [] ∧
      ids = ((active plan e.slot.start).filter (·.key == e.key)).map (·.payload.1) := by
  unfold decision
  generalize (active plan e.slot.start).filter (·.key == e.key) = group
  cases h : rule e.key <;> cases group <;> simp <;> grind

theorem blocked_unchanged (plan : Plan K (Nat × A)) (e : TimedEffect K (Nat × A))
    {n : Nat} {ids : List Nat} (h : decision rule plan e = .blocked n ids) :
    admit rule plan e = plan := by
  obtain ⟨limit,full,_⟩ := (blocked_iff rule plan e n ids).mp h
  unfold count at full
  simp [admit,limit,Nat.not_lt.mpr full]

/-- Record decisions from a supplied plan in the given order. Callers provide
source indices and put requests in admission order. -/
def decisionsFrom (plan : Plan K (Nat × A)) :
    List (TimedEffect K (Nat × A)) → List (Nat × Decision)
  | [] => []
  | e :: es => (e.payload.1,decision rule plan e) :: decisionsFrom (admit rule plan e) es

/-- Keep the effective bookings and a decision for every request in admission order. -/
def audit (requests : List (TimedEffect K A)) : Audit K A :=
  let xs := numbered requests
  ⟨compile rule xs,decisionsFrom rule [] (xs.mergeSort fun a b => a.slot.start ≤ b.slot.start)⟩

theorem audit_sources (requests : List (TimedEffect K A)) :
    ((audit rule requests).entries.map Prod.fst).Perm (List.range requests.length) := by
  have keys (xs : List (TimedEffect K (Nat × A))) (plan : Plan K (Nat × A)) :
      (decisionsFrom rule plan xs).map Prod.fst = xs.map (·.payload.1) := by
    induction xs generalizing plan with
    | nil => rfl
    | cons e es ih => simp [decisionsFrom,ih]
  simp only [audit,keys]
  apply List.Perm.trans ((List.mergeSort_perm _ _).map _)
  simp [numbered,Function.comp_def,List.zipIdx_map_snd,List.range_eq_range']

theorem audit_entry (requests : List (TimedEffect K A))
    (before after : List (TimedEffect K (Nat × A))) (e : TimedEffect K (Nat × A))
    (order : (numbered requests).mergeSort (fun a b => a.slot.start ≤ b.slot.start) =
      before ++ e :: after) :
    (audit rule requests).entries[before.length]? =
      some (e.payload.1,decision rule (before.foldl (admit rule) []) e) := by
  simp only [audit,order]
  clear order
  generalize ([] : Plan K (Nat × A)) = plan
  induction before generalizing plan with
  | nil => simp [decisionsFrom]
  | cons b bs ih => simp [decisionsFrom,ih]

section Payload
variable {B : Type} (f : A → B)

/-- Changing payloads leaves occupant indices and the admission decision unchanged. -/
theorem decision_map (plan : Plan K (Nat × A)) (e : TimedEffect K (Nat × A)) :
    decision rule (mapPlan (Prod.map id f) plan) (mapPayload (Prod.map id f) e) =
      decision rule plan e := by
  simp [decision,active_mapPlan,List.filter_map,List.map_map,Function.comp_def,mapPayload]

/-- A payload change preserves the entire decision log, including equal-start ties. -/
theorem audit_map (requests : List (TimedEffect K A)) :
    audit rule (requests.map (mapPayload f)) =
      ⟨mapPlan (Prod.map id f) (audit rule requests).plan,(audit rule requests).entries⟩ := by
  let g := Prod.map (id : Nat → Nat) f
  have logs (xs : List (TimedEffect K (Nat × A))) (plan : Plan K (Nat × A)) :
      decisionsFrom rule (mapPlan g plan) (xs.map (mapPayload g)) = decisionsFrom rule plan xs := by
    induction xs generalizing plan with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons,decisionsFrom,admit_map,ih]
      rw [decision_map]
      rfl
  simp only [audit,numbered_map,compile_map]
  rw [← List.map_mergeSort (r := fun a b : TimedEffect K (Nat × A) => decide (a.slot.start ≤ b.slot.start))
    (f := mapPayload g) (s := fun a b : TimedEffect K (Nat × B) => decide (a.slot.start ≤ b.slot.start))
    (fun _ _ _ _ => rfl)]
  congr 1
  exact logs _ []

end Payload

theorem audit_plan (requests : List (TimedEffect K A)) :
    mapPlan Prod.snd (audit rule requests).plan = compile rule requests := by
  simp only [audit,← compile_map,numbered_map_snd]

def Decision.admitted : Decision → Bool
  | .blocked .. => false
  | _ => true

/-- A replacement counts as an admission, even when it ends another effect. -/
def Audit.noBlocks (report : Audit K A) :=
  report.entries.all (fun entry => entry.2.admitted)

theorem decision_admitted_iff (plan : Plan K (Nat × A)) (e : TimedEffect K (Nat × A)) :
    (decision rule plan e).admitted ↔
      ∀ n, rule e.key = .limit n → count plan e.key e.slot.start < n := by
  cases h : rule e.key with
  | stack => simp [decision,h,Decision.admitted]
  | replace => simp [decision,h]; split <;> rfl
  | limit n => simp [decision,h,count]; split <;> simp_all [Decision.admitted]

/-- Look up the original zero-based input index, including blocked and replaced
requests. For a manually assembled log with duplicate indices, take the first. -/
def Audit.decision? (report : Audit K A) (source : Nat) :=
  report.entries.lookup source

theorem audit_decision?_eq_some_iff (requests : List (TimedEffect K A)) (source : Nat)
    (result : Decision) :
    (audit rule requests).decision? source = some result ↔
      (source,result) ∈ (audit rule requests).entries := by
  rw [Audit.decision?,List.lookup_eq_some_iff,List.mem_iff_append]
  constructor
  · rintro ⟨xs,ys,eq,_⟩
    exact ⟨xs,ys,eq⟩
  · rintro ⟨xs,ys,eq⟩
    have unique := (audit_sources rule requests).nodup_iff.mpr List.nodup_range
    rw [eq,List.map_append,List.map_cons,List.nodup_append] at unique
    refine ⟨xs,ys,eq,fun p mem => ?_⟩
    exact bne_iff_ne.mpr (Ne.symm (unique.2.2 _ (List.mem_map_of_mem mem) _ (by simp)))

theorem audit_decision?_eq_none_iff (requests : List (TimedEffect K A)) (source : Nat) :
    (audit rule requests).decision? source = none ↔ requests.length ≤ source := by
  rw [Audit.decision?,List.lookup_eq_none_iff,← Nat.not_lt,← List.mem_range,
    ← (audit_sources rule requests).mem_iff]
  simp [List.mem_map]
  exact ⟨fun h d mem => h source d mem rfl,fun h _ d mem eq => h d (eq.symm ▸ mem)⟩

/-- The decision at a source index uses exactly the bookings admitted before
that request in stable start order. -/
theorem audit_decision?_of_order (requests : List (TimedEffect K A))
    (before after : List (TimedEffect K (Nat × A))) (e : TimedEffect K (Nat × A))
    (order : (numbered requests).mergeSort (fun a b => a.slot.start ≤ b.slot.start) =
      before ++ e :: after) :
    (audit rule requests).decision? e.payload.1 =
      some (decision rule (before.foldl (admit rule) []) e) :=
  (audit_decision?_eq_some_iff rule requests _ _).mpr
    (List.mem_of_getElem? (audit_entry rule requests before after e order))

/-- First rejection in admission order. Ties in start time retain input order. -/
def Audit.firstBlocked? (report : Audit K A) :=
  report.entries.find? fun entry => !entry.2.admitted

omit [DecidableEq K] in
theorem Audit.firstBlocked?_eq_none_iff (report : Audit K A) :
    report.firstBlocked? = none ↔ report.noBlocks := by
  simp [firstBlocked?,List.find?_eq_none,noBlocks,List.all_eq_true]

omit [DecidableEq K] in
theorem Audit.firstBlocked?_eq_some_iff (report : Audit K A) (entry : Nat × Decision) :
    report.firstBlocked? = some entry ↔
      (∃ limit occupants, entry.2 = .blocked limit occupants) ∧
      ∃ before after, report.entries = before ++ entry :: after ∧
        ∀ earlier ∈ before, earlier.2.admitted := by
  rw [firstBlocked?,List.find?_eq_some_iff_append]
  cases entry with
  | mk i d => cases d <;> simp [Decision.admitted]

end Gamelib.TimedEffect
