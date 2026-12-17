import Gamelib.Verification.Assignment.Basic
import Gamelib.Time.Agenda
import Gamelib.Verification.Assignment.Optimization.Minimum
import Gamelib.Verification.Assignment.Components

namespace Gamelib.Agenda

/-- A missing cancellation price makes a request mandatory. By default,
each cancellation costs one and all placements are free. -/
structure Policy (I R P : Type) where
  cancel : I → Option Nat := fun _ => some 1
  cost : I → Visit R P → Nat := fun _ _ => 0

abbrev Pick (I R P : Type) := I × Option (Visit R P)

variable {I R P : Type} (plan : Agenda R P)

def placement (pick : Pick I R P) : Option (Entry I R P) :=
  pick.2.map (pick.1,·)

def Policy.charge (policy : Policy I R P) (pick : Pick I R P) : Nat :=
  match pick.2 with
  | none => (policy.cancel pick.1).getD 0
  | some v => policy.cost pick.1 v

/-- Replace the editable portion of the previous timetable with the
chosen visits. A cancelled request contributes no entry. -/
def timetable (previous : List (Entry I R P)) (picks : List (Pick I R P)) :=
  plan.frozen previous ++ picks.filterMap placement

variable [DecidableEq I] [DecidableEq R] (previous : List (Entry I R P))
  (policy : Policy I R P)

def options (q : Request I R P) : List (Pick I R P) :=
  (q.choices.filterMap fun v =>
    if (plan.issue (plan.frozen previous) q.id v).isNone then some (q.id,some v) else none) ++
  (if (policy.cancel q.id).isSome then [(q.id,none)] else [])

theorem mem_options (q : Request I R P) (p : Pick I R P) :
    p ∈ plan.options previous policy q ↔ p.1 = q.id ∧
      match p.2 with
      | none => (policy.cancel q.id).isSome = true
      | some v => v ∈ q.choices ∧ plan.fromTick ≤ v.slot.start ∧
          ∀ a ∈ plan.frozen previous, plan.compatible a (q.id,v) := by
  obtain ⟨id,_|v⟩ := p <;> simp [options,List.mem_filterMap,issue_none] <;> grind

private def coexist (x y : Pick I R P) : Bool :=
  (placement x).all fun a => (placement y).all fun b => plan.compatible a b

private theorem coexist_iff (xs : List (Pick I R P)) :
    xs.Pairwise (fun x y => plan.coexist x y) ↔ plan.Valid (xs.filterMap placement) := by
  simp [Valid,List.pairwise_filterMap,coexist,Option.all_eq_true]

private theorem properties {qs : List (Request I R P)} {xs : List (Pick I R P)}
    (h : Assignment.Picks (qs.map (plan.options previous policy)) xs) :
    xs.map Prod.fst = qs.map Request.id ∧
    ∀ b ∈ xs.filterMap placement, plan.fromTick ≤ b.2.slot.start ∧
      ∀ a ∈ plan.frozen previous, plan.compatible a b := by
  induction qs generalizing xs with
  | nil => cases xs <;> simp_all [Assignment.Picks]
  | cons q qs ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨ids,rest⟩ := ih h.2
      obtain ⟨eq,ok⟩ := (plan.mem_options previous policy q x).mp h.1
      refine ⟨by simp [ids,eq],?_⟩
      obtain ⟨id,_|v⟩ := x
      · exact rest
      · change id = q.id at eq
        subst id
        exact List.forall_mem_cons.mpr ⟨ok.2,rest⟩

/-- One allowed pick per request and a conflict-free combined timetable. -/
def Feasible (qs : List (Request I R P)) (xs : List (Pick I R P)) : Prop :=
  Assignment.Picks (qs.map (plan.options previous policy)) xs ∧
  plan.Valid (plan.timetable previous xs)

theorem feasible_spec {qs : List (Request I R P)} {xs : List (Pick I R P)}
    (h : plan.Feasible previous policy qs xs) :
    xs.map Prod.fst = qs.map Request.id ∧
    plan.frozen (plan.timetable previous xs) = plan.frozen previous := by
  obtain ⟨ids,props⟩ := plan.properties previous policy h.1
  have empty : plan.frozen (xs.filterMap placement) = [] := by
    exact List.filter_eq_nil_iff.mpr fun b hb => by simpa using (props b hb).1
  refine ⟨ids,?_⟩
  unfold timetable
  simp [frozen,List.filter_filter] at empty ⊢
  exact empty

private theorem feasible_iff (qs : List (Request I R P)) (xs : List (Pick I R P)) :
    plan.Feasible previous policy qs xs ↔ plan.Valid (plan.frozen previous) ∧
      Assignment.Valid plan.coexist (qs.map (plan.options previous policy)) xs := by
  simp only [Feasible,Assignment.Valid,coexist_iff,timetable,Valid,List.pairwise_append]
  constructor
  · rintro ⟨p,v,t,_⟩
    exact ⟨v,p,t⟩
  · rintro ⟨v,p,t⟩
    exact ⟨p,v,t,fun a ha b hb => (plan.properties previous policy p).2 b hb |>.2 a ha⟩

/-- Search all compatible choices with additive lower bounds. Prefer the
first minimum in request order, trying cancellation after real visits. -/
def optimize (qs : List (Request I R P)) :=
  if plan.Valid (plan.frozen previous) then
    Assignment.minimizeWith plan.coexist (qs.map (plan.options previous policy))
      [] (.additive policy.charge)
  else none

theorem optimize_spec (qs : List (Request I R P)) :
    match plan.optimize previous policy qs with
    | none => ∀ xs, ¬ plan.Feasible previous policy qs xs
    | some (xs,total) => plan.Feasible previous policy qs xs ∧
        total = (xs.map policy.charge).sum ∧
        ∀ ys, plan.Feasible previous policy qs ys → total ≤ (ys.map policy.charge).sum := by
  have spec := Assignment.minimizeWith_spec plan.coexist (qs.map (plan.options previous policy))
    [] (.additive policy.charge) (fun _ => true)
  unfold optimize
  by_cases valid : plan.Valid (plan.frozen previous)
  · rw [ite_eq_left valid]
    cases h : Assignment.minimizeWith plan.coexist (qs.map (plan.options previous policy))
        [] (.additive policy.charge) (fun _ => true) <;> rw [h] at spec <;>
      simpa [feasible_iff,valid,Assignment.Objective.additive] using spec
  · rw [ite_eq_right valid]
    exact fun xs h => valid ((plan.feasible_iff previous policy qs xs).mp h).1

/-- Split independent rows before searching. The returned picks still
follow request order, including interleaved groups. -/
def optimizeGroups (qs : List (Request I R P)) :=
  if plan.Valid (plan.frozen previous) then
    Assignment.minimizeComponents plan.coexist policy.charge
      (qs.map (plan.options previous policy))
  else none

theorem optimizeGroups_spec (qs : List (Request I R P)) :
    match plan.optimizeGroups previous policy qs with
    | none => ∀ xs, ¬ plan.Feasible previous policy qs xs
    | some (xs,total) => plan.Feasible previous policy qs xs ∧
        total = (xs.map policy.charge).sum ∧
        ∀ ys, plan.Feasible previous policy qs ys → total ≤ (ys.map policy.charge).sum := by
  have spec := Assignment.minimizeComponents_spec plan.coexist policy.charge
    (qs.map (plan.options previous policy))
  unfold optimizeGroups
  by_cases valid : plan.Valid (plan.frozen previous)
  · rw [ite_eq_left valid]
    cases h : Assignment.minimizeComponents plan.coexist policy.charge
        (qs.map (plan.options previous policy)) <;> rw [h] at spec <;>
      simpa [feasible_iff,valid] using spec
  · rw [ite_eq_right valid]
    exact fun xs h => valid ((plan.feasible_iff previous policy qs xs).mp h).1

theorem optimizeGroups_cost (qs : List (Request I R P)) :
    (plan.optimizeGroups previous policy qs).map Prod.snd =
    (plan.optimize previous policy qs).map Prod.snd := by
  have a := plan.optimizeGroups_spec previous policy qs
  have b := plan.optimize_spec previous policy qs
  cases x : plan.optimizeGroups previous policy qs <;> rw [x] at a <;>
    cases y : plan.optimize previous policy qs <;> rw [y] at b
  · exact (a _ b.1).elim
  · exact (b _ a.1).elim
  · exact congrArg some (Nat.le_antisymm (b.2.1.symm ▸ a.2.2 _ b.1) (a.2.1.symm ▸ b.2.2 _ a.1))

/-- Return an inclusion-minimal set of incompatible requests. An empty
conflict means the frozen history already contains a contradiction. -/
def isolate (qs : List (Request I R P)) :=
  if plan.Valid (plan.frozen previous) then
    Assignment.conflict plan.coexist (plan.options previous policy) qs
  else some []

theorem isolate_none_iff (qs : List (Request I R P)) :
    plan.isolate previous policy qs = none ↔ ∃ xs, plan.Feasible previous policy qs xs := by
  unfold isolate
  split <;> rename_i h <;>
    simp [Assignment.conflict_none_iff,Assignment.Feasible,feasible_iff,h]

theorem isolate_minimal {qs core : List (Request I R P)}
    (hit : plan.isolate previous policy qs = some core) :
    core.Sublist qs ∧ (∀ xs, ¬ plan.Feasible previous policy core xs) ∧
    ∀ sub, sub.Sublist core → sub.length < core.length →
      ∃ xs, plan.Feasible previous policy sub xs := by
  unfold isolate at hit
  split at hit
  · rename_i valid
    have h := Assignment.conflict_minimal plan.coexist (plan.options previous policy) hit
    simpa [Assignment.Feasible,feasible_iff,valid] using h
  · rename_i bad
    cases hit
    simp [feasible_iff,bad]

omit [DecidableEq I] [DecidableEq R] in
private theorem count_picks (xs : List (Pick I R P)) :
    (xs.map (Policy.charge ({} : Policy I R P))).sum + (xs.filterMap placement).length =
      xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,_|v⟩ := x <;> simp [List.filterMap_cons,placement,Policy.charge] at * <;> omega

/-- Unit cancellation charges and zero visit costs maximize the number
of scheduled visits, regardless of how many alternatives each row has. -/
theorem most_visits {qs : List (Request I R P)} {xs : List (Pick I R P)} {total : Nat}
    (hit : plan.optimize previous {} qs = some (xs,total))
    {ys : List (Pick I R P)} (other : plan.Feasible previous {} qs ys) :
    (ys.filterMap placement).length ≤ (xs.filterMap placement).length := by
  have spec := plan.optimize_spec previous {} qs
  rw [hit] at spec
  obtain ⟨best,eq,le⟩ := spec
  have size (zs : List (Pick I R P)) (h : plan.Feasible previous {} qs zs) :
      zs.length = qs.length := by
    simpa using congrArg List.length (plan.feasible_spec previous {} h).1
  have a := size xs best
  have b := size ys other
  have c := count_picks xs
  have d := count_picks ys
  have e := le ys other
  omega

end Gamelib.Agenda
