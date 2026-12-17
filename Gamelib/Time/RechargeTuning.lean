import Gamelib.Logic.Bands.Basic
import Gamelib.Time.RechargePeriod

namespace Gamelib.Recharge

inductive Expectation where
  | acceptAll
  | rejectSome
  | rejectNext (next : Request)
  deriving Repr, DecidableEq

/-- Each trial starts with a full pool. Trials can share a period across modes
and capacities. For rejectNext the listed requests must all succeed. -/
structure Trial where
  label : String
  mode : Mode
  capacity : Nat
  requests : List Request
  expect : Expectation
  deriving Repr, DecidableEq

private def positivePeriods : Band Unit := ⟨"period",1,none,()⟩

namespace Trial
variable (t : Trial)

def passes (rs : List Request) (period : Nat) (pos : 0 < period) : Prop :=
  let p : Recharge := ⟨t.capacity,period,pos⟩
  (match t.mode with
   | .serial => (p.full.run rs).2
   | .parallel => (p.parallelFull.run rs).2) = []

theorem passes_iff (rs : List Request) (period : Nat) (pos : 0 < period) :
    t.passes rs period pos ↔ t.mode.required rs period pos ≤ t.capacity := by
  let pool : Recharge := ⟨t.capacity,period,pos⟩
  simp only [passes,Mode.required]
  cases t.mode
  · exact minimumCapacity_spec pool rs
  · exact Parallel.minimumCapacity_spec pool rs

def Satisfied (period : Nat) (pos : 0 < period) : Prop :=
  match t.expect with
  | .acceptAll => t.passes t.requests period pos
  | .rejectSome => ¬ t.passes t.requests period pos
  | .rejectNext r =>
    t.passes t.requests period pos ∧ ¬ t.passes (t.requests ++ [r]) period pos

private def bound (rs : List Request) (accept : Bool) : Band Unit :=
  let edge := t.mode.periodLimit t.capacity rs
  let make := fun a b => (⟨t.label,a,b,()⟩ : Band Unit)
  match edge, accept with
  | .impossible, true | .unbounded, false => make 1 (some 1)
  | .impossible, false | .unbounded, true => make 1 none
  | .through n, true => make 1 (some (n+1))
  | .through n, false => make (n+1) none

private theorem bound_spec (rs : List Request) (accept : Bool) (period : Nat) (pos : 0 < period) :
    (t.bound rs accept).accepts period ↔
      if accept then t.passes rs period pos else ¬ t.passes rs period pos := by
  have eq : (t.mode.periodLimit t.capacity rs).allows period ↔ t.passes rs period pos :=
    t.mode.allows_iff rs ⟨t.capacity,period,pos⟩
  unfold bound
  rw [← eq]
  cases t.mode.periodLimit t.capacity rs <;> cases accept <;>
    simp [Band.accepts,PeriodLimit.allows,pos] <;> omega

private def compile (edge : List Request → Bool → Band Unit) : Band Unit :=
  match t.expect with
  | .acceptAll => edge t.requests true
  | .rejectSome => edge t.requests false
  | .rejectNext r => (edge t.requests true).intersect (edge (t.requests ++ [r]) false)

private theorem compile_spec (edge : List Request → Bool → Band Unit)
    (candidate capacity period : Nat) (pos : 0 < period)
    (correct : ∀ rs accept, (edge rs accept).accepts candidate ↔
      if accept then ({t with capacity} : Trial).passes rs period pos
      else ¬ ({t with capacity} : Trial).passes rs period pos) :
    (t.compile edge).accepts candidate ↔ ({t with capacity} : Trial).Satisfied period pos := by
  simp only [compile,Satisfied]
  cases t.expect <;> simp [Band.intersect_accepts,correct] <;> rfl

/-- A trial's positive integer periods, with an exclusive upper endpoint.
An empty band represents an impossible trial. -/
def periods := t.compile t.bound

theorem periods_spec (period : Nat) (pos : 0 < period) :
    t.periods.accepts period ↔ t.Satisfied period pos :=
  t.compile_spec t.bound period t.capacity period pos (fun rs accept => t.bound_spec rs accept period pos)

private def stock (period : Nat) (pos : 0 < period) (rs : List Request) (accept : Bool) : Band Unit :=
  let needed := t.mode.required rs period pos
  if accept then ⟨t.label,needed,none,()⟩ else ⟨t.label,0,some needed,()⟩

/-- Replace the trial's capacity with a variable while fixing the recharge period. -/
def capacities (period : Nat) (pos : 0 < period := by decide) :=
  t.compile (t.stock period pos)

theorem capacities_spec (period : Nat) (pos : 0 < period) (capacity : Nat) :
    (t.capacities period pos).accepts capacity ↔ ({t with capacity} : Trial).Satisfied period pos := by
  apply t.compile_spec (t.stock period pos)
  intro rs accept
  have ok := ({t with capacity} : Trial).passes_iff rs period pos
  cases accept <;> simp [stock,Band.accepts,ok] <;> omega

end Trial

/-- All positive periods meeting every trial. The stop tick is exclusive.
With no trials every positive period works. -/
def tune (trials : List Trial) := positivePeriods.common (trials.map Trial.periods)

theorem tune_spec (trials : List Trial) :
    match tune trials with
    | none => ∀ n (pos : 0 < n), ¬ ∀ t ∈ trials, t.Satisfied n pos
    | some out => 0 < out.first ∧ out.accepts out.first ∧ ¬ out.accepts 0 ∧
        ∀ n (pos : 0 < n), out.accepts n ↔ ∀ t ∈ trials, t.Satisfied n pos := by
  have spec := positivePeriods.common_spec (trials.map Trial.periods)
  unfold tune
  cases h : positivePeriods.common (trials.map Trial.periods) <;> rw [h] at spec
  · intro n pos all
    exact spec n ⟨by simp [positivePeriods,Band.accepts]; exact decide_eq_true pos,
      List.forall_mem_map.mpr fun t m => (t.periods_spec n pos).mpr (all t m)⟩
  · rename_i out
    obtain ⟨first,_,_,good⟩ := spec
    have pos := ((good _).mp first).1
    simp [positivePeriods,Band.accepts] at pos
    refine ⟨of_decide_eq_true pos,first,fun z => ?_,fun n hn => ?_⟩
    · have bad := ((good 0).mp z).1
      simp [positivePeriods,Band.accepts] at bad
    · rw [good,List.forall_mem_map]
      have start : positivePeriods.accepts n := by simp [positivePeriods,Band.accepts]; exact decide_eq_true hn
      simp only [start,true_and,Trial.periods_spec _ n hn]

private def allCapacities : Band Unit := ⟨"capacity",0,none,()⟩

/-- Fit one capacity across all trials at a fixed period. The candidate
replaces every trial's original capacity. Zero is a valid candidate. -/
def tuneCapacity (period : Nat) (trials : List Trial) (pos : 0 < period := by decide) :=
  allCapacities.common (trials.map fun t => t.capacities period pos)

theorem tuneCapacity_spec (period : Nat) (trials : List Trial) (pos : 0 < period) :
    match tuneCapacity period trials pos with
    | none => ∀ n, ¬ ∀ t ∈ trials, ({t with capacity := n} : Trial).Satisfied period pos
    | some out => out.accepts out.first ∧ ∀ n, out.accepts n ↔
        ∀ t ∈ trials, ({t with capacity := n} : Trial).Satisfied period pos := by
  have spec := allCapacities.common_spec (trials.map fun t => t.capacities period pos)
  unfold tuneCapacity
  cases h : allCapacities.common (trials.map fun t => t.capacities period pos) <;> rw [h] at spec
  · intro n ok
    exact spec n ⟨by simp [allCapacities,Band.accepts],
      List.forall_mem_map.mpr fun t m => (t.capacities_spec period pos n).mpr (ok t m)⟩
  · refine ⟨spec.1,fun n => ?_⟩
    rw [spec.2.2.2,List.forall_mem_map]
    have start : allCapacities.accepts n := by simp [allCapacities,Band.accepts]
    simp only [start,true_and,Trial.capacities_spec]

namespace Mode
variable (mode : Mode) (p : Recharge)

/-- Stop at the first rejection from a full pool. -/
def first? (rs : List Request) :=
  match mode with
  | .serial => firstRejection State.advance State.spend? State.available State.waitFor p.full 0 rs
  | .parallel => firstRejection Parallel.advance Parallel.spend? Parallel.available
      Parallel.waitFor p.parallelFull 0 rs

theorem first?_eq (rs : List Request) :
    mode.first? p rs =
      (match mode with
       | .serial => (p.full.run rs).2
       | .parallel => (p.parallelFull.run rs).2).head? := by
  cases mode <;> simp only [first?,firstRejection_eq,State.run,Parallel.run]

theorem first?_last_iff (rs : List Request) (r : Request) :
    (mode.first? p (rs ++ [r])).map Rejection.index = some rs.length ↔
      mode.first? p rs = none ∧ mode.first? p (rs ++ [r]) ≠ none := by
  cases mode
  · simpa only [first?,Nat.zero_add] using firstRejection_last_iff State.advance State.spend?
      State.available State.waitFor p.full 0 rs r
  · simpa only [first?,Nat.zero_add] using firstRejection_last_iff Parallel.advance Parallel.spend?
      Parallel.available Parallel.waitFor p.parallelFull 0 rs r

end Mode

namespace Trial
variable (t : Trial)

/-- Include the extra attempt when the trial requires a specific first rejection. -/
def script :=
  match t.expect with
  | .rejectNext next => t.requests ++ [next]
  | _ => t.requests

def observed (period : Nat) (pos : 0 < period := by decide) :=
  t.mode.first? ⟨t.capacity,period,pos⟩ t.script

def agrees (actual : Option Rejection) : Bool :=
  match t.expect with
  | .acceptAll => actual.isNone
  | .rejectSome => actual.isSome
  | .rejectNext _ => actual.map Rejection.index == some t.requests.length

theorem agrees_iff (period : Nat) (pos : 0 < period) :
    t.agrees (t.observed period pos) ↔ t.Satisfied period pos := by
  let pool : Recharge := ⟨t.capacity,period,pos⟩
  have eq (rs : List Request) : t.mode.first? pool rs = none ↔ t.passes rs period pos := by
    rw [Mode.first?_eq,List.head?_eq_none_iff]
    rfl
  unfold agrees observed script Satisfied
  cases t.expect with
  | acceptAll => exact Option.isNone_iff_eq_none.trans (eq _)
  | rejectSome => exact Option.isSome_iff_ne_none.trans (not_congr (eq _))
  | rejectNext r =>
    rw [beq_iff_eq,Mode.first?_last_iff]
    exact and_congr (eq _) (not_congr (eq _))

end Trial

/-- Keep failing trials in input order. A missing observation means every
attempt succeeded even though the trial required a rejection. -/
def audit (period : Nat) (trials : List Trial) (pos : 0 < period := by decide) :=
  trials.filterMap fun t =>
    let actual := t.observed period pos
    if t.agrees actual then none else some (t,actual)

theorem mem_audit (period : Nat) (trials : List Trial) (pos : 0 < period)
    (t : Trial) (actual : Option Rejection) :
    (t,actual) ∈ audit period trials pos ↔
      t ∈ trials ∧ ¬ t.Satisfied period pos ∧ actual = t.observed period pos := by
  rw [audit,List.mem_filterMap,← Trial.agrees_iff]
  constructor
  · rintro ⟨u,m,h⟩
    dsimp only at h
    split at h
    · contradiction
    · rename_i bad
      cases h
      exact ⟨m,bad,rfl⟩
  · rintro ⟨m,bad,rfl⟩
    exact ⟨t,m,by simp [bad]⟩

theorem audit_empty_iff (period : Nat) (trials : List Trial) (pos : 0 < period) :
    audit period trials pos = [] ↔ ∀ t ∈ trials, t.Satisfied period pos := by
  simp [audit,List.filterMap_eq_nil_iff,← Trial.agrees_iff]

/-- Check a candidate period against the original capacities of all trials. -/
theorem tune_iff_audit (period : Nat) (trials : List Trial) (pos : 0 < period) :
    (tune trials).any (fun b => b.accepts period) ↔ audit period trials pos = [] := by
  rw [audit_empty_iff]
  have spec := tune_spec trials
  cases h : tune trials <;> rw [h] at spec
  · exact iff_of_false (by simp) (spec period pos)
  · exact spec.2.2.2 period pos

/-- Check the same candidate pool in every trial, keeping each trial's mode. -/
def auditPool (p : Recharge) (trials : List Trial) :=
  audit p.period (trials.map fun t => {t with capacity := p.capacity}) p.positive

theorem auditPool_empty_iff (p : Recharge) (trials : List Trial) :
    auditPool p trials = [] ↔ ∀ t ∈ trials,
      ({t with capacity := p.capacity} : Trial).Satisfied p.period p.positive := by
  rw [auditPool,audit_empty_iff,List.forall_mem_map]

end Gamelib.Recharge
