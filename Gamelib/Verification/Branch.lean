import Gamelib.Logic.Decision
import Gamelib.Verification.Reachability

namespace Gamelib
namespace System
variable {S A E : Type} (m : System S A E) (test : S → A → Change S E → Bool)

section Measurements
variable {V : Type} (base : V) (score : S → A → Change S E → V)

/-- Pair the game state with the last accepted transition's score. The empty path scores base. -/
def measureSteps : System (S × V) A E where
  initial := (m.initial,base)
  step x a := (m.step x.1 a).map fun c => ⟨(c.state,score x.1 a c),c.signals⟩

theorem measureSteps_replay {path : List A} {out : Change (S × V) E}
    (h : (m.measureSteps base score).replay path = some out) :
    m.replay path = some ⟨out.state.1,out.signals⟩ := by
  suffices ∀ s, (m.measureSteps base score).runFrom s path = some out →
      m.runFrom s.1 path = some ⟨out.state.1,out.signals⟩ from this _ h
  clear h
  induction path generalizing out with
  | nil => intro s h; simp [runFrom] at h; subst out; rfl
  | cons a rest ih =>
    intro s h
    cases step : m.step s.1 a with
    | none => simp [runFrom,measureSteps,step] at h
    | some c =>
      let next := (c.state,score s.1 a c)
      have eq : (m.measureSteps base score).step s a = some ⟨next,c.signals⟩ := by simp [measureSteps,step,next]
      cases tail : (m.measureSteps base score).runFrom next rest with
      | none => simp [runFrom,eq,tail] at h
      | some last =>
        simp [runFrom,eq,tail] at h
        subst out
        have run : m.runFrom c.state rest = _ := ih _ tail
        simp [runFrom,step,run]

private theorem liftMeasured {path : List A} {out : Change S E}
    (h : m.replay path = some out) :
    ∃ b, (m.measureSteps base score).replay path = some ⟨(out.state,b),out.signals⟩ := by
  suffices ∀ s, m.runFrom s.1 path = some out →
      ∃ b, (m.measureSteps base score).runFrom s path = some ⟨(out.state,b),out.signals⟩ from
    this (m.initial,base) h
  clear h
  induction path generalizing out with
  | nil => intro s h; simp [runFrom] at h; subst out; exact ⟨s.2,rfl⟩
  | cons a rest ih =>
    intro s h
    cases step : m.step s.1 a with
    | none => simp [runFrom,step] at h
    | some c =>
      cases tail : m.runFrom c.state rest with
      | none => simp [runFrom,step,tail] at h
      | some last =>
        simp [runFrom,step,tail] at h
        subst out
        obtain ⟨b,run⟩ := ih (c.state,score s.1 a c) tail
        have eq : (m.measureSteps base score).step s a =
            some ⟨(c.state,score s.1 a c),c.signals⟩ := by simp [measureSteps,step]
        exact ⟨b,by simp [runFrom,eq,run]⟩

theorem measureSteps_iff (actions path : List A) (goal : V → Bool) :
    (m.measureSteps base score).Reaches actions (fun x => goal x.2) path ↔
      (∀ a ∈ path, a ∈ actions) ∧ ((path = [] ∧ goal base) ∨ ∃ prior a before out,
        path = prior ++ [a] ∧ m.replay prior = some before ∧
        m.step before.state a = some out ∧ goal (score before.state a out)) := by
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨out,run,yes⟩
    rw [← List.reverse_reverse path] at run ⊢
    generalize revEq : path.reverse = rev at run ⊢
    cases rev with
    | nil =>
      simp [replay,runFrom] at run
      subst out
      exact Or.inl ⟨rfl,yes⟩
    | cons a rest =>
      right
      rw [List.reverse_cons,replay,run_append] at run
      cases first : (m.measureSteps base score).replay rest.reverse with
      | none => unfold replay at first; simp [first] at run
      | some before =>
        have original := m.measureSteps_replay base score first
        unfold replay at first
        cases step : m.step before.state.1 a with
        | none =>
          have eq : (m.measureSteps base score).step before.state a = none := by simp [measureSteps,step]
          simp [first,runFrom,eq] at run
        | some c =>
          have eq : (m.measureSteps base score).step before.state a =
              some ⟨(c.state,score before.state.1 a c),c.signals⟩ := by simp [measureSteps,step]
          simp [first,runFrom,eq] at run
          subst out
          exact ⟨rest.reverse,a,_,c,by simp,original,step,yes⟩
  · rintro (⟨rfl,yes⟩ | ⟨prior,a,before,out,rfl,first,step,yes⟩)
    · exact ⟨_,rfl,yes⟩
    obtain ⟨b,pre⟩ := m.liftMeasured base score first
    have eq : (m.measureSteps base score).step (before.state,b) a =
        some ⟨(out.state,score before.state a out),out.signals⟩ := by simp [measureSteps,step]
    unfold replay at pre ⊢
    exact ⟨⟨(out.state,score before.state a out),before.signals ++ out.signals⟩,by
      simp [run_append,pre,runFrom,eq],yes⟩

/-- The empty path takes the initial measurement. Otherwise score only the final step. -/
def StepScore (actions : List A) (value : V) (path : List A) : Prop :=
  (∀ a ∈ path, a ∈ actions) ∧ ((path = [] ∧ base = value) ∨ ∃ prior a before out,
    path = prior ++ [a] ∧ m.replay prior = some before ∧
    m.step before.state a = some out ∧ score before.state a out = value)

theorem stepScore_iff_inspectLast (actions : List A) (value : V) (path : List A) :
    m.StepScore base score actions value path ↔
      (∀ a ∈ path, a ∈ actions) ∧ m.inspectLast base score path = some value := by
  unfold StepScore
  apply and_congr_right
  intro _
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨prior,a,before,out,rfl,run,step,rfl⟩)
    · rfl
    · simp [inspectLast_append,run,step]
  · intro hit
    rw [← List.reverse_reverse path] at hit ⊢
    generalize path.reverse = xs at hit ⊢
    cases xs with
    | nil => exact Or.inl ⟨rfl,Option.some.inj hit⟩
    | cons a rest =>
      rw [List.reverse_cons,inspectLast_append] at hit
      simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
      obtain ⟨before,run,out,step,eq⟩ := hit
      exact Or.inr ⟨rest.reverse,a,before,out,List.reverse_cons,run,step,eq⟩

variable [DecidableEq V] [LE V] [DecidableLE V]

def StepPeakSpec (actions : List A) (limit : Nat) : PeakResult V A → Prop
  | .exact value path =>
    RouteResult.Spec (m.StepScore base score actions value) limit (.found path) ∧
    ∀ other xs, m.StepScore base score actions other xs → other ≤ value
  | .throughLimit value path =>
    RouteResult.Spec (m.StepScore base score actions value) limit (.found path) ∧
    ∀ other xs, xs.length ≤ limit → m.StepScore base score actions other xs → other ≤ value
  | .invalidCertificate => True

omit [LE V] [DecidableLE V] in
private theorem stepScore_iff (actions : List A) (value : V) (path : List A) :
    (m.measureSteps base score).Reaches actions (fun x => decide (x.2 = value)) path ↔
      m.StepScore base score actions value path := by
  simpa [StepScore] using m.measureSteps_iff base score actions path (fun x => decide (x = value))

variable [BEq S] [Hashable S] [Hashable V] [DecidableEq A]

/-- Maximize a transition score in a total order. The limit counts the scored step.
The search distinguishes arrivals at a state with different scores. -/
def stepPeak (actions : List A) (limit : Nat) : PeakResult V A :=
  (m.measureSteps base score).peak actions limit Prod.snd

theorem stepPeak_sound [LawfulBEq S] (actions : List A) (limit : Nat) :
    m.StepPeakSpec base score actions limit (m.stepPeak base score actions limit) := by
  have result := (m.measureSteps base score).peak_sound actions limit Prod.snd
  unfold stepPeak
  cases h : (m.measureSteps base score).peak actions limit Prod.snd <;> rw [h] at result
  case invalidCertificate => trivial
  case exact value path =>
    refine ⟨result.1.transfer (m.stepScore_iff base score actions value),?_⟩
    intro other xs ok
    obtain ⟨allowed,out,run,eq⟩ := (m.stepScore_iff base score actions other xs).mpr ok
    rw [← of_decide_eq_true eq]
    exact result.2 xs allowed out run
  case throughLimit value path =>
    refine ⟨result.1.transfer (m.stepScore_iff base score actions value),?_⟩
    intro other xs len ok
    obtain ⟨allowed,out,run,eq⟩ := (m.stepScore_iff base score actions other xs).mpr ok
    rw [← of_decide_eq_true eq]
    exact result.2 xs len allowed out run

/-- With full action coverage an exact peak bounds every enabled step at every reachable state. -/
theorem stepPeak_le [LawfulBEq S] {actions : List A} {limit : Nat} {value : V} {path : List A}
    (hit : m.stepPeak base score actions limit = .exact value path)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (reachable : m.Reachable s) {a : A} {out : Change S E}
    (step : m.step s a = some out) : score s a out ≤ value := by
  have ok := m.stepPeak_sound base score actions limit
  rw [hit] at ok
  obtain ⟨xs,allowed,events,run⟩ := m.covered_trace covers reachable
  apply ok.2 _ (xs ++ [a])
  refine ⟨?_,Or.inr ⟨xs,a,⟨s,events⟩,out,rfl,run,step,rfl⟩⟩
  intro x hx
  rcases List.mem_append.mp hx with left | right
  · exact allowed x left
  · cases List.mem_singleton.mp right
    exact covers s reachable a out step

end Measurements

/-- Remember whether the last accepted input matched a transition predicate. -/
def track : System (S × Bool) A E := m.measureSteps false test

theorem track_replay {path : List A} {out : Change (S × Bool) E}
    (h : (m.track test).replay path = some out) :
    m.replay path = some ⟨out.state.1,out.signals⟩ :=
  m.measureSteps_replay false test h

/-- The final action must execute. Both the setup and the trigger use the supplied actions. -/
def Triggers (actions path : List A) : Prop :=
  (∀ a ∈ path, a ∈ actions) ∧ ∃ prior a before out,
    path = prior ++ [a] ∧ m.replay prior = some before ∧
    m.step before.state a = some out ∧ test before.state a out

theorem track_iff (actions path : List A) :
    (m.track test).Reaches actions Prod.snd path ↔ m.Triggers test actions path := by
  simpa [Triggers,track] using m.measureSteps_iff false test actions path id

variable [BEq S] [Hashable S] [DecidableEq A]

/-- The bound includes the action that triggers the transition. -/
def findTransition (actions : List A) (limit : Nat) : RouteResult A :=
  (m.track test).findRoute actions limit Prod.snd

def TransitionSpec (actions : List A) (limit : Nat) : RouteResult A → Prop :=
  RouteResult.Spec (m.Triggers test actions) limit

theorem findTransition_sound [LawfulBEq S] {actions : List A} {limit : Nat}
    {result : RouteResult A} (h : m.findTransition test actions limit = result) :
    m.TransitionSpec test actions limit result := by
  have ok := (m.track test).findRoute_sound (actions := actions) (goal := Prod.snd)
    (limit := limit) h
  exact RouteResult.Spec.transfer ok (m.track_iff test actions)

section StepIssues

variable {Issue : Type} (issues : S → A → Change S E → List Issue)

/-- Search for the shortest accepted input sequence whose final step has at least one issue.
The inclusive limit counts the failing step. An empty trace cannot report a step issue. -/
def findStepIssues (actions : List A) (limit : Nat) : RouteResult A :=
  m.findTransition (fun s a out => !(issues s a out).isEmpty) actions limit

/-- A witness replays to a nonempty report. Rejected inputs produce no report.
The shortest-path and exclusion guarantees range over the supplied actions. -/
theorem findStepIssues_sound [LawfulBEq S] {actions : List A} {limit : Nat}
    {result : RouteResult A} (h : m.findStepIssues issues actions limit = result) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ report, m.inspectLast [] issues path = some report ∧ report ≠ []) limit result := by
  apply RouteResult.Spec.transfer (m.findTransition_sound
    (fun s a out => !(issues s a out).isEmpty) (actions := actions) (limit := limit) h)
  intro path
  constructor
  · rintro ⟨allowed,prior,a,before,out,rfl,run,step,hit⟩
    exact ⟨allowed,issues before.state a out,by simp [inspectLast_append,run,step],by simpa using hit⟩
  · rintro ⟨allowed,report,run,nonempty⟩
    have score := (m.stepScore_iff_inspectLast [] issues actions report path).mpr ⟨allowed,run⟩
    rcases score.2 with ⟨_,eq⟩ | ⟨prior,a,before,out,eq,pre,step,hit⟩
    · exact absurd eq.symm nonempty
    · exact ⟨allowed,prior,a,before,out,eq,pre,step,by simp [hit,nonempty]⟩

/-- With full action coverage, an unreachable result rules out issues on every
enabled transition from every reachable state. -/
theorem findStepIssues_clear [LawfulBEq S] {actions : List A} {limit : Nat}
    (h : m.findStepIssues issues actions limit = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (reachable : m.Reachable s) {a : A} {out : Change S E}
    (step : m.step s a = some out) : issues s a out = [] := by
  obtain ⟨xs,allowed,events,run⟩ := m.covered_trace covers reachable
  by_cases empty : issues s a out = []
  · exact empty
  exfalso
  apply m.findStepIssues_sound issues h (xs ++ [a])
  refine ⟨?_,issues s a out,?_,empty⟩
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact allowed b hb
    · cases List.mem_singleton.mp hb
      exact covers s reachable a out step
  · simp [inspectLast_append,replay,run,step]

end StepIssues

end System

inductive BranchResult (A : Type) where
  | selected (path : List A)
  | shadowed (path : List A)
  | disabled
  | cutoff
  | unknownRow
  | invalidCertificate
  deriving Repr, DecidableEq

namespace Decision
variable {I O S A E : Type}

def winner (rows : Decision I O) (x : I) : Option Nat :=
  rows.findIdx? (fun r => r.accepts x)

theorem explain_winner {rows : Decision I O} {x : I} {i : Nat} {row : Clause I O}
    (h : rows.winner x = some i) (atRow : rows[i]? = some row) :
    rows.explain x = some (row.label,row.produce x) := by
  unfold winner at h
  simp [explain,List.find?_eq_bind_findIdx?_getElem?,h,atRow]

variable (rows : Decision (S × A) (Change S E))

def selects (i : Nat) (s : S) (a : A) (_ : Change S E) : Bool :=
  rows.winner (s,a) == some i

def matchesRow (i : Nat) (s : S) (a : A) (_ : Change S E) : Bool :=
  rows[i]?.any (·.accepts (s,a))

section
variable (start : S) (actions : List A) (i : Nat)

/-- Row j wins while the later row i also accepts the input. -/
def blocks (i j : Nat) (s : S) (a : A) (c : Change S E) : Bool :=
  j < i && rows.matchesRow i s a c && rows.selects j s a c

/-- Return the index that took priority over row i on the last input.
Earlier overlaps in the same path do not count. -/
def blocker (start : S) (i : Nat) (path : List A) : Option Nat := do
  let a ← path.getLast?
  let before ← (rows.system start).replay path.dropLast
  let row ← rows[i]?
  if row.accepts (before.state,a) then
    let j ← rows.winner (before.state,a)
    if j < i then some j else none
  else none

private theorem blocker_last {prior : List A} {before : Change S E} {a : A} {j : Nat}
    (run : (rows.system start).replay prior = some before) :
    rows.blocker start i (prior ++ [a]) = some j ↔
      j < i ∧ rows[i]?.any (·.accepts (before.state,a)) = true ∧
        rows.winner (before.state,a) = some j := by
  cases atRow : rows[i]? with
  | none => simp [blocker,run,atRow]
  | some row =>
    cases yes : row.accepts (before.state,a) <;>
      cases win : rows.winner (before.state,a) <;>
      simp [blocker,run,atRow,yes,win] <;> grind

/-- The reported row is the actual first match on a playable final step. -/
theorem blocker_iff {path : List A} {j : Nat} (allowed : ∀ a ∈ path, a ∈ actions) :
    rows.blocker start i path = some j ↔
      (rows.system start).Triggers (rows.blocks i j) actions path := by
  constructor
  · intro h
    refine ⟨allowed,?_⟩
    rw [← List.reverse_reverse path] at h ⊢
    generalize eq : path.reverse = rev at h ⊢
    cases rev with
    | nil => simp [blocker] at h
    | cons a rev =>
      rw [List.reverse_cons] at h ⊢
      generalize e : rev.reverse = prior at h ⊢
      cases run : (rows.system start).replay prior with
      | none => simp [blocker,run] at h
      | some before =>
        obtain ⟨lt,yes,win⟩ := (rows.blocker_last start i run).mp h
        obtain ⟨bound,_⟩ := List.findIdx?_eq_some_iff_getElem.mp win
        have found := explain_winner win (List.getElem?_eq_getElem bound)
        refine ⟨prior,a,before,rows[j].produce (before.state,a),rfl,run,?_,?_⟩
        · exact congrArg (Option.map Prod.snd) found
        · simp [blocks,lt,matchesRow,yes,selects,win]
  · rintro ⟨_,prior,a,before,c,rfl,run,_,hit⟩
    rw [rows.blocker_last start i run]
    simpa [blocks,matchesRow,selects,and_assoc] using hit

end

variable [BEq S] [Hashable S] [DecidableEq A] (start : S) (actions : List A) (limit i : Nat)

/-- Search for a winning input first. Only report shadowing after ruling out
every winning path, even those beyond the bound. Indices start at zero. -/
def branch : BranchResult A :=
  if rows.length ≤ i then .unknownRow else
  match (rows.system start).findTransition (rows.selects i) actions limit with
  | .found path => .selected path
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate
  | .unreachable =>
    match (rows.system start).findTransition (rows.matchesRow i) actions limit with
    | .found path => .shadowed path
    | .unreachable => .disabled
    | .cutoff => .cutoff
    | .invalidCertificate => .invalidCertificate

def BranchSpec (result : BranchResult A) : Prop :=
  let win := (rows.system start).TransitionSpec (rows.selects i) actions limit
  let eligible := (rows.system start).TransitionSpec (rows.matchesRow i) actions limit
  match result with
  | .selected path => win (.found path)
  | .shadowed path => win .unreachable ∧ eligible (.found path)
  | .disabled => win .unreachable ∧ eligible .unreachable
  | .cutoff => win .cutoff
  | .unknownRow => rows.length ≤ i
  | .invalidCertificate => True

theorem branch_sound [LawfulBEq S] :
    rows.BranchSpec start actions limit i (rows.branch start actions limit i) := by
  unfold branch
  split
  · assumption
  · cases w : (rows.system start).findTransition (rows.selects i) actions limit <;>
      have hw := (rows.system start).findTransition_sound (rows.selects i) w
    · exact hw
    · cases g : (rows.system start).findTransition (rows.matchesRow i) actions limit <;>
        have hg := (rows.system start).findTransition_sound (rows.matchesRow i) g
      · exact ⟨hw,hg⟩
      · exact ⟨hw,hg⟩
      · exact fun path hit => (hw path hit).elim
      · trivial
    · exact hw
    · trivial

/-- A disabled guard is false after every legal setup, including setups
longer than the search bound. -/
theorem disabled_guard [LawfulBEq S] (h : rows.branch start actions limit i = .disabled)
    {row : Clause (S × A) (Change S E)} (atRow : rows[i]? = some row)
    {path : List A} (allowed : ∀ a ∈ path, a ∈ actions) {before : Change S E}
    (run : (rows.system start).replay path = some before)
    {a : A} (ha : a ∈ actions) : row.accepts (before.state,a) = false := by
  have ok := rows.branch_sound start actions limit i
  rw [h] at ok
  cases yes : row.accepts (before.state,a) with
  | false => rfl
  | true =>
    cases hit : rows.find? (fun r => r.accepts (before.state,a)) with
    | none =>
      have mem := List.mem_of_getElem? atRow
      have no := List.find?_eq_none.mp hit row mem
      simp [yes] at no
    | some r =>
      apply False.elim
      apply ok.2 (path ++ [a])
      refine ⟨?_,path,a,before,r.produce (before.state,a),rfl,run,?_,?_⟩
      · simp only [List.mem_append,List.mem_singleton]
        rintro x (hx|rfl)
        · exact allowed x hx
        · exact ha
      · simp [system,Decision.run,explain,hit]
      · simp [matchesRow,atRow,yes]

theorem shadowed_blocker [LawfulBEq S] {path : List A}
    (h : rows.branch start actions limit i = .shadowed path) :
    ∃ j, rows.blocker start i path = some j ∧ j < i ∧
      (rows.system start).Triggers (rows.blocks i j) actions path := by
  have ok := rows.branch_sound start actions limit i
  rw [h] at ok
  obtain ⟨allowed,prior,a,before,c,rfl,run,step,hit⟩ := ok.2.1
  unfold matchesRow at hit
  cases atRow : rows[i]? with
  | none => simp [atRow] at hit
  | some row =>
    simp [atRow] at hit
    cases win : rows.winner (before.state,a) with
    | none =>
      have no := List.findIdx?_eq_none_iff.mp win row (List.mem_of_getElem? atRow)
      simp [hit] at no
    | some j =>
      have lt : j < i := by
        obtain ⟨_,_,first⟩ := List.findIdx?_eq_some_iff_getElem.mp win
        rcases Nat.lt_trichotomy j i with lt|eq|gt
        · exact lt
        · exact (ok.1 _ ⟨allowed,prior,a,before,c,rfl,run,step,by simp [selects,win,eq]⟩).elim
        · obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp atRow
          exact (first i gt (by simpa [eq] using hit)).elim
      have result : rows.blocker start i (prior ++ [a]) = some j :=
        (rows.blocker_last start i run).mpr ⟨lt,by simp [atRow,hit],win⟩
      exact ⟨j,result,lt,(rows.blocker_iff start actions i allowed).mp result⟩

end Decision
end Gamelib
