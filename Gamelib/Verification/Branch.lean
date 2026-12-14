import Gamelib.Logic.Decision
import Gamelib.Verification.Reachability

namespace Gamelib
namespace System
variable {S A E : Type} (m : System S A E) (test : S → A → Change S E → Bool)

/-- Remember whether the last accepted input matched a transition predicate.
The extra bit distinguishes two histories ending in the same game state. -/
def track : System (S × Bool) A E where
  initial := (m.initial,false)
  step x a := (m.step x.1 a).map fun c => ⟨(c.state,test x.1 a c),c.signals⟩

theorem track_replay {path : List A} {out : Change (S × Bool) E}
    (h : (m.track test).replay path = some out) :
    m.replay path = some ⟨out.state.1,out.signals⟩ := by
  suffices ∀ s, (m.track test).runFrom s path = some out →
      m.runFrom s.1 path = some ⟨out.state.1,out.signals⟩ from this _ h
  clear h
  induction path generalizing out with
  | nil => intro s h; simp [runFrom] at h; subst out; rfl
  | cons a rest ih =>
    intro s h
    cases step : m.step s.1 a with
    | none => simp [runFrom,track,step] at h
    | some c =>
      let next := (c.state,test s.1 a c)
      have eq : (m.track test).step s a = some ⟨next,c.signals⟩ := by simp [track,step,next]
      cases tail : (m.track test).runFrom next rest with
      | none => simp [runFrom,eq,tail] at h
      | some last =>
        simp [runFrom,eq,tail] at h
        subst out
        have run : m.runFrom c.state rest = _ := ih _ tail
        simp [runFrom,step,run]

/-- The final action must execute. Both the setup and the trigger use the supplied actions. -/
def Triggers (actions path : List A) : Prop :=
  (∀ a ∈ path, a ∈ actions) ∧ ∃ prior a before out,
    path = prior ++ [a] ∧ m.replay prior = some before ∧
    m.step before.state a = some out ∧ test before.state a out

private theorem lift_run {path : List A} {out : Change S E}
    (h : m.replay path = some out) :
    ∃ b, (m.track test).replay path = some ⟨(out.state,b),out.signals⟩ := by
  suffices ∀ s, m.runFrom s.1 path = some out →
      ∃ b, (m.track test).runFrom s path = some ⟨(out.state,b),out.signals⟩ from
    this (m.initial,false) h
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
        obtain ⟨b,run⟩ := ih (c.state,test s.1 a c) tail
        have eq : (m.track test).step s a =
            some ⟨(c.state,test s.1 a c),c.signals⟩ := by simp [track,step]
        exact ⟨b,by simp [runFrom,eq,run]⟩

theorem track_iff (actions path : List A) :
    (m.track test).Reaches actions Prod.snd path ↔ m.Triggers test actions path := by
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨out,run,yes⟩
    rw [← List.reverse_reverse path] at run ⊢
    generalize revEq : path.reverse = rev at run ⊢
    cases rev with
    | nil => simp [replay,runFrom,track] at run; grind
    | cons a rest =>
      rw [List.reverse_cons,replay,run_append] at run
      cases first : (m.track test).replay rest.reverse with
      | none => unfold replay at first; simp [first] at run
      | some before =>
        have original := m.track_replay test first
        unfold replay at first
        cases step : m.step before.state.1 a with
        | none =>
          have eq : (m.track test).step before.state a = none := by simp [track,step]
          simp [first,runFrom,eq] at run
        | some c =>
          have eq : (m.track test).step before.state a =
              some ⟨(c.state,test before.state.1 a c),c.signals⟩ := by simp [track,step]
          simp [first,runFrom,eq] at run
          subst out
          exact ⟨rest.reverse,a,_,c,by simp,original,step,yes⟩
  · rintro ⟨prior,a,before,out,rfl,first,step,yes⟩
    obtain ⟨b,pre⟩ := m.lift_run test first
    have eq : (m.track test).step (before.state,b) a =
        some ⟨(out.state,true),out.signals⟩ := by simp [track,step,yes]
    unfold replay at pre ⊢
    exact ⟨⟨(out.state,true),before.signals ++ out.signals⟩,by
      simp [run_append,pre,runFrom,eq],rfl⟩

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
