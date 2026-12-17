import Gamelib.Verification.Branch.Transition
import Gamelib.Logic.Decision

/-! Check whether an ordered decision row wins, loses to an earlier row or stays disabled. -/

namespace Gamelib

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
