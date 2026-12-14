import Std.Data.HashMap
import Gamelib.Simulation.Dynamics

namespace Gamelib

/-- Store one reversed shortest path per state. Paths share their tails. -/
structure Reachability (S A : Type) [BEq S] [Hashable S] where
  paths : Std.HashMap S (List A)
  complete : Bool

inductive RouteResult (A : Type) where
  | found (path : List A)
  | unreachable
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

/-- The shortest path, exclusion and cutoff guarantees for a path predicate. -/
def RouteResult.Spec {A : Type} (valid : List A → Prop) (limit : Nat) : RouteResult A → Prop
  | .found path => valid path ∧ path.length ≤ limit ∧
      ∀ other, valid other → path.length ≤ other.length
  | .unreachable => ∀ path, ¬ valid path
  | .cutoff => ∀ path, valid path → limit < path.length
  | .invalidCertificate => True

theorem RouteResult.Spec.transfer {A : Type} {p q : List A → Prop} {limit : Nat}
    {result : RouteResult A} (h : RouteResult.Spec p limit result)
    (equiv : ∀ path, p path ↔ q path) : RouteResult.Spec q limit result := by
  rwa [← show p = q from funext fun path => propext (equiv path)]

namespace System
variable {S A E : Type} [BEq S] [Hashable S] (m : System S A E)

private structure SearchResult (S A : Type) [BEq S] [Hashable S] where
  reached : Reachability S A
  path : Option (List A)
  depth : Std.HashMap S Nat

private def search (recordDepth : Bool) (actions : List A) (limit : Nat) (goal : S → Bool) :
    SearchResult S A := Id.run do
  let mut paths : Std.HashMap S (List A) := ∅
  paths := paths.insert m.initial []
  let mut levels : Std.HashMap S Nat := ∅
  if recordDepth then levels := levels.insert m.initial 0
  if goal m.initial then return ⟨⟨paths,false⟩,some [],levels⟩
  let mut layer := #[m.initial]
  for depth in [:limit+1] do
    let mut next := #[]
    for s in layer do
      let path := paths.getD s []
      for a in actions do
        if let some change := m.step s a then
          unless paths.contains change.state do
            if depth == limit then return ⟨⟨paths,false⟩,none,levels⟩
            if goal change.state then return ⟨⟨paths,false⟩,some (a::path).reverse,levels⟩
            if recordDepth then levels := levels.insert change.state (depth+1)
            paths := paths.insert change.state (a::path)
            next := next.push change.state
    if next.isEmpty then break
    layer := next
  return ⟨⟨paths,true⟩,none,levels⟩

/-- Expand each state once. A complete result is closed under the supplied actions. -/
def explore (actions : List A) (limit : Nat) : Reachability S A :=
  (m.search false actions limit (fun _ => false)).reached

/-- Stop at the first matching state in breadth-first order. -/
def routeTo (actions : List A) (limit : Nat) (goal : S → Bool) :=
  (m.search false actions limit goal).path

/-- Reach a goal by replaying only the supplied actions. -/
def Reaches (actions : List A) (goal : S → Bool) (path : List A) : Prop :=
  (∀ a ∈ path, a ∈ actions) ∧ ∃ out, m.replay path = some out ∧ goal out.state = true

/-- Replay without retaining signals or a stack frame per input. -/
private def endpoint (s : S) : List A → Option S
  | [] => some s
  | a::rest => match m.step s a with
    | none => none
    | some c => endpoint c.state rest

omit [BEq S] [Hashable S] in
private theorem endpoint_eq (s : S) (path : List A) :
    m.endpoint s path = (m.runFrom s path).map Change.state := by
  induction path generalizing s with
  | nil => rfl
  | cons a rest ih =>
    cases step : m.step s a with
    | none => simp [endpoint,System.runFrom,step]
    | some c =>
      cases tail : m.runFrom c.state rest <;> simp [endpoint,System.runFrom,step,ih,tail]

/-- Check distances on a goal-free region. A finite bound excludes paths strictly
shorter than the bound. With no bound every successor must stay in the region. -/
def excludes (actions : List A) (goal : S → Bool) (bound : Option Nat)
    (depth : Std.HashMap S Nat) : Bool :=
  depth[m.initial]? == some 0 &&
  depth.toList.all fun (s,d) =>
    !bound.all (d < ·) || (!goal s && (!bound.all (d+1 < ·) || actions.all fun a =>
      (m.step s a).all fun out => depth[out.state]?.any (· ≤ d+1)))

private theorem excludes_run [LawfulBEq S] {actions : List A} {goal : S → Bool}
    {bound : Option Nat} {depth : Std.HashMap S Nat}
    (check : m.excludes actions goal bound depth = true)
    {s : S} {d : Nat} (level : depth[s]? = some d)
    {path : List A} (allowed : ∀ a ∈ path, a ∈ actions)
    (short : ∀ b, bound = some b → d + path.length < b)
    {out : Change S E} (run : m.runFrom s path = some out) : goal out.state = false := by
  induction path generalizing s d out with
  | nil =>
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 (s,d)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr level)
    simp [runFrom] at run
    subst out
    cases bound <;> simp_all [Option.all] <;> omega
  | cons a rest ih =>
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 (s,d)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr level)
    have here : bound.all (d < ·) = true := by
      cases bound <;> simp_all [Option.all] <;> omega
    have next : bound.all (d+1 < ·) = true := by
      cases bound <;> simp_all [Option.all] <;> omega
    simp only [here,next,Bool.not_true,Bool.false_or,Bool.and_eq_true] at row
    have edge := List.all_eq_true.mp row.2 a (allowed a (by simp))
    cases step : m.step s a with
    | none => simp [runFrom,step] at run
    | some c =>
      cases tail : m.runFrom c.state rest with
      | none => simp [runFrom,step,tail] at run
      | some last =>
        simp [runFrom,step,tail] at run
        subst out
        cases lev : depth[c.state]? with
        | none => simp [step,lev] at edge
        | some n =>
          simp [step,lev] at edge
          exact ih (out := last) lev (fun x h => allowed x (by simp [h])) (by
            intro b hb
            have := short b hb
            simp at this
            omega) tail

theorem excludes_sound [LawfulBEq S] {actions : List A} {goal : S → Bool}
    {bound : Option Nat} {depth : Std.HashMap S Nat}
    (check : m.excludes actions goal bound depth = true)
    {path : List A} (reaches : m.Reaches actions goal path) :
    ∃ b, bound = some b ∧ b ≤ path.length := by
  obtain ⟨allowed,out,run,yes⟩ := reaches
  have initial := beq_iff_eq.mp (Bool.and_eq_true_iff.mp check).1
  by_cases h : ∃ b, bound = some b ∧ b ≤ path.length
  · exact h
  have no := m.excludes_run check initial allowed (by
    intro b hb
    have : ¬ b ≤ path.length := fun le => h ⟨b,hb,le⟩
    omega) run
  simp [yes] at no

/-- Check the returned path and exclude shorter paths. A cutoff rules out goals
through the inclusive limit. Unreachable rules them out at every depth. -/
def findRoute [DecidableEq A] (actions : List A) (limit : Nat) (goal : S → Bool) :
    RouteResult A :=
  let result := m.search true actions limit goal
  match result.path with
  | some path =>
    if path.length ≤ limit && path.all actions.contains &&
        (m.endpoint m.initial path).any goal &&
        m.excludes actions goal (some path.length) result.depth then .found path
    else .invalidCertificate
  | none =>
    if result.reached.complete then
      if m.excludes actions goal none result.depth then .unreachable else .invalidCertificate
    else
      if m.excludes actions goal (some (limit+1)) result.depth then .cutoff else .invalidCertificate

/-- The guarantees of each search result concern only the supplied actions. -/
def RouteSpec (actions : List A) (limit : Nat) (goal : S → Bool) : RouteResult A → Prop :=
  RouteResult.Spec (m.Reaches actions goal) limit

theorem findRoute_sound [LawfulBEq S] [DecidableEq A] {actions : List A} {limit : Nat}
    {goal : S → Bool} {result : RouteResult A} (h : m.findRoute actions limit goal = result) :
    m.RouteSpec actions limit goal result := by
  subst result
  unfold findRoute
  dsimp only
  split
  · rename_i path _
    split
    · rename_i checked
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
        endpoint_eq] at checked
      refine ⟨⟨checked.1.1.2,?_⟩,checked.1.1.1,fun other reaches => ?_⟩
      · have ok := checked.1.2
        cases run : m.runFrom m.initial path with
        | none => simp [run] at ok
        | some out => exact ⟨out,run,by simpa [run] using ok⟩
      · simpa using m.excludes_sound checked.2 reaches
    · trivial
  · split
    · split
      · rename_i cert
        intro path reaches
        simpa using m.excludes_sound cert reaches
      · trivial
    · split
      · rename_i cert
        intro path reaches
        simpa [Nat.succ_le_iff] using m.excludes_sound cert reaches
      · trivial

/-- If the action list covers every enabled step from a reachable state,
an unreachable result excludes the goal on the full system. -/
theorem findRoute_unreachable [LawfulBEq S] [DecidableEq A] {actions : List A} {limit : Nat}
    {goal : S → Bool} (h : m.findRoute actions limit goal = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (reachable : m.Reachable s) : goal s = false := by
  have trace : ∃ path, (∀ a ∈ path, a ∈ actions) ∧
      ∃ events, m.runFrom m.initial path = some ⟨s,events⟩ := by
    induction reachable with
    | start => exact ⟨[],by simp,[],rfl⟩
    | @next state a c prev step ih =>
      obtain ⟨path,allowed,events,run⟩ := ih
      refine ⟨path ++ [a],?_,events ++ c.signals,by simp [run_append,run,runFrom,step]⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact allowed x hx
      · cases List.mem_singleton.mp hx
        exact covers state prev a c step
  obtain ⟨path,allowed,events,run⟩ := trace
  apply Bool.eq_false_iff.mpr
  exact fun yes => m.findRoute_sound h path ⟨allowed,⟨s,events⟩,run,yes⟩

end System

namespace Reachability
variable {S A : Type} [BEq S] [Hashable S] (r : Reachability S A)

def route (target : S) := (r.paths.get? target).map List.reverse

def violations (rule : Check S) :=
  r.paths.toList.filterMap fun (s,rev) =>
    if rule.test s then none else some (s,rev.reverse)

end Reachability
end Gamelib
