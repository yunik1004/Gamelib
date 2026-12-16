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

/-- A shortest route to a state with a diagnostic. Neither states nor diagnostics
are part of the path. Only states participate in the search index. -/
inductive RouteReport (S A D : Type) where
  | found (path : List A) (state : S) (issue : D)
  | unreachable
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

/-- Forget the endpoint and diagnostic while keeping the search outcome. -/
def RouteReport.route {S A D : Type} : RouteReport S A D → RouteResult A
  | .found path _ _ => .found path
  | .unreachable => .unreachable
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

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

/-- A search rules out witnesses of length at most n. A shortest witness excludes
strictly shorter paths. A cutoff includes the limit. A failed certificate proves nothing. -/
def RouteResult.ExcludesThrough {A : Type} (result : RouteResult A) (limit n : Nat) : Prop :=
  match result with
  | .found path => n < path.length
  | .unreachable => True
  | .cutoff => n ≤ limit
  | .invalidCertificate => False

instance {A : Type} (result : RouteResult A) (limit n : Nat) :
    Decidable (result.ExcludesThrough limit n) := by
  cases result <;> unfold RouteResult.ExcludesThrough <;> infer_instance

/-- Any shorter trace also fits a certified exclusion bound. -/
theorem RouteResult.ExcludesThrough.mono {A : Type} {result : RouteResult A} {limit n k : Nat}
    (h : result.ExcludesThrough limit n) (le : k ≤ n) : result.ExcludesThrough limit k := by
  cases result with
  | found _ => exact Nat.lt_of_le_of_lt le h
  | cutoff => exact Nat.le_trans le h
  | unreachable | invalidCertificate => exact h

theorem RouteResult.Spec.excludes {A : Type} {p : List A → Prop} {limit n : Nat}
    {result : RouteResult A} (h : RouteResult.Spec p limit result)
    (bound : result.ExcludesThrough limit n) {xs : List A} (len : xs.length ≤ n) : ¬ p xs := by
  intro hit
  cases result with
  | unreachable => exact h xs hit
  | invalidCertificate => exact False.elim bound
  | found path => exact Nat.not_lt_of_ge (Nat.le_trans (h.2.2 xs hit) len) bound
  | cutoff => exact Nat.not_lt_of_ge (Nat.le_trans len bound) (h xs hit)

/-- An exact maximum, a maximum through the input limit or a failed check. -/
inductive PeakResult (V A : Type) where
  | exact (value : V) (path : List A)
  | throughLimit (value : V) (path : List A)
  | invalidCertificate
  deriving Repr, DecidableEq

namespace System
variable {S A E : Type} [BEq S] [Hashable S] (m : System S A E)

private structure SearchResult (S A : Type) [BEq S] [Hashable S] where
  reached : Reachability S A
  path : Option (List A)
  depth : Std.HashMap S Nat

private def search (recordDepth : Bool) (actions : S → List A) (limit : Nat) (goal : S → Bool) :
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
      for a in actions s do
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
  (m.search false (fun _ => actions) limit (fun _ => false)).reached

/-- Keep the discovery depths used by distance certificate checks alongside the paths. -/
def exploreDepths (actions : List A) (limit : Nat) : Reachability S A × Std.HashMap S Nat :=
  let result := m.search true (fun _ => actions) limit (fun _ => false)
  (result.reached,result.depth)

/-- Stop at the first matching state in breadth-first order. -/
def routeTo (actions : List A) (limit : Nat) (goal : S → Bool) :=
  (m.search false (fun _ => actions) limit goal).path

/-- Reach a goal by replaying only the supplied actions. -/
def Reaches (actions : List A) (goal : S → Bool) (path : List A) : Prop :=
  (∀ a ∈ path, a ∈ actions) ∧ ∃ out, m.replay path = some out ∧ goal out.state = true

/-- An input must be available where it occurs. -/
def Permitted (choices : S → List A) : S → List A → Prop
  | _, [] => True
  | s, a::rest => a ∈ choices s ∧ ∀ c, m.step s a = some c → Permitted choices c.state rest

omit [BEq S] [Hashable S] in
theorem permitted_fixed (actions : List A) {s : S} {path : List A}
    (allowed : ∀ a ∈ path, a ∈ actions) : m.Permitted (fun _ => actions) s path := by
  induction path generalizing s with
  | nil => trivial
  | cons a rest ih =>
    exact ⟨allowed a (by simp),fun _ _ => ih (fun x h => allowed x (by simp [h]))⟩

def ReachesBy (choices : S → List A) (goal : S → Bool) (path : List A) :=
  m.Permitted choices m.initial path ∧ ∃ out, m.replay path = some out ∧ goal out.state = true

/-- Check distances on a goal-free region. A finite bound excludes paths strictly
shorter than the bound. With no bound every successor must stay in the region. -/
def excludesBy (actions : S → List A) (goal : S → Bool) (bound : Option Nat)
    (depth : Std.HashMap S Nat) : Bool :=
  depth[m.initial]? == some 0 &&
  depth.toList.all fun (s,d) =>
    !bound.all (d < ·) || (!goal s && (!bound.all (d+1 < ·) || (actions s).all fun a =>
      (m.step s a).all fun out => depth[out.state]?.any (· ≤ d+1)))

def excludes (actions : List A) (goal : S → Bool) (bound : Option Nat)
    (depth : Std.HashMap S Nat) : Bool :=
  m.excludesBy (fun _ => actions) goal bound depth

private theorem excludes_run [LawfulBEq S] {actions : S → List A} {goal : S → Bool}
    {bound : Option Nat} {depth : Std.HashMap S Nat}
    (check : m.excludesBy actions goal bound depth = true)
    {s : S} {d : Nat} (level : depth[s]? = some d)
    {path : List A} (allowed : m.Permitted actions s path)
    (short : ∀ b, bound = some b → d + path.length < b)
    {out : Change S E} (run : m.runFrom s path = some out) :
    goal out.state = false ∧ ∃ n, depth[out.state]? = some n ∧ n ≤ d + path.length := by
  induction path generalizing s d out with
  | nil =>
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 (s,d)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr level)
    simp [runFrom] at run
    subst out
    refine ⟨?_,d,level,by simp⟩
    cases bound <;> simp_all [Option.all] <;> omega
  | cons a rest ih =>
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 (s,d)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr level)
    have here : bound.all (d < ·) = true := by
      cases bound <;> simp_all [Option.all] <;> omega
    have next : bound.all (d+1 < ·) = true := by
      cases bound <;> simp_all [Option.all] <;> omega
    simp only [here,next,Bool.not_true,Bool.false_or,Bool.and_eq_true] at row
    have edge := List.all_eq_true.mp row.2 a allowed.1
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
          obtain ⟨ok,k,eq,le⟩ := ih (out := last) lev (allowed.2 c step) (by
            intro b hb
            have := short b hb
            simp at this
            omega) tail
          exact ⟨ok,k,eq,by simp; omega⟩

/-- A passing distance certificate bounds the recorded depth by the length of every
replay inside the checked range. -/
theorem excludes_depth [LawfulBEq S] {actions : List A} {goal : S → Bool}
    {bound : Option Nat} {depth : Std.HashMap S Nat}
    (check : m.excludes actions goal bound depth)
    {path : List A} (allowed : ∀ a ∈ path, a ∈ actions)
    (short : ∀ b, bound = some b → path.length < b)
    {s : S} (run : m.endpoint m.initial path = some s) :
    ∃ n, depth[s]? = some n ∧ n ≤ path.length := by
  rw [endpoint_eq] at run
  obtain ⟨out,replay,rfl⟩ := Option.map_eq_some_iff.mp run
  have initial := beq_iff_eq.mp (Bool.and_eq_true_iff.mp check).1
  simpa using (m.excludes_run check initial (m.permitted_fixed actions allowed) (by simpa using short) replay).2

theorem excludesBy_sound [LawfulBEq S] {actions : S → List A} {goal : S → Bool}
    {bound : Option Nat} {depth : Std.HashMap S Nat}
    (check : m.excludesBy actions goal bound depth = true)
    {path : List A} (reaches : m.ReachesBy actions goal path) :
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

theorem excludes_sound [LawfulBEq S] {actions : List A} {goal : S → Bool}
    {bound : Option Nat} {depth : Std.HashMap S Nat}
    (check : m.excludes actions goal bound depth = true)
    {path : List A} (reaches : m.Reaches actions goal path) :
    ∃ b, bound = some b ∧ b ≤ path.length := by
  exact m.excludesBy_sound check ⟨m.permitted_fixed actions reaches.1,reaches.2⟩

private def checkPath [DecidableEq A] (actions : List A) (limit : Nat) (goal : S → Bool)
    (depth : Std.HashMap S Nat) (path : List A) :=
  path.length ≤ limit && path.all actions.contains &&
    (m.endpoint m.initial path).any goal &&
    m.excludes actions goal (some path.length) depth

private theorem checkPath_sound [LawfulBEq S] [DecidableEq A] {actions : List A} {limit : Nat}
    {goal : S → Bool} {depth : Std.HashMap S Nat} {path : List A}
    (checked : m.checkPath actions limit goal depth path) :
    RouteResult.Spec (m.Reaches actions goal) limit (.found path) := by
  simp only [checkPath,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    endpoint_eq] at checked
  refine ⟨⟨checked.1.1.2,?_⟩,checked.1.1.1,fun other reaches => ?_⟩
  · have ok := checked.1.2
    cases run : m.runFrom m.initial path with
    | none => simp [run] at ok
    | some out => exact ⟨out,run,by simpa [run] using ok⟩
  · simpa using m.excludes_sound checked.2 reaches

private def endpointBy [DecidableEq A] (choices : S → List A) : S → List A → Option S
  | s, [] => some s
  | s, a::rest => do
    guard (a ∈ choices s)
    let c ← m.step s a
    endpointBy choices c.state rest

omit [BEq S] [Hashable S] in
private theorem endpointBy_sound [DecidableEq A] {choices : S → List A} {s t : S}
    {path : List A} (hit : m.endpointBy choices s path = some t) :
    m.Permitted choices s path ∧ m.endpoint s path = some t := by
  induction path generalizing s with
  | nil => exact ⟨trivial,hit⟩
  | cons a rest ih =>
    by_cases mem : a ∈ choices s
    · cases h : m.step s a with
      | none => simp [endpointBy,guard,mem,h] at hit
      | some c =>
        simp [endpointBy,guard,mem,h] at hit
        obtain ⟨ok,run⟩ := ih hit
        exact ⟨⟨mem,by simpa [h] using ok⟩,by simpa [endpoint,h] using run⟩
    · simp [endpointBy,guard,mem,failure] at hit

/-- Check the returned path and exclude shorter paths. A cutoff rules out goals
through the inclusive limit. Unreachable rules them out at every depth. -/
def findRouteBy [DecidableEq A] (actions : S → List A) (limit : Nat) (goal : S → Bool) :
    RouteResult A :=
  let result := m.search true actions limit goal
  match result.path with
  | some path =>
    if path.length ≤ limit && (m.endpointBy actions m.initial path).any goal &&
      m.excludesBy actions goal (some path.length) result.depth then .found path
    else .invalidCertificate
  | none =>
    if result.reached.complete then
      if m.excludesBy actions goal none result.depth then .unreachable else .invalidCertificate
    else
      if m.excludesBy actions goal (some (limit+1)) result.depth then .cutoff else .invalidCertificate

theorem findRouteBy_sound [LawfulBEq S] [DecidableEq A] {actions : S → List A} {limit : Nat}
    {goal : S → Bool} {result : RouteResult A} (h : m.findRouteBy actions limit goal = result) :
    RouteResult.Spec (m.ReachesBy actions goal) limit result := by
  subst result
  unfold findRouteBy
  dsimp only
  split
  · rename_i path _
    split
    · rename_i checked
      simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
      have found := checked.1.2
      obtain ⟨s,hit,yes⟩ : ∃ s, m.endpointBy actions m.initial path = some s ∧ goal s := by
        cases e : m.endpointBy actions m.initial path <;> simp [e] at found ⊢ <;> assumption
      obtain ⟨allowed,run⟩ := m.endpointBy_sound hit
      rw [endpoint_eq] at run
      obtain ⟨out,replay,rfl⟩ := Option.map_eq_some_iff.mp run
      exact ⟨⟨allowed,out,replay,yes⟩,checked.1.1,fun _ reaches => by
        simpa using m.excludesBy_sound checked.2 reaches⟩
    · trivial
  · split
    · split
      · rename_i cert
        intro path reaches
        simpa using m.excludesBy_sound cert reaches
      · trivial
    · split
      · rename_i cert
        intro path reaches
        simpa [Nat.succ_le_iff] using m.excludesBy_sound cert reaches
      · trivial

/-- Search with the same choices at every state. -/
def findRoute [DecidableEq A] (actions : List A) (limit : Nat) (goal : S → Bool) :
    RouteResult A :=
  m.findRouteBy (fun _ => actions) limit goal

/-- The guarantees of each search result concern only the supplied actions. -/
def RouteSpec (actions : List A) (limit : Nat) (goal : S → Bool) : RouteResult A → Prop :=
  RouteResult.Spec (m.Reaches actions goal) limit

theorem findRoute_sound [LawfulBEq S] [DecidableEq A] {actions : List A} {limit : Nat}
    {goal : S → Bool} {result : RouteResult A} (h : m.findRoute actions limit goal = result) :
    m.RouteSpec actions limit goal result := by
  apply RouteResult.Spec.transfer (m.findRouteBy_sound (actions := fun _ => actions)
    (limit := limit) (goal := goal) h)
  intro path
  constructor
  · rintro ⟨allowed,out,run,yes⟩
    refine ⟨?_,out,run,yes⟩
    unfold replay at run
    generalize m.initial = s at allowed run
    clear yes
    induction path generalizing s out with
    | nil => simp
    | cons a rest ih =>
      refine List.forall_mem_cons.mpr ⟨allowed.1,?_⟩
      cases step : m.step s a with
      | none => simp [runFrom,step] at run
      | some c =>
        cases tail : m.runFrom c.state rest with
        | none => simp [runFrom,step,tail] at run
        | some d => exact ih d c.state (allowed.2 c step) tail
  · exact fun reach => ⟨m.permitted_fixed actions reach.1,reach.2⟩

section StateIssue
variable {D : Type} [DecidableEq A] (issue : S → Option D) (actions : S → List A) (limit : Nat)

/-- Find a shortest path to a state where the check returns a diagnostic. Choose
inputs at each state. Check the opening state at depth zero. Recover the endpoint
without collecting signals. Diagnostics need no equality or hash instance. -/
def findStateIssueBy : RouteReport S A D :=
  match m.findRouteBy actions limit (fun s => (issue s).isSome) with
  | .found path =>
    match m.endpoint m.initial path with
    | some s =>
      match issue s with
      | some why => .found path s why
      | none => .invalidCertificate
    | none => .invalidCertificate
  | .unreachable => .unreachable
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

/-- Attaching the diagnostic preserves every outcome of the underlying search. -/
theorem findStateIssueBy_route [LawfulBEq S] :
    (m.findStateIssueBy issue actions limit).route =
      m.findRouteBy actions limit (fun s => (issue s).isSome) := by
  unfold findStateIssueBy
  cases h : m.findRouteBy actions limit (fun s => (issue s).isSome) with
  | found path =>
    obtain ⟨⟨_,out,run,hit⟩,_,_⟩ := m.findRouteBy_sound h
    obtain ⟨why,eq⟩ := Option.isSome_iff_exists.mp hit
    unfold replay at run
    simp [endpoint_eq,run,eq,RouteReport.route]
  | _ => rfl

/-- A reported path is shortest among the supplied inputs. Cutoff and exclusion
use the same bounds as `findRouteBy`. -/
theorem findStateIssueBy_sound [LawfulBEq S] :
    RouteResult.Spec (m.ReachesBy actions (fun s => (issue s).isSome)) limit
      (m.findStateIssueBy issue actions limit).route := by
  rw [m.findStateIssueBy_route]
  exact m.findRouteBy_sound rfl

/-- The returned state is the exact replay endpoint and the diagnostic is the
check's value there, including when the path is empty. -/
theorem findStateIssueBy_found {path : List A} {s : S} {why : D}
    (found : m.findStateIssueBy issue actions limit = .found path s why) :
    m.endpoint m.initial path = some s ∧ issue s = some why := by
  unfold findStateIssueBy at found
  split at found <;> try contradiction
  split at found <;> try contradiction
  split at found <;> try contradiction
  cases found
  exact ⟨by assumption,by assumption⟩

end StateIssue

section StateIssue
variable {D : Type} [DecidableEq A] (issue : S → Option D) (actions : List A) (limit : Nat)

/-- Search with the same inputs at every state, including the opening state. -/
def findStateIssue : RouteReport S A D :=
  m.findStateIssueBy issue (fun _ => actions) limit

theorem findStateIssue_route [LawfulBEq S] :
    (m.findStateIssue issue actions limit).route =
      m.findRoute actions limit (fun s => (issue s).isSome) :=
  m.findStateIssueBy_route issue _ limit

theorem findStateIssue_sound [LawfulBEq S] :
    m.RouteSpec actions limit (fun s => (issue s).isSome)
      (m.findStateIssue issue actions limit).route := by
  rw [m.findStateIssue_route]
  exact m.findRoute_sound rfl

theorem findStateIssue_found {path : List A} {s : S} {why : D}
    (found : m.findStateIssue issue actions limit = .found path s why) :
    m.endpoint m.initial path = some s ∧ issue s = some why :=
  m.findStateIssueBy_found issue (fun _ => actions) limit found

end StateIssue

omit [BEq S] [Hashable S] in
/-- A successful run from a reachable state uses only covered inputs. -/
theorem run_covered {actions : List A}
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (reach : m.Reachable s) {path : List A} {out : Change S E}
    (run : m.runFrom s path = some out) : ∀ a ∈ path, a ∈ actions := by
  induction path generalizing s out with
  | nil => simp
  | cons a rest ih =>
    cases step : m.step s a with
    | none => simp [runFrom,step] at run
    | some next =>
      cases tail : m.runFrom next.state rest with
      | none => simp [runFrom,step,tail] at run
      | some last =>
        exact List.forall_mem_cons.mpr
          ⟨covers s reach a next step,ih (.next reach step) tail⟩

omit [BEq S] [Hashable S] in
theorem covered_trace {actions : List A}
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (reachable : m.Reachable s) :
    ∃ path, (∀ a ∈ path, a ∈ actions) ∧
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

/-- If the action list covers every enabled step from a reachable state,
an unreachable result excludes the goal on the full system. -/
theorem findRoute_unreachable [LawfulBEq S] [DecidableEq A] {actions : List A} {limit : Nat}
    {goal : S → Bool} (h : m.findRoute actions limit goal = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (reachable : m.Reachable s) : goal s = false := by
  obtain ⟨path,allowed,events,run⟩ := m.covered_trace covers reachable
  apply Bool.eq_false_iff.mpr
  exact fun yes => m.findRoute_sound h path ⟨allowed,⟨s,events⟩,run,yes⟩

section Peak
variable {V : Type} [LE V] [DecidableLE V] [DecidableEq V]

/-- Maximize a state measurement, including the initial state. Use a total
order on values. Among equal maxima return a shortest input sequence. -/
def peak [DecidableEq A] (actions : List A) (limit : Nat) (score : S → V) : PeakResult V A :=
  let result := m.search true (fun _ => actions) limit (fun _ => false)
  let best := result.depth.fold (fun (best : V × S × Nat) s d =>
    let v := score s
    if ¬ v ≤ best.1 ∨ (v = best.1 ∧ d < best.2.2) then (v,s,d) else best)
    (score m.initial,m.initial,0)
  let path := (result.reached.paths.getD best.2.1 []).reverse
  let value := best.1
  if m.checkPath actions limit (fun s => decide (score s = value)) result.depth path then
    let exceeds := fun s => decide (¬ score s ≤ value)
    if result.reached.complete then
      if m.excludes actions exceeds none result.depth then .exact value path
      else .invalidCertificate
    else
      if m.excludes actions exceeds (some (limit + 1)) result.depth then .throughLimit value path
      else .invalidCertificate
  else .invalidCertificate

/-- The replay reaches the reported value with no shorter witness. -/
def Attains (actions : List A) (limit : Nat) (score : S → V) (value : V) (path : List A) :=
  RouteResult.Spec (m.Reaches actions (fun s => decide (score s = value))) limit (.found path)

def PeakSpec (actions : List A) (limit : Nat) (score : S → V) : PeakResult V A → Prop
  | .exact value path => m.Attains actions limit score value path ∧
    ∀ xs, (∀ a ∈ xs, a ∈ actions) → ∀ out, m.replay xs = some out → score out.state ≤ value
  | .throughLimit value path => m.Attains actions limit score value path ∧
    ∀ xs, xs.length ≤ limit → (∀ a ∈ xs, a ∈ actions) →
      ∀ out, m.replay xs = some out → score out.state ≤ value
  | .invalidCertificate => True

theorem peak_sound [LawfulBEq S] [DecidableEq A] (actions : List A) (limit : Nat) (score : S → V) :
    m.PeakSpec actions limit score (m.peak actions limit score) := by
  unfold peak
  dsimp only
  split
  · rename_i checked
    have witness := m.checkPath_sound checked
    split
    · split
      · rename_i cert
        refine ⟨witness,?_⟩
        intro xs allowed out replay
        apply Classical.byContradiction
        intro bad
        obtain ⟨_,impossible,_⟩ := m.excludes_sound cert
          (path := xs) ⟨allowed,out,replay,decide_eq_true bad⟩
        contradiction
      · trivial
    · split
      · rename_i cert
        refine ⟨witness,?_⟩
        intro xs bound allowed out replay
        apply Classical.byContradiction
        intro bad
        obtain ⟨b,eq,le⟩ := m.excludes_sound cert
          (path := xs) ⟨allowed,out,replay,decide_eq_true bad⟩
        cases eq
        omega
      · trivial
  · trivial

/-- An exact peak bounds every reachable state if the action list covers
every enabled transition from every reachable state. -/
theorem peak_le [LawfulBEq S] [DecidableEq A] {actions : List A} {limit : Nat}
    {score : S → V} {value : V} {path : List A}
    (hit : m.peak actions limit score = .exact value path)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (reachable : m.Reachable s) : score s ≤ value := by
  have ok := m.peak_sound actions limit score
  rw [hit] at ok
  obtain ⟨xs,allowed,events,run⟩ := m.covered_trace covers reachable
  exact ok.2 xs allowed ⟨s,events⟩ run

end Peak

end System

namespace System
variable {S A E : Type} [DecidableEq A] (m : System S A E) (reference : List A)

private def advanceMatch (target : Array A) (pos : Option Nat) (a : A) : Option Nat := do
  let i ← pos
  if target[i]? = some a then some (i+1) else none

/-- Track how many inputs match a reference path. Divergence is permanent,
even if two paths reach the same game state. -/
def markPath : System (S × Option Nat) A E :=
  let advance := advanceMatch reference.toArray
  ⟨(m.initial,some 0),fun x a => (m.step x.1 a).map fun c =>
    ⟨(c.state,advance x.2 a),c.signals⟩⟩

private theorem mark_run (s : S) (pos : Option Nat) (xs : List A) :
    (m.markPath reference).runFrom (s,pos) xs =
      (m.runFrom s xs).map fun c =>
        ⟨(c.state,xs.foldl (advanceMatch reference.toArray) pos),c.signals⟩ := by
  induction xs generalizing s pos with
  | nil => rfl
  | cons a xs ih =>
    rw [runFrom,runFrom]
    have step : (m.markPath reference).step (s,pos) a =
        (m.step s a).map fun c => ⟨(c.state,advanceMatch reference.toArray pos a),c.signals⟩ := rfl
    rw [step]
    cases h : m.step s a with
    | none => simp
    | some c => cases tail : m.runFrom c.state xs <;> simp [ih,tail]

private theorem end_match (xs : List A) (pos : Option Nat) :
    xs.foldl (advanceMatch reference.toArray) pos = some reference.length ↔
      ∃ i, pos = some i ∧ i ≤ reference.length ∧ xs = reference.drop i := by
  induction xs generalizing pos with
  | nil =>
    cases pos <;> simp
    omega
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    cases pos with
    | none => simp [advanceMatch]
    | some i =>
      by_cases lt : i < reference.length
      · have drop := List.drop_eq_getElem_cons lt
        by_cases same : reference[i] = a
        · subst a
          simp [advanceMatch,lt,Nat.le_of_lt lt]
          rw [drop,List.cons.injEq]
          simp [show i+1 ≤ reference.length from lt]
        · simp [advanceMatch,lt,same]
          rw [drop,List.cons.injEq]
          simp [Ne.symm same]
      · have empty : reference.drop i = [] := List.drop_eq_nil_of_le (by omega)
        simp [advanceMatch,lt,empty]

theorem markPath_replay (path : List A) :
    ∃ pos, (pos = some reference.length ↔ path = reference) ∧
      (m.markPath reference).replay path =
        (m.replay path).map fun c => ⟨(c.state,pos),c.signals⟩ := by
  exact ⟨_,by simpa using end_match reference path (some 0),m.mark_run reference _ _ path⟩

variable [BEq S] [Hashable S]

/-- Find a shortest route other than the exact reference input list.
A strict prefix or extension can qualify if it satisfies the goal. -/
def otherRoute (actions : List A) (limit : Nat) (goal : S → Bool) :=
  (m.markPath reference).findRoute actions limit fun x =>
    goal x.1 && x.2 != some reference.length

theorem otherRoute_spec [LawfulBEq S] (actions : List A) (limit : Nat) (goal : S → Bool) :
    RouteResult.Spec (fun path => m.Reaches actions goal path ∧ path ≠ reference)
      limit (m.otherRoute reference actions limit goal) := by
  have cert := (m.markPath reference).findRoute_sound (actions := actions) (limit := limit)
    (goal := fun x => goal x.1 && x.2 != some reference.length) rfl
  apply RouteResult.Spec.transfer cert
  intro path
  obtain ⟨pos,same,run⟩ := m.markPath_replay reference path
  unfold Reaches
  rw [run]
  cases m.replay path <;> simp [same,and_assoc]

end System

namespace Reachability
variable {S A : Type} [BEq S] [Hashable S] (r : Reachability S A)

def route (target : S) := (r.paths.get? target).map List.reverse

def violations (rule : Check S) :=
  r.paths.toList.filterMap fun (s,rev) =>
    if rule.test s then none else some (s,rev.reverse)

end Reachability
end Gamelib

namespace Gamelib.System
variable {S A E : Type}

/-- A finite list of allowed inputs represents every allowed input by one
that has the same transition, including rejection, from every state. -/
def InputCover (m : System S A E) (allowed : A → Prop) (inputs : List A) : Prop :=
  (∀ i ∈ inputs, allowed i) ∧
  ∀ i, allowed i → ∃ j ∈ inputs, ∀ s, m.step s j = m.step s i

variable {m : System S A E} {allowed : A → Prop} {inputs : List A}

/-- Replace a trace without changing its length or its result from any state. -/
theorem InputCover.replay (cover : m.InputCover allowed inputs) (path : List A)
    (valid : ∀ i ∈ path, allowed i) :
    ∃ other, (∀ j ∈ other, j ∈ inputs) ∧ other.length = path.length ∧
      ∀ s, m.runFrom s other = m.runFrom s path := by
  induction path with
  | nil => exact ⟨[],by simp,rfl,fun _ => rfl⟩
  | cons i path ih =>
    obtain ⟨hi,tail⟩ := List.forall_mem_cons.mp valid
    obtain ⟨j,mem,same⟩ := cover.2 i hi
    obtain ⟨other,covered,len,eq⟩ := ih tail
    exact ⟨j::other,List.forall_mem_cons.mpr ⟨mem,covered⟩,by simp [len],
      fun s => by simp only [runFrom,same,eq]⟩

variable [BEq S] [LawfulBEq S] [Hashable S] [DecidableEq A]

/-- Search representatives to certify shortest routes or exclusions over
all allowed inputs. The goal can inspect the entire destination state. -/
theorem InputCover.route_sound (cover : m.InputCover allowed inputs)
    (limit : Nat) (goal : S → Bool) :
    RouteResult.Spec (fun path => (∀ i ∈ path, allowed i) ∧
      ∃ out, m.replay path = some out ∧ goal out.state)
      limit (m.findRoute inputs limit goal) := by
  let reaches := fun path => ∃ out, m.replay path = some out ∧ goal out.state
  have replace : ∀ path : List A, (∀ i ∈ path, allowed i) → reaches path →
      ∃ other, (∀ i ∈ other, i ∈ inputs) ∧ reaches other ∧ other.length = path.length := by
    rintro path valid ⟨out,run,issue⟩
    obtain ⟨other,mem,len,same⟩ := cover.replay path valid
    exact ⟨other,mem,⟨out,by simpa only [System.replay,same] using run,issue⟩,len⟩
  have spec := m.findRoute_sound (actions := inputs) (limit := limit) (goal := goal) rfl
  cases h : m.findRoute inputs limit goal <;> rw [h] at spec
  · obtain ⟨⟨mem,issue⟩,bound,shortest⟩ := spec
    refine ⟨⟨fun i m => cover.1 i (mem i m),issue⟩,bound,?_⟩
    rintro path ⟨keys,fail⟩
    obtain ⟨other,subset,ok,len⟩ := replace path keys fail
    exact len ▸ shortest other ⟨subset,ok⟩
  · rintro path ⟨keys,fail⟩
    obtain ⟨other,subset,ok,_⟩ := replace path keys fail
    exact spec other ⟨subset,ok⟩
  · rintro path ⟨keys,fail⟩
    obtain ⟨other,subset,ok,len⟩ := replace path keys fail
    exact len ▸ spec other ⟨subset,ok⟩
  · trivial

theorem InputCover.findStateIssue_sound {D : Type} (cover : m.InputCover allowed inputs)
    (issue : S → Option D) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ i ∈ path, allowed i) ∧
      ∃ out, m.replay path = some out ∧ (issue out.state).isSome)
      limit (m.findStateIssue issue inputs limit).route := by
  rw [m.findStateIssue_route]
  exact cover.route_sound limit _

end Gamelib.System
