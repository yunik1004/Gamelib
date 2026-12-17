import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Observation.Inputs

/-! Extend finite search results to covered inputs and check availability policies. -/

namespace Gamelib.System
variable {S A E D : Type} (m : System S A E)
  (issue : S → A → Option (Change S E) → Option D)

section LocalCoverage
variable {choices : S → List A} {limit : Nat}

private theorem permitted_extend {path : List A} {s t : S}
    (permitted : m.Permitted choices s path) (run : m.endpoint s path = some t)
    {a : A} (listed : a ∈ choices t) : m.Permitted choices s (path ++ [a]) := by
  induction path generalizing s with
  | nil =>
    simp [endpoint] at run
    subst t
    simp [Permitted,listed]
  | cons b rest ih =>
    refine ⟨permitted.1,fun c st => ih (permitted.2 c st) ?_⟩
    simpa [endpoint,st] using run

variable [DecidableEq S] [Hashable S] [DecidableEq A]

/-- Cover every successful step and every faulty attempt at reachable states.
Then the bounds apply to unrestricted recordings, including rejected final inputs. -/
theorem findInputIssueBy_sound_of_coverage (choices : S → List A) (limit : Nat)
    (covers : ∀ s, m.Reachable s → ∀ a,
      (m.step s a).isSome ∨ (issue s a (m.step s a)).isSome → a ∈ choices s) :
    RouteResult.Spec (fun path => m.firstInputIssue issue m.initial path.dropLast = none ∧
      (m.firstInputIssue issue m.initial path).isSome)
      limit (m.findInputIssueBy issue choices limit) := by
  apply RouteResult.Spec.transfer (m.findInputIssueBy_sound issue choices limit)
  intro path
  refine ⟨And.right,fun fault => ⟨?_,fault⟩⟩
  obtain ⟨setup,a,out,d,rfl,run,reason,_⟩ := m.firstInputIssue_last issue fault.1 fault.2
  have reached : m.endpoint m.initial setup = some out.state := by rw [endpoint_eq,run]; rfl
  rw [m.permitted_append choices reached]
  have seen := m.run_reachable .start run
  exact ⟨m.run_coveredBy (fun s h b c st => covers s h b (.inl (by simp [st]))) .start run,
    covers _ seen a (.inr (by simp [reason])),fun _ _ => trivial⟩

/-- No listed trace within the certified bound reports an issue. A rejection
without an issue can still end the trace before all inputs have run. -/
theorem findInputIssueBy_clean {path : List A}
    (bound : (m.findInputIssueBy issue choices limit).ExcludesThrough limit path.length)
    (allowed : m.Permitted choices m.initial path) :
    m.firstInputIssue issue m.initial path = none := by
  cases h : m.firstInputIssue issue m.initial path with
  | none => rfl
  | some d =>
    have prev : m.firstInputIssue issue m.initial path.dropLast = none := by
      have shorter : path.dropLast.length < path.length := by
        cases path <;> simp [firstInputIssue] at h ⊢
      have cut : ∀ (xs ys : List A) s, m.Permitted choices s (xs ++ ys) →
          m.Permitted choices s xs := by
        intro xs ys
        induction xs with
        | nil => intros; trivial
        | cons b rest ih =>
          intro s ok
          exact ⟨ok.1,fun c st => ih _ (ok.2 c st)⟩
      have prefixOk : m.Permitted choices m.initial path.dropLast := by
        obtain ⟨tail,eq⟩ := List.dropLast_prefix path
        exact cut _ tail _ (eq.symm ▸ allowed)
      exact findInputIssueBy_clean (bound.mono (Nat.le_of_lt shorter)) prefixOk
    exact ((m.findInputIssueBy_sound issue choices limit).excludes bound
      (Nat.le_refl _) ⟨allowed,prev,by simp [h]⟩).elim
termination_by path.length

/-- A listed attempt after an accepted setup is clear if the search excludes
faults through the length of the setup plus one. -/
theorem findInputIssueBy_clear_after {path : List A} {s : S} {a : A}
    (bound : (m.findInputIssueBy issue choices limit).ExcludesThrough limit (path.length + 1))
    (allowed : m.Permitted choices m.initial path)
    (setup : m.endpoint m.initial path = some s) (listed : a ∈ choices s) :
    issue s a (m.step s a) = none := by
  have clear := m.findInputIssueBy_clean issue (bound.mono (Nat.le_succ _)) allowed
  have last := m.findInputIssueBy_clean issue (limit := limit) (by simpa using bound)
    (m.permitted_extend allowed setup listed)
  simpa [m.firstInputIssue_append issue clear,setup] using last

/-- Once the search covers every enabled transition, each listed attempt is
clear at each reachable state, including listed attempts that the game rejects. -/
theorem findInputIssueBy_clear
    (clear : m.findInputIssueBy issue choices limit = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ choices s)
    {s : S} (seen : m.Reachable s) {a : A} (listed : a ∈ choices s) :
    issue s a (m.step s a) = none := by
  have trace : ∃ path, m.Permitted choices m.initial path ∧ m.endpoint m.initial path = some s := by
    clear listed
    induction seen with
    | start => exact ⟨[],trivial,rfl⟩
    | @next t b c prev step ih =>
      obtain ⟨path,allowed,setup⟩ := ih
      exact ⟨path ++ [b],m.permitted_extend allowed setup (covers t prev b c step),
        by simp [endpoint_append,setup,endpoint,step]⟩
  obtain ⟨path,allowed,setup⟩ := trace
  apply m.findInputIssueBy_clear_after issue (limit := limit) _ allowed setup listed
  rw [clear]
  trivial

end LocalCoverage

/-- The fixed-list search rules out faults on every listed trace within the bound. -/
theorem findInputIssue_clean [DecidableEq S] [Hashable S] [DecidableEq A]
    {actions path : List A} {limit : Nat}
    (bound : (m.findInputIssue issue actions limit).ExcludesThrough limit path.length)
    (allowed : ∀ a ∈ path, a ∈ actions) : m.firstInputIssue issue m.initial path = none := by
  cases h : m.firstInputIssue issue m.initial path with
  | none => rfl
  | some d =>
    exact ((m.findInputIssue_sound issue actions limit).excludes bound
      (Nat.le_refl _) ⟨allowed,by simp [h]⟩).elim

/-- Check any listed attempt after an accepted prefix. The bound counts the
attempt, including one that the game rejects. -/
theorem findInputIssue_clear_after [DecidableEq S] [Hashable S] [DecidableEq A]
    {actions path : List A} {limit : Nat}
    (bound : (m.findInputIssue issue actions limit).ExcludesThrough limit (path.length + 1))
    (allowed : ∀ b ∈ path, b ∈ actions) {out : Change S E} (run : m.replay path = some out)
    {a : A} (listed : a ∈ actions) : issue out.state a (m.step out.state a) = none := by
  cases h : issue out.state a (m.step out.state a) with
  | none => rfl
  | some d =>
    have hit := m.input_issue_at_attempt issue run (a := a) (by simp [h])
    apply False.elim
    apply (m.findInputIssue_sound issue actions limit).excludes bound
      (xs := path ++ [a]) (by simp)
    exact ⟨List.forall_mem_append.mpr ⟨allowed,by simpa using listed⟩,hit⟩

/-- With all enabled inputs covered, an exhaustive search clears each listed
attempt at every reachable state. Rejected attempts must also be listed to qualify. -/
theorem findInputIssue_clear [DecidableEq S] [Hashable S] [DecidableEq A]
    {actions : List A} {limit : Nat}
    (clear : m.findInputIssue issue actions limit = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (seen : m.Reachable s) {a : A} (listed : a ∈ actions) :
    issue s a (m.step s a) = none := by
  obtain ⟨xs,allowed,events,run⟩ := m.covered_trace covers seen
  apply m.findInputIssue_clear_after issue (limit := limit) _ allowed run listed
  rw [clear]
  trivial

/-- With complete input coverage, an exhaustive input check accepts every
successful transition from a reachable state. -/
theorem findInputIssue_unreachable [DecidableEq S] [Hashable S] [DecidableEq A]
    {actions : List A} {limit : Nat}
    (clear : m.findInputIssue issue actions limit = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (seen : m.Reachable s) {a : A} {c : Change S E}
    (step : m.step s a = some c) : issue s a (some c) = none := by
  have checked := m.findInputIssue_clear issue clear covers seen (covers s seen a c step)
  rwa [step] at checked

/-- Exhaustive local attempts cover each successful transition when the
choices include all enabled actions at every reachable state. -/
theorem findInputIssueBy_unreachable [DecidableEq S] [Hashable S] [DecidableEq A]
    {choices : S → List A} {limit : Nat}
    (clear : m.findInputIssueBy issue choices limit = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ choices s)
    {s : S} (seen : m.Reachable s) {a : A} {c : Change S E}
    (step : m.step s a = some c) : issue s a (some c) = none := by
  have checked := m.findInputIssueBy_clear issue clear covers seen (covers s seen a c step)
  rwa [step] at checked

/-- The input policy and the game disagree on whether an attempt should succeed. -/
inductive AvailabilityIssue (A : Type) where
  | unexpectedRejection (action : A)
  | unexpectedAcceptance (action : A)
  deriving DecidableEq, Repr

/-- Compare an independent input policy, such as a button's enabled flag, with
the game's actual response. Pass this check to `findInputIssue`. -/
def availabilityIssue (enabled : S → A → Bool) (s : S) (a : A)
    (out : Option (Change S E)) : Option (AvailabilityIssue A) :=
  match enabled s a, out with
  | true, none => some (.unexpectedRejection a)
  | false, some _ => some (.unexpectedAcceptance a)
  | _, _ => none

theorem availabilityIssue_eq_none (enabled : S → A → Bool) (s : S) (a : A)
    (out : Option (Change S E)) :
    availabilityIssue enabled s a out = none ↔ enabled s a = out.isSome := by
  cases h : enabled s a <;> cases out <;> simp [availabilityIssue,h]

/-- Exhaustive agreement extends to every input when the search lists every
action enabled by either side at reachable states. Inputs disabled by both sides
need no representative in the search. -/
theorem availability_eq [DecidableEq S] [Hashable S] [DecidableEq A]
    (enabled : S → A → Bool) {actions : List A} {limit : Nat}
    (clear : m.findInputIssue (availabilityIssue enabled) actions limit = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a,
      enabled s a = true ∨ (m.step s a).isSome → a ∈ actions)
    {s : S} (seen : m.Reachable s) (a : A) :
    enabled s a = (m.step s a).isSome := by
  by_cases listed : a ∈ actions
  · apply (availabilityIssue_eq_none enabled s a _).mp
    exact m.findInputIssue_clear _ clear
      (fun t rt b c step => covers t rt b (.inr (by simp [step]))) seen listed
  · have neither := mt (covers s seen a) listed
    simp at neither
    simp [neither]

/-- Exhaustive agreement extends to every input when the local choices include every
action enabled by either side at reachable states. Inputs disabled by both sides
need no representative in the search. -/
theorem availabilityBy_eq [DecidableEq S] [Hashable S] [DecidableEq A]
    (enabled : S → A → Bool) {choices : S → List A} {limit : Nat}
    (clear : m.findInputIssueBy (availabilityIssue enabled) choices limit = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a,
      enabled s a = true ∨ (m.step s a).isSome → a ∈ choices s)
    {s : S} (seen : m.Reachable s) (a : A) :
    enabled s a = (m.step s a).isSome := by
  by_cases listed : a ∈ choices s
  · apply (availabilityIssue_eq_none enabled s a _).mp
    exact m.findInputIssueBy_clear _ clear
      (fun t rt b c step => covers t rt b (.inr (by simp [step]))) seen listed
  · have neither := mt (covers s seen a) listed
    simp at neither
    simp [neither]

end Gamelib.System
