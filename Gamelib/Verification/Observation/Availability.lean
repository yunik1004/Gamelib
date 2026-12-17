import Gamelib.Core.Foundation.Lists
import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Grouping.Memo
import Gamelib.Verification.Observation.Coverage
import Gamelib.Verification.Observation.Reports
import Gamelib.Verification.Reachability.Permitted
import Std.Data.HashMap
import Std.Data.HashSet

/-! Compare a game's input menus with the steps it accepts. -/

namespace Gamelib.System
variable {S A E : Type} (m : System S A E) [DecidableEq A]
  (buttons candidates : S → List A)

/-- Check displayed inputs first, then additional candidates in their original order. -/
def availabilityAttempts (s : S) := (buttons s ++ candidates s).eraseDups

theorem mem_availabilityAttempts (s : S) (a : A) :
    a ∈ availabilityAttempts buttons candidates s ↔ a ∈ buttons s ∨ a ∈ candidates s := by
  simp [availabilityAttempts]

/-- A clean setup that replays successfully uses only displayed inputs. -/
theorem permitted_of_availability {s t : S} {setup : List A}
    (clean : m.firstInputIssue (availabilityIssue fun x a => (buttons x).contains a)
      s setup = none) (run : m.endpoint s setup = some t) :
    m.Permitted buttons s setup := by
  induction setup generalizing s with
  | nil => trivial
  | cons a rest ih =>
    cases step : m.step s a with
    | none => simp [endpoint,step] at run
    | some c =>
      simp [endpoint,step] at run
      by_cases shown : a ∈ buttons s
      · simp [firstInputIssue,step,availabilityIssue,shown] at clean
        exact ⟨shown,by simp [step,ih clean run]⟩
      · simp [firstInputIssue,step,availabilityIssue,shown] at clean

variable [DecidableEq S] [Hashable S] (limit : Nat)

/-- Find a shortest mismatch, counting the final attempt. A displayed input
may be rejected, or an extra candidate may succeed despite being hidden. -/
def diagnoseAvailabilityBy :=
  m.diagnoseInputIssueBy (availabilityIssue fun s a => (buttons s).contains a)
    (availabilityAttempts buttons candidates) limit

/-- Use the same extra candidates in every state. -/
def diagnoseAvailability (inputs : List A) (limit : Nat) :=
  m.diagnoseAvailabilityBy buttons (fun _ => inputs) limit

section Indexed
variable [Hashable A]

-- Inspect a bounded prefix. Short menus avoid allocating two hash sets.
private def prepareMenu (shown extra : List A) : (A → Bool) × List A :=
  let all := shown ++ extra
  if (all.drop 4).isEmpty then (shown.contains, all.eraseDups)
  else
    let visible := Std.HashSet.ofList shown
    (visible.contains, distinctFirst all)

private theorem prepareMenu_eq (shown extra : List A) :
    prepareMenu shown extra = (shown.contains, (shown ++ extra).eraseDups) := by
  have visible : (Std.HashSet.ofList shown).contains = shown.contains := by
    funext a
    simp
  simp [prepareMenu,visible,distinctFirst_eq]

-- Delay menu construction until the search asks for this screen.
private def menuAt (s : S) : Thunk ((A → Bool) × List A) :=
  Thunk.mk fun _ => prepareMenu (buttons s) (candidates s)

private def menus (states : List S) :=
  Grouping.Internal.buildFirst id (menuAt buttons candidates) states

private def enabledAt (cache : Std.HashMap S (Thunk ((A → Bool) × List A)))
    (s : S) : A → Bool :=
  match cache[s]? with
  | some entry => entry.get.1
  | none => (buttons s).contains

private def attemptsAt (cache : Std.HashMap S (Thunk ((A → Bool) × List A))) (s : S) :=
  match cache[s]? with
  | some entry => entry.get.2
  | none => distinctFirst (buttons s ++ candidates s)

/-- Cache button membership and ordered attempts for the listed states on first use.
Unlisted states still participate in the search. The limit includes the last attempt. -/
def diagnoseAvailabilityByIndexed (states : List S) (limit : Nat) :=
  let cache := menus buttons candidates states
  m.diagnoseInputIssueBy (availabilityIssue (enabledAt buttons cache))
    (attemptsAt buttons candidates cache) limit

private theorem menu_lookup (states : List S) (s : S) :
    let cache := menus buttons candidates states
    enabledAt buttons cache s = (buttons s).contains ∧
      attemptsAt buttons candidates cache s = availabilityAttempts buttons candidates s := by
  simp only [enabledAt,attemptsAt,menus,Grouping.Internal.buildFirst_eq,firstByKey_eq,id_eq]
  cases found : states.find? (fun x => x == s) with
  | none => simp [availabilityAttempts,distinctFirst_eq]
  | some t =>
    have eq : t = s := by simpa using List.find?_some found
    subst t
    change (prepareMenu (buttons s) (candidates s)).1 = _ ∧
      (prepareMenu (buttons s) (candidates s)).2 = _
    rw [prepareMenu_eq]
    exact ⟨rfl,rfl⟩

/-- The cache hints never change the selected trace, diagnostic or search status. -/
@[simp] theorem diagnoseAvailabilityByIndexed_eq (states : List S) (limit : Nat) :
    m.diagnoseAvailabilityByIndexed buttons candidates states limit =
      m.diagnoseAvailabilityBy buttons candidates limit := by
  have shown := funext fun s => (menu_lookup buttons candidates states s).1
  have order := funext fun s => (menu_lookup buttons candidates states s).2
  simp only [diagnoseAvailabilityByIndexed,shown,order,diagnoseAvailabilityBy]

end Indexed

theorem diagnoseAvailabilityBy_route :
    (m.diagnoseAvailabilityBy buttons candidates limit).route =
      m.findInputIssueBy (availabilityIssue fun s a => (buttons s).contains a)
        (availabilityAttempts buttons candidates) limit :=
  m.diagnoseInputIssueBy_route ..

/-- A replayable setup leads to the reported response. The reported signals
come from the last step only. -/
theorem diagnoseAvailabilityBy_sound :
    match m.diagnoseAvailabilityBy buttons candidates limit with
    | .rejected setup s a d =>
      m.Permitted buttons m.initial setup ∧ m.endpoint m.initial setup = some s ∧
      a ∈ buttons s ∧ m.step s a = none ∧ d = .unexpectedRejection a
    | .failed setup s a t events d =>
      m.Permitted buttons m.initial setup ∧ m.endpoint m.initial setup = some s ∧
      a ∉ buttons s ∧ a ∈ candidates s ∧ m.step s a = some ⟨t,events⟩ ∧
      d = .unexpectedAcceptance a
    | _ => True := by
  let check := @availabilityIssue S A E (fun s a => (buttons s).contains a)
  let attempts := availabilityAttempts buttons candidates
  have evidence := (m.diagnoseInputIssueBy_sound check attempts limit).2
  have cert := m.findInputIssueBy_sound check attempts limit
  rw [← m.diagnoseInputIssueBy_route] at cert
  unfold diagnoseAvailabilityBy
  cases report : m.diagnoseInputIssueBy check attempts limit <;>
    rw [report] at evidence cert <;> try trivial
  case rejected xs s a d =>
    obtain ⟨run,clean,step,why,_⟩ := evidence
    by_cases h : a ∈ buttons s <;> simp [check,availabilityIssue,h] at why
    exact ⟨m.permitted_of_availability buttons clean run,run,h,step,why.symm⟩
  case failed xs s a t events d =>
    obtain ⟨run,clean,step,why,_⟩ := evidence
    by_cases h : a ∈ buttons s <;> simp [check,availabilityIssue,h] at why
    have listed := ((m.permitted_append attempts run [a]).mp cert.1.1).2.1
    exact ⟨m.permitted_of_availability buttons clean run,run,h,
      ((mem_availabilityAttempts buttons candidates s a).mp listed).resolve_left h,step,why.symm⟩

/-- Only hidden accepted inputs need extra candidates. Under this condition
the shortest failure and exclusion bounds apply to every attempted recording. -/
theorem diagnoseAvailabilityBy_sound_of_coverage
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∉ buttons s → a ∈ candidates s) :
    let check := @availabilityIssue S A E (fun s a => (buttons s).contains a)
    RouteResult.Spec (fun path => m.firstInputIssue check m.initial path.dropLast = none ∧
      (m.firstInputIssue check m.initial path).isSome)
      limit (m.diagnoseAvailabilityBy buttons candidates limit).route := by
  rw [m.diagnoseAvailabilityBy_route]
  apply m.findInputIssueBy_sound_of_coverage
  intro s seen a hit
  rw [mem_availabilityAttempts]
  by_cases shown : a ∈ buttons s
  · exact .inl shown
  cases step : m.step s a with
  | none => simp [step,availabilityIssue,shown] at hit
  | some c => exact .inr (covers s seen a c step shown)

/-- After exhaustive exclusion the menu lists exactly the accepted inputs
at every reachable state. -/
theorem diagnoseAvailabilityBy_iff
    (clear : m.diagnoseAvailabilityBy buttons candidates limit = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∉ buttons s → a ∈ candidates s)
    {s : S} (seen : m.Reachable s) (a : A) :
    a ∈ buttons s ↔ ∃ c, m.step s a = some c := by
  have excluded := (m.diagnoseAvailabilityBy_route buttons candidates limit).symm
  rw [clear] at excluded
  have eq := m.availabilityBy_eq _ excluded (by
    intro t reach b hit
    rw [mem_availabilityAttempts]
    by_cases shown : b ∈ buttons t
    · exact .inl shown
    have accepted := hit.resolve_left (by simp [shown])
    obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp accepted
    exact .inr (covers t reach b c h shown)) seen a
  simpa [Option.isSome_iff_exists] using Bool.eq_iff_iff.mp eq

theorem diagnoseAvailability_iff {inputs : List A} {limit : Nat}
    (clear : m.diagnoseAvailability buttons inputs limit = .unreachable)
    (complete : ∀ a, a ∈ inputs) {s : S} (seen : m.Reachable s) (a : A) :
    a ∈ buttons s ↔ ∃ c, m.step s a = some c :=
  m.diagnoseAvailabilityBy_iff buttons (fun _ => inputs) limit clear
    (fun _ _ b _ _ _ => complete b) seen a

end Gamelib.System
