import Gamelib.Verification.Reachability.Issues
import Gamelib.Verification.Reachability.Permitted
import Gamelib.Verification.Reachability.Path
import Gamelib.Verification.Reachability.Result
import Gamelib.Simulation.Dynamics.Reachability

/-! Find accepted inputs that a state-dependent menu leaves out. -/

namespace Gamelib.System
variable {S A E : Type} (m : System S A E) (choices : S → List A)

/-- A successful step exists outside this state's menu. -/
def OmitsInput (s : S) := ∃ a c, m.step s a = some c ∧ a ∉ choices s

variable [DecidableEq A]

/-- First accepted candidate absent from the current menu, in candidate order. -/
def missingInput? (candidates : List A) (s : S) :=
  let shown := choices s
  candidates.find? fun a => !shown.contains a && (m.step s a).isSome

theorem missingInput_isSome (candidates : List A) (s : S) :
    (m.missingInput? choices candidates s).isSome ↔
      ∃ a ∈ candidates, a ∉ choices s ∧ ∃ c, m.step s a = some c := by
  rw [missingInput?,List.find?_isSome]
  simp [Option.isSome_iff_exists]

variable [BEq S] [Hashable S] (candidates : S → List A) (limit : Nat)

/-- Follow menu inputs to a state with a missing candidate. The path and the
depth limit count setup inputs only. The report stores the omitted input separately. -/
def findMissingInputBy : RouteReport S A A :=
  m.findStateIssueBy (fun s => m.missingInput? choices (candidates s) s) choices limit

/-- Audit every reached menu against the same candidate list. -/
def findMissingInput (inputs : List A) (limit : Nat) : RouteReport S A A :=
  m.findMissingInputBy choices (fun _ => inputs) limit

variable [LawfulBEq S]

theorem findMissingInputBy_sound :
    RouteResult.Spec (m.ReachesBy choices fun s => (m.missingInput? choices (candidates s) s).isSome)
      limit (m.findMissingInputBy choices candidates limit).route :=
  m.findStateIssueBy_sound _ choices limit

theorem findMissingInputBy_found {xs : List A} {s : S} {a : A}
    (hit : m.findMissingInputBy choices candidates limit = .found xs s a) :
    m.Permitted choices m.initial xs ∧ m.endpoint m.initial xs = some s ∧
      a ∈ candidates s ∧ a ∉ choices s ∧ ∃ c, m.step s a = some c := by
  have spec := m.findMissingInputBy_sound choices candidates limit
  rw [hit,RouteReport.route,RouteResult.Spec] at spec
  obtain ⟨run,why⟩ := m.findStateIssueBy_found
    (fun t => m.missingInput? choices (candidates t) t) choices limit hit
  unfold missingInput? at why
  have h := List.find?_some why
  simp [Option.isSome_iff_exists] at h
  exact ⟨spec.1.1,run,List.mem_of_find?_eq_some why,h⟩

-- Stop before the first unlisted action. If there is none, keep the entire path.
omit [BEq S] [Hashable S] [LawfulBEq S] in
private theorem omission_prefix
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∉ choices s → a ∈ candidates s)
    {s : S} (reach : m.Reachable s) {xs : List A} {out : Change S E}
    (run : m.runFrom s xs = some out) (bad : m.OmitsInput choices out.state) :
    ∃ ys, ys.length ≤ xs.length ∧ m.Permitted choices s ys ∧ ∃ d, m.runFrom s ys = some d ∧
      (m.missingInput? choices (candidates d.state) d.state).isSome := by
  induction xs generalizing s out with
  | nil =>
    simp [runFrom] at run
    subst out
    obtain ⟨a,c,step,hidden⟩ := bad
    exact ⟨[],Nat.le_refl _,trivial,⟨s,[]⟩,rfl,(m.missingInput_isSome choices _ _).mpr
      ⟨a,covers s reach a c step hidden,hidden,c,step⟩⟩
  | cons a xs ih =>
    cases step : m.step s a with
    | none => simp [runFrom,step] at run
    | some c =>
      by_cases listed : a ∈ choices s
      · cases tail : m.runFrom c.state xs with
        | none => simp [runFrom,step,tail] at run
        | some last =>
          simp [runFrom,step,tail] at run
          subst out
          obtain ⟨ys,len,ok,d,h,hit⟩ := ih (.next reach step) tail bad
          exact ⟨a::ys,Nat.succ_le_succ len,⟨listed,by simp [step,ok]⟩,
            ⟨d.state,c.signals ++ d.signals⟩,by simp [runFrom,step,h],hit⟩
      · exact ⟨[],Nat.zero_le _,trivial,⟨s,[]⟩,rfl,(m.missingInput_isSome choices _ _).mpr
          ⟨a,covers s reach a c step listed,listed,c,step⟩⟩

/-- If candidates include every omitted accepted input at reachable states, the
shortest setup and exclusion bounds hold even for paths that ignore the menu. -/
theorem findMissingInputBy_sound_of_coverage
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∉ choices s → a ∈ candidates s) :
    RouteResult.Spec (fun xs => ∃ out, m.replay xs = some out ∧ m.OmitsInput choices out.state)
      limit (m.findMissingInputBy choices candidates limit).route := by
  have spec := m.findMissingInputBy_sound choices candidates limit
  cases result : (m.findMissingInputBy choices candidates limit).route <;> rw [result] at spec
  · obtain ⟨⟨_,out,run,hit⟩,bound,shortest⟩ := spec
    obtain ⟨a,_,hidden,c,step⟩ := (m.missingInput_isSome choices _ _).mp hit
    refine ⟨⟨out,run,a,c,step,hidden⟩,bound,?_⟩
    rintro xs ⟨d,h,bad⟩
    obtain ⟨ys,len,ok,found⟩ := m.omission_prefix choices candidates covers .start h bad
    exact Nat.le_trans (shortest ys ⟨ok,found⟩) len
  · rintro xs ⟨d,h,bad⟩
    obtain ⟨ys,_,ok,found⟩ := m.omission_prefix choices candidates covers .start h bad
    exact spec ys ⟨ok,found⟩
  · rintro xs ⟨d,h,bad⟩
    obtain ⟨ys,len,ok,found⟩ := m.omission_prefix choices candidates covers .start h bad
    exact Nat.lt_of_lt_of_le (spec ys ⟨ok,found⟩) len
  · trivial

/-- Turn exhaustive exclusion into the coverage premise of model and route checks. -/
theorem findMissingInputBy_covers
    (clear : m.findMissingInputBy choices candidates limit = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∉ choices s → a ∈ candidates s) :
    ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ choices s := by
  have spec := m.findMissingInputBy_sound_of_coverage choices candidates limit covers
  rw [clear,RouteReport.route,RouteResult.Spec] at spec
  intro s reach a c step
  obtain ⟨xs,out,run⟩ := (m.reachable_iff_replay s).mp reach
  exact Classical.byContradiction fun hidden =>
    spec xs ⟨⟨s,out⟩,run,a,c,step,hidden⟩

theorem findMissingInput_found {inputs xs : List A} {limit : Nat} {s : S} {a : A}
    (hit : m.findMissingInput choices inputs limit = .found xs s a) :
    m.Permitted choices m.initial xs ∧ m.endpoint m.initial xs = some s ∧
      a ∈ inputs ∧ a ∉ choices s ∧ ∃ c, m.step s a = some c :=
  m.findMissingInputBy_found choices (fun _ => inputs) limit hit

theorem findMissingInput_sound (inputs : List A) (limit : Nat) :
    RouteResult.Spec (m.ReachesBy choices fun s => (m.missingInput? choices inputs s).isSome)
      limit (m.findMissingInput choices inputs limit).route :=
  m.findMissingInputBy_sound choices (fun _ => inputs) limit

theorem findMissingInput_sound_of_coverage (inputs : List A) (limit : Nat)
    (complete : ∀ a, a ∈ inputs) :
    RouteResult.Spec (fun xs => ∃ out, m.replay xs = some out ∧ m.OmitsInput choices out.state)
      limit (m.findMissingInput choices inputs limit).route :=
  m.findMissingInputBy_sound_of_coverage choices (fun _ => inputs) limit
    (fun _ _ a _ _ _ => complete a)

theorem findMissingInput_covers {inputs : List A} {limit : Nat}
    (clear : m.findMissingInput choices inputs limit = .unreachable)
    (complete : ∀ a, a ∈ inputs) :
    ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ choices s :=
  m.findMissingInputBy_covers choices (fun _ => inputs) limit clear
    (fun _ _ a _ _ _ => complete a)

end Gamelib.System
