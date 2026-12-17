import Gamelib.Verification.Reachability.Search

/-! Find a shortest path to a failing state and recover its diagnostic. -/

namespace Gamelib.System

variable {S A E : Type} [BEq S] [Hashable S] (m : System S A E)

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

/-- Relabeling a state check preserves the chosen endpoint, including ties. -/
theorem findStateIssueBy_map {F : Type} (f : D → F) :
    m.findStateIssueBy (fun s => (issue s).map f) actions limit =
      (m.findStateIssueBy issue actions limit).map f := by
  simp only [findStateIssueBy,Option.isSome_map]
  cases m.findRouteBy actions limit (fun s => (issue s).isSome) with
  | found path =>
    simp only
    cases m.endpoint m.initial path with
    | none => rfl
    | some s => simp only; cases issue s <;> rfl
  | unreachable | cutoff | invalidCertificate => rfl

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

theorem findStateIssue_map {F : Type} (f : D → F) :
    m.findStateIssue (fun s => (issue s).map f) actions limit =
      (m.findStateIssue issue actions limit).map f :=
  m.findStateIssueBy_map issue (fun _ => actions) limit f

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

end Gamelib.System
