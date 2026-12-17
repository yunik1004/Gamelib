import Gamelib.Core.IndexedSearch
import Gamelib.Presentation.Assembly.Index
import Gamelib.Presentation.Representation.ColorIssues
import Gamelib.Verification.Reachability.Issues

/-! Trace a missing mount or a rejected visual requirement back to a shortest input sequence. -/

namespace Gamelib

/-- Keep the requested path. A resolved asset carries its ID, the zero-based
index of the first failed rule and the value that failed it. -/
inductive AppearanceIssue (I K G M : Type) where
  | broken (location : MountPath I K) (reason : PathFailure I K)
  | rejected (location : MountPath I K) (id : I) (index : Nat) (detail : VisualRule.Issue I G M)
  deriving DecidableEq, Repr

namespace Assembly
variable {I K G M : Type} [DecidableEq I] [DecidableEq K] [DecidableEq G] [DecidableEq M]

section Check
variable (parts : Assembly I K (Visual G M RGB)) (location : MountPath I K)
  (rules : List (VisualRule I G M RGB))

/-- Resolve one required path by first match, even for an empty rule list.
Stop at the first broken link or rejected rule. Check unrelated links,
duplicate declarations and cycles separately with the assembly audit. -/
def firstAppearanceIssue? : Option (AppearanceIssue I K G M) :=
  match parts.foldPath (fun _ _ => ()) () location.root location.path with
  | .error e => some (.broken location e)
  | .ok (_,p) =>
    let first := findSomeIndexed? (fun _ => true)
      (fun r i => (r.issue? p.asset).map (i,·)) 0 rules
    first.map fun (i,d) => .rejected location p.asset.id i d

theorem firstAppearanceIssue?_broken_iff (e : PathFailure I K) :
    parts.firstAppearanceIssue? location rules = some (.broken location e) ↔
      parts.foldPath (fun _ _ => ()) () location.root location.path = .error e := by
  unfold firstAppearanceIssue?
  cases parts.foldPath (fun _ _ => ()) () location.root location.path <;>
    simp [Option.map_eq_some_iff]

/-- On a resolved path the diagnostic agrees with the full visual report. -/
theorem firstAppearanceIssue?_resolved {asset : Asset I (Visual G M RGB)}
    (hit : parts.resolve location.root location.path = some asset) :
    parts.firstAppearanceIssue? location rules =
      (VisualRule.issues rules asset).head?.map fun (i,d) => .rejected location asset.id i d := by
  rw [← parts.foldPath_resolve (fun _ _ => ()) ()] at hit
  unfold firstAppearanceIssue?
  generalize parts.foldPath (fun _ _ => ()) () location.root location.path = result at hit ⊢
  cases result with
  | error => contradiction
  | ok result =>
    obtain ⟨_,p⟩ := result
    cases hit
    simp only [findSomeIndexed?_all,VisualRule.issues]

/-- Recover the resolved asset and offending rule. Every earlier rule accepted
the same asset, even when the list contains duplicate requirements. -/
theorem firstAppearanceIssue?_rejected_at {id : I} {i : Nat} {detail : VisualRule.Issue I G M}
    (failed : parts.firstAppearanceIssue? location rules = some (.rejected location id i detail)) :
    ∃ asset rule, parts.resolve location.root location.path = some asset ∧ asset.id = id ∧
      rules[i]? = some rule ∧ rule.issue? asset = some detail ∧
      ∀ j < i, ∀ r, rules[j]? = some r → r.accepts asset := by
  cases hit : parts.resolve location.root location.path with
  | none =>
    rw [← parts.foldPath_resolve (fun _ _ => ()) ()] at hit
    unfold firstAppearanceIssue? at failed
    generalize parts.foldPath (fun _ _ => ()) () location.root location.path = result at hit failed
    cases result <;> simp [Except.toOption] at hit failed
  | some asset =>
    rw [parts.firstAppearanceIssue?_resolved location rules hit] at failed
    obtain ⟨⟨k,d⟩,head,eq⟩ := Option.map_eq_some_iff.mp failed
    cases eq
    rw [VisualRule.issues,List.head?_filterMap,List.findSome?_eq_some_iff] at head
    obtain ⟨before,⟨rule,index⟩,after,split,failure,prior⟩ := head
    obtain ⟨why,found,eq⟩ := Option.map_eq_some_iff.mp failure
    cases eq
    have atIndex : rules.zipIdx[before.length]? = some (rule,i) := by
      rw [split,List.getElem?_append_right (Nat.le_refl _)]
      simp
    rw [List.getElem?_zipIdx] at atIndex
    simp only [Nat.zero_add,Option.map_eq_some_iff,Prod.mk.injEq] at atIndex
    obtain ⟨actual,row,rfl,rfl⟩ := atIndex
    refine ⟨asset,actual,rfl,rfl,row,found,?_⟩
    intro j lt r h
    have mem : before[j]? = some (r,j) := by
      rw [← List.getElem?_append_left (l₂ := (actual,before.length) :: after) lt,← split]
      simp [h]
    simpa [VisualRule.issue?_eq_none_iff] using prior _ (List.mem_of_getElem? mem)

theorem firstAppearanceIssue?_eq_none_iff :
    parts.firstAppearanceIssue? location rules = none ↔
      ∃ asset, parts.resolve location.root location.path = some asset ∧
        rules.all (·.accepts asset) := by
  cases h : parts.resolve location.root location.path with
  | none =>
    rw [← parts.foldPath_resolve (fun _ _ => ()) ()] at h
    unfold firstAppearanceIssue?
    generalize parts.foldPath (fun _ _ => ()) () location.root location.path = result at h ⊢
    cases result <;> simp_all [Except.toOption]
  | some asset =>
    rw [parts.firstAppearanceIssue?_resolved location rules h]
    simp [VisualRule.issues_eq_nil_iff]

end Check

variable {S A E : Type} [DecidableEq S] [Hashable S] [DecidableEq A]
  (parts : S → Assembly I K (Visual G M RGB)) (location : S → MountPath I K)
  (rules : S → List (VisualRule I G M RGB)) (game : System S A E)

/-- Find a shortest sequence of accepted inputs exposing a bad mount or appearance.
Check the opening state and all depths through the inclusive limit. -/
def findAppearanceIssue (actions : List A) (limit : Nat) :=
  game.findStateIssue (fun s => (parts s).firstAppearanceIssue? (location s) (rules s)) actions limit

theorem findAppearanceIssue_sound (actions : List A) (limit : Nat) :
    game.RouteSpec actions limit (fun s =>
      !((parts s).resolve (location s).root (location s).path).any fun a => (rules s).all (·.accepts a))
      (findAppearanceIssue parts location rules game actions limit).route := by
  have eq (s : S) : ((parts s).firstAppearanceIssue? (location s) (rules s)).isSome =
      !(((parts s).resolve (location s).root (location s).path).any fun a => (rules s).all (·.accepts a)) := by
    rw [Bool.eq_iff_iff]
    cases h : (parts s).resolve (location s).root (location s).path <;>
      simp [Option.isSome_iff_ne_none,firstAppearanceIssue?_eq_none_iff,h]
  simp only [← eq,findAppearanceIssue]
  exact game.findStateIssue_sound _ _ _

theorem findAppearanceIssue_found {actions : List A} {limit : Nat} {path : List A} {s : S}
    {issue : AppearanceIssue I K G M}
    (hit : findAppearanceIssue parts location rules game actions limit = .found path s issue) :
    game.endpoint game.initial path = some s ∧
      (parts s).firstAppearanceIssue? (location s) (rules s) = some issue :=
  game.findStateIssue_found _ _ _ hit

/-- With all enabled inputs covered, exhaustive exclusion proves that the path
resolves and every rule passes at every reachable state. -/
theorem appearance_of_unreachable {actions : List A} {limit : Nat}
    (clear : findAppearanceIssue parts location rules game actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions) :
    ∀ s, game.Reachable s → ∃ asset,
      (parts s).resolve (location s).root (location s).path = some asset ∧
        (rules s).all (·.accepts asset) := by
  intro s reach
  have route := game.findStateIssue_route
    (fun s => (parts s).firstAppearanceIssue? (location s) (rules s)) actions limit
  unfold findAppearanceIssue at clear
  rw [clear,RouteReport.route] at route
  apply (parts s).firstAppearanceIssue?_eq_none_iff (location s) (rules s) |>.mp
  simpa using game.findRoute_unreachable route.symm covers reach

end Assembly
end Gamelib
