import Gamelib.Verification.ReplayAudit.Inspect
import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Reachability.Result
import Gamelib.Verification.Observation.Coverage

/-! Search for shortest audit failures and inspect the resulting recording. -/

namespace Gamelib.ReplayAudit
variable {S A E D F : Type} (p : ReplayAudit S A E D) (q : ReplayAudit S A E F)
  (game : System S A E)

section Search
variable [DecidableEq S] [Hashable S] [DecidableEq A]

def findIssue (actions : List A) (limit : Nat) : RouteResult A :=
  match p.initial game.initial with
  | some _ => .found []
  | none => game.findInputIssue p.issue actions limit

/-- Audits that stop on the same inputs return the same route and cutoff
status, even if they carry different kinds of evidence. -/
theorem findIssue_congr {F : Type} (p : ReplayAudit S A E D) (q : ReplayAudit S A E F)
    (opening : p.initial game.initial = none ↔ q.initial game.initial = none)
    (agree : ∀ s a out, game.step s a = some out → (p.step s a out = none ↔ q.step s a out = none))
    (actions : List A) (limit : Nat) :
    p.findIssue game actions limit = q.findIssue game actions limit := by
  cases h : p.initial game.initial <;> cases j : q.initial game.initial <;>
    simp [findIssue,h,j] at opening ⊢
  apply game.findInputIssue_congr
  intro s a
  cases step : game.step s a with
  | none => rfl
  | some out =>
    apply Bool.eq_iff_iff.mpr
    simp [issue,Option.isSome_iff_ne_none,agree s a out step]

/-- Changing the diagnostic type preserves the exact route and exclusion status. -/
@[simp] theorem findIssue_map (actions : List A) (limit : Nat) (f : D → F) :
    (p.map f).findIssue game actions limit = p.findIssue game actions limit := by
  apply findIssue_congr <;> simp [map]

theorem findIssue_spec (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧ (p.diagnose game path).isSome)
      limit (p.findIssue game actions limit) := by
  cases h : p.initial game.initial with
  | none => simpa [findIssue,diagnose,h] using game.findInputIssue_sound p.issue actions limit
  | some => simp [findIssue,diagnose,h,RouteResult.Spec]

/-- The combined search minimizes path length across both audits. -/
theorem combine_findIssue_spec (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ((p.diagnose game path).isSome ∨ (q.diagnose game path).isSome))
      limit ((p.combine q).findIssue game actions limit) := by
  apply ((p.combine q).findIssue_spec game actions limit).transfer
  intro path
  have clear := p.combine_diagnose_none q game path
  cases x : p.diagnose game path <;> cases y : q.diagnose game path <;>
    cases z : (p.combine q).diagnose game path <;> simp [x,y,z] at clear ⊢

theorem findIssue_last {actions : List A} {limit : Nat} {path : List A}
    (found : p.findIssue game actions limit = .found path) :
    (path = [] ∧ (p.initial game.initial).isSome) ∨
    ∃ setup a before out err, path = setup ++ [a] ∧ game.replay setup = some before ∧
      game.step before.state a = some out ∧ p.step before.state a out = some err ∧
      p.diagnose game path = some err := by
  cases h : p.initial game.initial with
  | some =>
    simp [findIssue,h] at found
    exact .inl ⟨found,by simp⟩
  | none =>
    simp only [findIssue,h] at found
    obtain ⟨setup,a,before,err,eq,run,hit,first⟩ := game.findInputIssue_last p.issue found
    cases step : game.step before.state a with
    | none => simp [issue,step] at hit
    | some out =>
      exact .inr ⟨setup,a,before,out,err,eq,run,step,by simpa [issue,step] using hit,
        by simpa [diagnose,h] using first⟩

theorem findIssue_unreachable {actions : List A} {limit : Nat}
    (clear : p.findIssue game actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions) :
    p.Valid game := by
  cases h : p.initial game.initial with
  | some => simp [findIssue,h] at clear
  | none =>
    simp only [findIssue,h] at clear
    exact ⟨h,fun _ seen _ _ step =>
      game.findInputIssue_unreachable p.issue clear covers seen step⟩

end Search

theorem findIssue_inspect [DecidableEq S] [Hashable S] [DecidableEq A]
    {actions : List A} {limit : Nat} {path : List A}
    (found : p.findIssue game actions limit = .found path) :
    (path = [] ∧ ∃ err, p.inspect game path = .opening game.initial err) ∨
    ∃ n s a t es d, p.inspect game path = .failed n s a t es d ∧ n+1 = path.length := by
  have cert := p.findIssue_spec game actions limit
  rw [found] at cert
  obtain ⟨⟨allowed,bad⟩,_,shortest⟩ := cert
  rw [← p.inspect_diagnostic] at bad
  cases hit : p.inspect game path with
  | passed | rejected => rw [hit] at bad; contradiction
  | opening s err =>
    have spec := p.inspect_spec game path
    rw [hit] at spec
    obtain ⟨rfl,start⟩ := spec
    have le := shortest [] ⟨by simp,by simp [diagnose,start]⟩
    exact .inl ⟨by simpa using le,err,rfl⟩
  | failed n s a t es d =>
    obtain ⟨bound,same⟩ := p.inspect_failed_prefix game hit
    have le := shortest (path.take (n+1)) ⟨fun x h => allowed x (List.mem_of_mem_take h),by
      rw [← p.inspect_diagnostic,same]; rfl⟩
    rw [List.length_take] at le
    exact .inr ⟨n,s,a,t,es,d,rfl,by omega⟩

end Gamelib.ReplayAudit
