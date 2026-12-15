import Gamelib.Verification.Observation
import Gamelib.Verification.Reachability

namespace Gamelib

/-- Report an opening error or a fault on an accepted transition. -/
structure ReplayAudit (S A E D : Type) where
  initial : S → Option D := fun _ => none
  step : S → A → Change S E → Option D

namespace ReplayAudit
variable {S A E D F : Type} (p : ReplayAudit S A E D) (q : ReplayAudit S A E F)
  (game : System S A E)

private def both (first : Option D) (second : Unit → Option F) : Option (D ⊕ F) :=
  match first with
  | some err => some (.inl err)
  | none => (second ()).map Sum.inr

/-- Give the first audit priority at the same input. Stop at the
earliest issue across both audits, retaining the original diagnostic. -/
def combine : ReplayAudit S A E (D ⊕ F) where
  initial s := both (p.initial s) (fun _ => q.initial s)
  step s a out := both (p.step s a out) (fun _ => q.step s a out)

def issue (s : S) (a : A) (out : Option (Change S E)) := out.bind (p.step s a)

def diagnose (path : List A) : Option D :=
  match p.initial game.initial with
  | some err => some err
  | none => game.firstInputIssue p.issue game.initial path

def Valid : Prop :=
  p.initial game.initial = none ∧
    ∀ s, game.Reachable s → ∀ a c, game.step s a = some c → p.step s a c = none

private theorem both_none (first : Option D) (second : Unit → Option F) :
    both first second = none ↔ first = none ∧ second () = none := by
  cases first <;> simp [both]

theorem combine_valid :
    (p.combine q).Valid game ↔ p.Valid game ∧ q.Valid game := by
  simp only [Valid,combine,both_none,forall_and]
  grind

private theorem combine_steps (s : S) (path : List A) :
    game.firstInputIssue (p.combine q).issue s path = none ↔
      game.firstInputIssue p.issue s path = none ∧ game.firstInputIssue q.issue s path = none := by
  induction path generalizing s with
  | nil => simp [System.firstInputIssue]
  | cons a rest ih =>
    cases step : game.step s a with
    | none => simp [System.firstInputIssue,issue,step]
    | some out =>
      cases h : p.step s a out <;> cases k : q.step s a out <;>
        simp [System.firstInputIssue,issue,step,combine,both,h,k] at ih ⊢
      exact ih _

theorem combine_diagnose_none (path : List A) :
    (p.combine q).diagnose game path = none ↔
      p.diagnose game path = none ∧ q.diagnose game path = none := by
  have steps := p.combine_steps q game game.initial path
  cases h : p.initial game.initial <;> cases k : q.initial game.initial <;>
    simp [diagnose,combine,both,h,k] at steps ⊢
  exact steps

variable [DecidableEq S] [Hashable S] [DecidableEq A]

def findIssue (actions : List A) (limit : Nat) : RouteResult A :=
  match p.initial game.initial with
  | some _ => .found []
  | none => game.findInputIssue p.issue actions limit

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

end ReplayAudit
end Gamelib
