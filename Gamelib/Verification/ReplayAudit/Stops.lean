import Gamelib.Verification.ReplayAudit.Inspect
import Gamelib.Verification.Reachability.Search

/-! Filter first stops and trim a recording to the accepted or rejected input that stopped it. -/

namespace Gamelib

/-- Select the first stop in a replay. Each predicate depends only on
the current state, attempted input and immediate result. -/
structure StopFilter (S A E D : Type) where
  opening : S → D → Bool := fun _ _ => false
  rejected : S → A → Bool := fun _ _ => false
  failed : S → A → Change S E → D → Bool := fun _ _ _ _ => false

namespace StopFilter
variable {S A E D : Type}

def accepts (f : StopFilter S A E D) : ReplayReport S A E D → Bool
  | .passed _ => false
  | .opening s err => f.opening s err
  | .rejected _ s a => f.rejected s a
  | .failed _ s a t es err => f.failed s a ⟨t,es⟩ err

def diagnostic (test : D → Bool) : StopFilter S A E D where
  opening _ := test
  failed _ _ _ := test

theorem diagnostic_accepts (test : D → Bool) (r : ReplayReport S A E D) :
    (diagnostic test).accepts r = r.diagnostic.any test := by
  cases r <;> rfl

end StopFilter

namespace ReplayAudit
variable {S A E D : Type} (p : ReplayAudit S A E D) (game : System S A E)
  (f : StopFilter S A E D)

-- A matching stop reaches the absorbing goal. Other stops close the branch.
private def monitor : System (Option S) A Unit :=
  ⟨some game.initial,fun current a =>
    match current with
    | none => some ⟨none,[]⟩
    | some s =>
      match game.step s a with
      | none => if f.rejected s a then some ⟨none,[]⟩ else none
      | some out =>
        match p.step s a out with
        | none => some ⟨some out.state,[]⟩
        | some err => if f.failed s a out err then some ⟨none,[]⟩ else none⟩

private theorem monitor_hit (path : List A) :
    (p.monitor game f).endpoint none path = some none := by
  induction path with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem monitor_iff (s : S) (i : Nat) (path : List A) :
    (p.monitor game f).endpoint (some s) path = some none ↔
      f.accepts (p.inspectFrom game s i path) := by
  induction path generalizing s i with
  | nil => simp [System.endpoint,inspectFrom,StopFilter.accepts]
  | cons a rest ih =>
    rw [System.endpoint,inspectFrom]
    have done := p.monitor_hit game f rest
    cases step : game.step s a with
    | none =>
      cases h : f.rejected s a <;> simp [monitor,step,h,StopFilter.accepts] at done ⊢
      exact done
    | some out =>
      cases issue : p.step s a out with
      | none => simpa [monitor,step,issue] using ih out.state (i+1)
      | some err =>
        cases h : f.failed s a out err <;> simp [monitor,step,issue,h,StopFilter.accepts] at done ⊢
        exact done

variable [DecidableEq S] [Hashable S] [DecidableEq A]

/-- Find a shortest path whose first stop matches the filter. A different
failure or rejection blocks the rest of that path. -/
def findStop (actions : List A) (limit : Nat) : RouteResult A :=
  match p.initial game.initial with
  | some err => if f.opening game.initial err then .found [] else .unreachable
  | none => (p.monitor game f).findRoute actions limit Option.isNone

theorem findStop_spec (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧ f.accepts (p.inspect game path))
      limit (p.findStop game f actions limit) := by
  cases h : p.initial game.initial with
  | some err =>
    cases sel : f.opening game.initial err <;>
      simp [findStop,inspect,h,sel,StopFilter.accepts,RouteResult.Spec]
  | none =>
    simp only [findStop,inspect,h]
    apply RouteResult.Spec.transfer ((p.monitor game f).findRoute_sound rfl)
    intro path
    unfold System.Reaches
    rw [← p.monitor_iff game f game.initial 0 path,System.endpoint_eq]
    simp [System.replay,Option.map_eq_some_iff,
      show (p.monitor game f).initial = some game.initial from rfl]

theorem findStop_diagnostic (test : D → Bool) (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧ (p.diagnose game path).any test)
      limit (p.findStop game (.diagnostic test) actions limit) := by
  simpa only [StopFilter.diagnostic_accepts,inspect_diagnostic] using
    p.findStop_spec game (.diagnostic test) actions limit

end ReplayAudit
end Gamelib

namespace Gamelib

/-- Keep the attempted inputs through the first stop, including a rejection. -/
def ReplayReport.trim {S A E D : Type} (report : ReplayReport S A E D) (path : List A) : List A :=
  match report with
  | .passed _ => path
  | .opening .. => []
  | .rejected n .. | .failed n .. => path.take (n+1)

namespace ReplayAudit
variable {S A E D : Type} (p : ReplayAudit S A E D) (game : System S A E)

theorem inspect_trim (path : List A) :
    p.inspect game ((p.inspect game path).trim path) = p.inspect game path := by
  have spec := p.inspect_spec game path
  cases hit : p.inspect game path with
  | passed => exact hit
  | opening s err =>
    rw [hit] at spec
    obtain ⟨rfl,bad⟩ := spec
    simp [inspect,bad]
  | failed => exact (p.inspect_failed_prefix game hit).2
  | rejected =>
    rw [hit] at spec
    obtain ⟨start,⟨prior,rest,signals,rfl,rfl,run,ok⟩,step⟩ := spec
    rw [inspect,start]
    simp [ReplayReport.trim,List.take_append,List.take_of_length_le]
    rw [p.inspectFrom_append game run ok]
    simp [inspectFrom,step]

theorem findStop_trim [DecidableEq S] [Hashable S] [DecidableEq A]
    {f : StopFilter S A E D} {actions : List A} {limit : Nat} {path : List A}
    (found : p.findStop game f actions limit = .found path) :
    (p.inspect game path).trim path = path := by
  have cert := p.findStop_spec game f actions limit
  rw [found] at cert
  obtain ⟨⟨allowed,hit⟩,_,shortest⟩ := cert
  have sub : ((p.inspect game path).trim path) <+: path := by
    cases p.inspect game path <;> simp [ReplayReport.trim,List.take_prefix]
  have le := shortest _ ⟨fun a h => allowed a (sub.mem h),by rw [p.inspect_trim]; exact hit⟩
  exact sub.eq_of_length (Nat.le_antisymm sub.length_le le)

end ReplayAudit
end Gamelib
