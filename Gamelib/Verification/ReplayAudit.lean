import Std.Data.HashMap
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

namespace Gamelib

/-- The first stop in an audit. Input indices start at zero. A failed step
reports only the signals emitted by that input. -/
inductive ReplayReport (S A E D : Type) where
  | passed (state : S)
  | opening (state : S) (error : D)
  | rejected (index : Nat) (before : S) (action : A)
  | failed (index : Nat) (before : S) (action : A) (after : S) (signals : List E) (error : D)
  deriving Repr, DecidableEq

def ReplayReport.diagnostic {S A E D : Type} : ReplayReport S A E D → Option D
  | .opening _ err | .failed _ _ _ _ _ err => some err
  | _ => none

namespace ReplayAudit
variable {S A E D : Type} (p : ReplayAudit S A E D) (game : System S A E)

private def inspectFrom (s : S) (index : Nat) : List A → ReplayReport S A E D
  | [] => .passed s
  | a :: rest =>
    match game.step s a with
    | none => .rejected index s a
    | some out =>
      match p.step s a out with
      | some err => .failed index s a out.state out.signals err
      | none => inspectFrom out.state (index+1) rest

/-- Replay once, distinguishing a rejected input from a complete, clean run. -/
def inspect (path : List A) : ReplayReport S A E D :=
  match p.initial game.initial with
  | some err => .opening game.initial err
  | none => p.inspectFrom game game.initial 0 path

theorem inspect_diagnostic (path : List A) :
    (p.inspect game path).diagnostic = p.diagnose game path := by
  have aux (s : S) (i : Nat) (xs : List A) :
      (p.inspectFrom game s i xs).diagnostic = game.firstInputIssue p.issue s xs := by
    induction xs generalizing s i with
    | nil => rfl
    | cons a rest ih =>
      cases h : game.step s a with
      | none => simp [inspectFrom,h,ReplayReport.diagnostic,System.firstInputIssue,issue]
      | some out =>
        cases k : p.step s a out <;>
          simp [inspectFrom,h,k,System.firstInputIssue,issue,ih] <;> rfl
  cases h : p.initial game.initial <;> simp [inspect,diagnose,h,aux] <;> rfl

/-- All earlier inputs replay successfully and pass the transition checks. -/
def AtInput (s : S) (offset : Nat) (path : List A) (index : Nat) (before : S) (action : A) : Prop :=
  ∃ prior rest signals, path = prior ++ action :: rest ∧ index = offset + prior.length ∧
    game.runFrom s prior = some ⟨before,signals⟩ ∧ game.firstInputIssue p.issue s prior = none

private theorem atInput_next {s : S} {a : A} {out : Change S E} {offset index : Nat}
    {path : List A} {before : S} {action : A}
    (step : game.step s a = some out) (clear : p.step s a out = none)
    (later : p.AtInput game out.state (offset+1) path index before action) :
    p.AtInput game s offset (a :: path) index before action := by
  obtain ⟨prior,rest,signals,rfl,rfl,run,ok⟩ := later
  refine ⟨a :: prior,rest,out.signals ++ signals,rfl,?_,?_,?_⟩
  · simp only [List.length_cons]; omega
  · simp [System.runFrom,step,run]
  · simp [System.firstInputIssue,issue,step,clear,ok]

private theorem inspectFrom_spec (s : S) (i : Nat) (xs : List A) :
    match p.inspectFrom game s i xs with
    | .opening .. => False
    | .passed t => ∃ signals, game.runFrom s xs = some ⟨t,signals⟩
    | .rejected n t a => p.AtInput game s i xs n t a ∧ game.step t a = none
    | .failed n t a u es d => p.AtInput game s i xs n t a ∧
      game.step t a = some ⟨u,es⟩ ∧ p.step t a ⟨u,es⟩ = some d := by
  induction xs generalizing s i with
  | nil => exact ⟨[],rfl⟩
  | cons a rest ih =>
    have here : p.AtInput game s i (a :: rest) i s a := ⟨[],rest,[],rfl,rfl,rfl,rfl⟩
    rw [inspectFrom]
    cases step : game.step s a with
    | none => exact ⟨here,step⟩
    | some out =>
      cases h : p.step s a out with
      | some err => simp only [h]; exact ⟨here,step,trivial⟩
      | none =>
        have tail := ih out.state (i+1)
        cases r : p.inspectFrom game out.state (i+1) rest <;> simp [h,r] at tail ⊢
        · obtain ⟨signals,run⟩ := tail
          exact ⟨out.signals ++ signals,by simp [System.runFrom,step,run]⟩
        · exact ⟨p.atInput_next game step h tail.1,tail.2⟩
        · exact ⟨p.atInput_next game step h tail.1,tail.2⟩
/-- A recorded stop follows a clean prefix. The reported action, state and
signals agree with the system at that input. -/
theorem inspect_spec (path : List A) :
    match p.inspect game path with
    | .opening s err => s = game.initial ∧ p.initial s = some err
    | .passed t => p.diagnose game path = none ∧ ∃ signals, game.replay path = some ⟨t,signals⟩
    | .rejected n t a => p.initial game.initial = none ∧
      p.AtInput game game.initial 0 path n t a ∧ game.step t a = none
    | .failed n t a u es d => p.initial game.initial = none ∧
      p.AtInput game game.initial 0 path n t a ∧
      game.step t a = some ⟨u,es⟩ ∧ p.step t a ⟨u,es⟩ = some d := by
  have diag := p.inspect_diagnostic game path
  have spec := p.inspectFrom_spec game game.initial 0 path
  cases h : p.initial game.initial with
  | some err => simp [inspect,h]
  | none =>
    simp only [inspect,h] at diag ⊢
    cases r : p.inspectFrom game game.initial 0 path <;> rw [r] at diag spec
    · exact ⟨diag.symm,spec⟩
    · contradiction
    · exact ⟨trivial,spec⟩
    · exact ⟨trivial,spec⟩

theorem inspect_passed_iff (path : List A) (state : S) :
    p.inspect game path = .passed state ↔
      p.diagnose game path = none ∧ ∃ signals, game.replay path = some ⟨state,signals⟩ := by
  have spec := p.inspect_spec game path
  constructor
  · intro passed
    rw [passed] at spec
    exact spec
  · rintro ⟨clear,signals,run⟩
    have diag := (p.inspect_diagnostic game path).trans clear
    cases h : p.inspect game path <;> rw [h] at spec diag
    · obtain ⟨_,_,other⟩ := spec
      simp [run] at other
      rw [other.1.symm]
    · contradiction
    · obtain ⟨_,⟨prior,rest,history,rfl,_,ok,_⟩,reject⟩ := spec
      simp [System.replay,System.run_append,ok,System.runFrom,reject] at run
    · contradiction

private theorem inspectFrom_append {prior : List A} {s : S} {out : Change S E}
    (run : game.runFrom s prior = some out)
    (clear : game.firstInputIssue p.issue s prior = none) (index : Nat) (rest : List A) :
    p.inspectFrom game s index (prior ++ rest) =
      p.inspectFrom game out.state (index + prior.length) rest := by
  induction prior generalizing index s out with
  | nil => simp [System.runFrom] at run; subst out; rfl
  | cons a xs ih =>
    cases step : game.step s a with
    | none => simp [System.runFrom,step] at run
    | some next =>
      cases tail : game.runFrom next.state xs with
      | none => simp [System.runFrom,step,tail] at run
      | some last =>
        simp [System.runFrom,step,tail] at run
        subst out
        cases h : p.step s a next with
        | some => simp [System.firstInputIssue,issue,step,h] at clear
        | none =>
          simp [System.firstInputIssue,issue,step,h] at clear
          simp [inspectFrom,step,h,ih tail clear,Nat.add_assoc,Nat.add_comm 1]

/-- Trim a recording immediately after its first failing input without
changing the diagnostic, snapshots or emitted signals. -/
theorem inspect_failed_prefix {path : List A} {n : Nat} {s t : S} {a : A} {es : List E} {d : D}
    (hit : p.inspect game path = .failed n s a t es d) :
    n < path.length ∧ p.inspect game (path.take (n+1)) = .failed n s a t es d := by
  have spec := p.inspect_spec game path
  rw [hit] at spec
  obtain ⟨start,⟨prior,rest,signals,rfl,rfl,run,ok⟩,step,bad⟩ := spec
  constructor
  · simp
  · rw [inspect,start]
    simp [List.take_append,List.take_of_length_le]
    rw [p.inspectFrom_append game run ok]
    simp [inspectFrom,step,bad]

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

end ReplayAudit
end Gamelib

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

namespace Gamelib.ReplayAudit
variable {S A E D F : Type} (p : ReplayAudit S A E D) (game : System S A E)

/-- Keep and transform selected diagnostics. Skipped errors do not stop
inspection or search. Rejected inputs still end the path. -/
def filterMap (select : D → Option F) : ReplayAudit S A E F where
  initial s := (p.initial s).bind select
  step s a out := (p.step s a out).bind select

private def batch (ds : List D) : Option (List D) :=
  if ds.isEmpty then none else some ds

/-- Run every check on the same snapshot. Preserve declaration order
and repeated diagnostics, including ties at the opening. -/
def collect (checks : List (ReplayAudit S A E D)) : ReplayAudit S A E (List D) where
  initial s := batch (checks.filterMap (fun check => check.initial s))
  step s a out := batch (checks.filterMap (fun check => check.step s a out))

private theorem batch_none (ds : List D) : batch ds = none ↔ ds = [] := by
  cases ds <;> simp [batch]

theorem collect_valid (checks : List (ReplayAudit S A E D)) :
    (collect checks).Valid game ↔ ∀ check ∈ checks, check.Valid game := by
  simp only [Valid,collect,batch_none,List.filterMap_eq_nil_iff]
  grind

private def scan (s : S) (i : Nat) (acc : List (ReplayReport S A E D)) :
    List A → List (ReplayReport S A E D)
  | [] => acc.reverse
  | a :: rest =>
    match game.step s a with
    | none => (ReplayReport.rejected i s a :: acc).reverse
    | some out =>
      let next := match p.step s a out with
        | none => acc
        | some err => .failed i s a out.state out.signals err :: acc
      scan out.state (i+1) next rest

/-- Record opening and transition errors in chronological order. Keep
checking after each error until the path ends or an input is rejected.
A final rejection is included. Successful inputs produce no entries. -/
def timeline (path : List A) : List (ReplayReport S A E D) :=
  p.scan game game.initial 0
    ((p.initial game.initial).map (.opening game.initial ·)).toList path

private theorem scan_acc (s : S) (i : Nat) (path : List A) (acc : List (ReplayReport S A E D)) :
    p.scan game s i acc path = acc.reverse ++ p.scan game s i [] path := by
  induction path generalizing s i acc with
  | nil => simp [scan]
  | cons a rest ih =>
    rw [scan,scan]
    cases step : game.step s a with
    | none => simp
    | some out =>
      cases h : p.step s a out with
      | none => simpa [h] using ih out.state (i+1) acc
      | some err =>
        simp only [h]
        rw [ih _ _ (_ :: acc),ih _ _ [_]]
        simp

private theorem scan_cons (s : S) (i : Nat) (a : A) (rest : List A) :
    p.scan game s i [] (a :: rest) =
      match game.step s a with
      | none => [.rejected i s a]
      | some out =>
        match p.step s a out with
        | none => p.scan game out.state (i+1) [] rest
        | some d => .failed i s a out.state out.signals d :: p.scan game out.state (i+1) [] rest := by
  rw [scan]
  cases game.step s a with
  | none => rfl
  | some out =>
    cases h : p.step s a out with
    | none => simp [h]
    | some err =>
      simp only [h]
      rw [p.scan_acc game _ _ _ [_]]
      rfl

theorem timeline_first (path : List A) :
    (p.timeline game path).head? =
      match p.inspect game path with
      | .passed _ => none
      | report => some report := by
  have aux (s : S) (i : Nat) (xs : List A) :
      (p.scan game s i [] xs).head? =
        match p.inspectFrom game s i xs with
        | .passed _ => none
        | report => some report := by
    induction xs generalizing s i with
    | nil => rfl
    | cons a rest ih =>
      rw [scan_cons,inspectFrom]
      cases game.step s a with
      | none => rfl
      | some out =>
        cases h : p.step s a out <;> simp [h,ih]
  rw [timeline,scan_acc,inspect]
  cases p.initial game.initial <;> simp [aux]

theorem timeline_nil_iff (path : List A) :
    p.timeline game path = [] ↔ ∃ s, p.inspect game path = .passed s := by
  rw [← List.head?_eq_none_iff,p.timeline_first]
  cases p.inspect game path <;> simp

/-- A filtered audit diagnoses the first selected error in the full timeline. -/
theorem filterMap_diagnose (select : D → Option F) (path : List A) :
    (p.filterMap select).diagnose game path =
      ((p.timeline game path).filterMap fun r => r.diagnostic.bind select).head? := by
  have aux (s : S) (i : Nat) (xs : List A) :
      game.firstInputIssue (p.filterMap select).issue s xs =
        ((p.scan game s i [] xs).filterMap fun r => r.diagnostic.bind select).head? := by
    induction xs generalizing s i with
    | nil => rfl
    | cons a rest ih =>
      rw [System.firstInputIssue,scan_cons]
      cases step : game.step s a with
      | none => rfl
      | some out =>
        cases h : p.step s a out with
        | none => simpa [issue,filterMap,h] using ih out.state (i+1)
        | some d =>
          cases pick : select d with
          | none =>
            simpa [issue,filterMap,h,List.filterMap_cons,ReplayReport.diagnostic,pick]
              using ih out.state (i+1)
          | some => simp [issue,filterMap,h,ReplayReport.diagnostic,pick]
  rw [timeline,scan_acc,diagnose]
  cases h : p.initial game.initial with
  | none => simpa [filterMap,h] using aux game.initial 0 path
  | some d =>
    cases pick : select d with
    | none => simpa [filterMap,h,List.filterMap_cons,ReplayReport.diagnostic,pick]
        using aux game.initial 0 path
    | some => simp [filterMap,h,ReplayReport.diagnostic,pick]

/-- Search for any selected diagnostic, even when earlier checks failed. -/
theorem filterMap_findIssue [DecidableEq S] [Hashable S] [DecidableEq A]
    (select : D → Option F) (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ report ∈ p.timeline game path, (report.diagnostic.bind select).isSome)
      limit ((p.filterMap select).findIssue game actions limit) := by
  apply ((p.filterMap select).findIssue_spec game actions limit).transfer
  intro path
  rw [filterMap_diagnose]
  simp [Option.isSome_iff_ne_none]

/-- Every failing accepted input appears, even after earlier failures.
Only the inputs before the reported index must replay successfully. -/
theorem timeline_failed_iff (path : List A) (n : Nat) (s : S) (a : A) (t : S) (es : List E) (d : D) :
    .failed n s a t es d ∈ p.timeline game path ↔
      (∃ prior rest signals, path = prior ++ a :: rest ∧ n = prior.length ∧
        game.replay prior = some ⟨s,signals⟩) ∧
      game.step s a = some ⟨t,es⟩ ∧ p.step s a ⟨t,es⟩ = some d := by
  have aux (u : S) (i : Nat) (xs : List A) :
      .failed n s a t es d ∈ p.scan game u i [] xs ↔
        (∃ prior rest signals, xs = prior ++ a :: rest ∧ n = i + prior.length ∧
          game.runFrom u prior = some ⟨s,signals⟩) ∧
        game.step s a = some ⟨t,es⟩ ∧ p.step s a ⟨t,es⟩ = some d := by
    induction xs generalizing u i with
    | nil => simp [scan]
    | cons x xs ih =>
      rw [scan_cons]
      constructor
      · intro mem
        cases step : game.step u x with
        | none => simp [step] at mem
        | some out =>
          have later (h : .failed n s a t es d ∈ p.scan game out.state (i+1) [] xs) :
              (∃ prior rest signals, x :: xs = prior ++ a :: rest ∧ n = i + prior.length ∧
                game.runFrom u prior = some ⟨s,signals⟩) ∧
              game.step s a = some ⟨t,es⟩ ∧ p.step s a ⟨t,es⟩ = some d := by
            obtain ⟨⟨prior,rest,signals,rfl,rfl,run⟩,hit⟩ := (ih _ _).mp h
            exact ⟨⟨x :: prior,rest,out.signals ++ signals,rfl,by simp; omega,
              by simp [System.runFrom,step,run]⟩,hit⟩
          cases fault : p.step u x out with
          | none => exact later (by simpa [step,fault] using mem)
          | some err =>
            simp only [step,fault,List.mem_cons] at mem
            rcases mem with eq | tail
            · cases eq
              exact ⟨⟨[],xs,[],rfl,rfl,rfl⟩,step,fault⟩
            · exact later tail
      · rintro ⟨⟨prior,rest,signals,eq,pos,run⟩,hit,bad⟩
        cases prior with
        | nil =>
          simp [System.runFrom] at run
          simp at eq pos
          obtain ⟨rfl,rfl⟩ := eq
          obtain ⟨rfl,rfl⟩ := run
          simp [pos,hit,bad]
        | cons y ys =>
          simp at eq pos
          obtain ⟨rfl,rfl⟩ := eq
          cases step : game.step u x with
          | none => simp [System.runFrom,step] at run
          | some out =>
            cases tail : game.runFrom out.state ys with
            | none => simp [System.runFrom,step,tail] at run
            | some last =>
              simp [System.runFrom,step,tail] at run
              have mem := (ih out.state (i+1)).mpr
                ⟨⟨ys,rest,last.signals,rfl,by omega,by rw [tail,← run.1]⟩,hit,bad⟩
              cases fault : p.step u x out <;> simp [fault,mem]
  rw [timeline,scan_acc]
  cases p.initial game.initial <;> simp [aux,System.replay]

end Gamelib.ReplayAudit

namespace Gamelib.ReplayAudit

/-- Treat the first signal of each accepted transition as its diagnostic.
Use with systems that emit only violations. -/
def firstSignal {S A E : Type} : ReplayAudit S A E E where
  step _ _ out := out.signals.head?

theorem firstSignal_valid {S A E : Type} (game : System S A E) :
    firstSignal.Valid game ↔
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → out.signals = [] := by
  simp [Valid,firstSignal]

end Gamelib.ReplayAudit

namespace Gamelib.ReplayAudit
variable {S A E D F : Type} (opening : S → List D) (check : S → A → Change S E → List D)

/-- Keep every diagnostic at each observation in order, including duplicates.
An empty list passes the check. -/
def ofLists : ReplayAudit S A E (List D) where
  initial s := batch (opening s)
  step s a out := batch (check s a out)

theorem ofLists_valid (game : System S A E) :
    (ofLists opening check).Valid game ↔ opening game.initial = [] ∧
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → check s a out = [] := by
  simp [Valid,ofLists,batch_none]

theorem ofLists_head :
    (ofLists opening check).filterMap List.head? =
      {initial := fun s => (opening s).head?, step := fun s a out => (check s a out).head?} := by
  have head (ds : List D) : (batch ds).bind List.head? = ds.head? := by
    cases ds <;> rfl
  simp [filterMap,ofLists,head]

variable (audit : ReplayAudit S A E (List D)) (select : D → Option F)

/-- Select individual diagnostics before deciding whether to stop at a batch.
Skip batches with no matches and preserve the order of all retained entries. -/
def filterEach : ReplayAudit S A E (List F) :=
  audit.filterMap fun ds => batch (ds.filterMap select)

theorem ofLists_filterEach :
    (ofLists opening check).filterEach select =
      ofLists (fun s => (opening s).filterMap select)
        (fun s a out => (check s a out).filterMap select) := by
  have eq (ds : List D) :
      (batch ds).bind (fun xs => batch (xs.filterMap select)) = batch (ds.filterMap select) := by
    cases ds <;> rfl
  simp [ofLists,filterEach,filterMap,eq]

/-- A shortest witness can select any entry, even after unrelated errors in
the same batch or at an earlier input. -/
theorem filterEach_findIssue (game : System S A E) [DecidableEq S] [Hashable S]
    [DecidableEq A] (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ report ∈ audit.timeline game path, ∃ ds, report.diagnostic = some ds ∧
        ∃ d ∈ ds, (select d).isSome)
      limit ((audit.filterEach select).findIssue game actions limit) := by
  unfold filterEach
  apply RouteResult.Spec.transfer (audit.filterMap_findIssue game _ actions limit)
  intro path
  apply and_congr_right
  intro _
  apply exists_congr
  intro report
  cases h : report.diagnostic <;>
    simp [Option.isSome_iff_ne_none,batch_none,List.filterMap_eq_nil_iff]

end Gamelib.ReplayAudit

namespace Gamelib

/-- Changes in the multiplicities of snapshot diagnostics. A removed entry
means the check stopped reporting it. The cause may be a rule change. -/
structure IssueDelta (D : Type) where
  added : List D
  removed : List D
  deriving Repr, DecidableEq

namespace IssueDelta
variable {D : Type} [DecidableEq D]

private def excess (xs ys : List D) := ys.foldl List.erase xs

private theorem count_excess (xs ys : List D) (d : D) :
    (excess xs ys).count d = xs.count d - ys.count d := by
  unfold excess
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons,ih,List.count_erase,List.count_cons]
    omega

private theorem excess_sublist (xs ys : List D) : (excess xs ys).Sublist xs := by
  unfold excess
  induction ys generalizing xs with
  | nil => exact List.Sublist.refl _
  | cons y ys ih => exact (ih (xs.erase y)).trans List.erase_sublist

/-- Cancel matching occurrences one at a time, starting with the first.
Additions retain destination order and removals retain source order. -/
def between (before after : List D) : IssueDelta D :=
  ⟨excess after before,excess before after⟩

theorem added_count (before after : List D) (d : D) :
    (between before after).added.count d = after.count d - before.count d :=
  count_excess _ _ _

theorem removed_count (before after : List D) (d : D) :
    (between before after).removed.count d = before.count d - after.count d :=
  count_excess _ _ _

theorem order (before after : List D) :
    (between before after).added.Sublist after ∧ (between before after).removed.Sublist before :=
  ⟨excess_sublist _ _,excess_sublist _ _⟩

theorem added_nil (before after : List D) :
    (between before after).added = [] ↔ ∀ d, after.count d ≤ before.count d := by
  simp only [List.eq_nil_iff_forall_not_mem,← List.count_eq_zero,added_count,Nat.sub_eq_zero_iff_le]

theorem removed_nil (before after : List D) :
    (between before after).removed = [] ↔ ∀ d, before.count d ≤ after.count d :=
  added_nil after before

/-- Reordering alone produces no report. -/
def report (before after : List D) : Option (IssueDelta D) :=
  let delta := between before after
  if delta.added.isEmpty && delta.removed.isEmpty then none else some delta

theorem report_none (before after : List D) :
    report before after = none ↔ ∀ d, before.count d = after.count d := by
  simp [report,added_nil,removed_nil]
  exact ⟨fun h d => Nat.le_antisymm (h.2 d) (h.1 d),
    fun h => ⟨fun d => Nat.le_of_eq (h d).symm,fun d => Nat.le_of_eq (h d)⟩⟩

end IssueDelta

namespace ReplayAudit
variable {S A E D : Type} [DecidableEq D] (issues : S → List D) (game : System S A E)

/-- Compare consecutive snapshots. Opening issues establish the baseline.
Use `timeline` to see both increases and decreases along a recording. -/
def changes : ReplayAudit S A E (IssueDelta D) where
  step s _ out := IssueDelta.report (issues s) (issues out.state)

/-- Search only increases. A recurring issue counts again after its removal.
An unchanged opening issue cannot mask a later increase. -/
def regressions : ReplayAudit S A E (List D) where
  step s _ out := batch (IssueDelta.between (issues s) (issues out.state)).added

theorem changes_valid :
    (changes issues).Valid game ↔
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out →
        ∀ d, (issues s).count d = (issues out.state).count d := by
  simp [Valid,changes,IssueDelta.report_none]

theorem regressions_valid :
    (regressions issues).Valid game ↔
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out →
        ∀ d, (issues out.state).count d ≤ (issues s).count d := by
  simp [Valid,regressions,batch_none,IssueDelta.added_nil]

/-- A valid regression audit bounds every reachable count by its opening value. -/
theorem regressions_bound (valid : (regressions issues).Valid game)
    {s : S} (seen : game.Reachable s) (d : D) :
    (issues s).count d ≤ (issues game.initial).count d := by
  induction seen with
  | start => exact Nat.le_refl _
  | next prev step ih =>
    exact Nat.le_trans ((regressions_valid issues game).mp valid _ prev _ _ step d) ih

/-- A timeline entry identifies the accepted step and the exact changes in
its two snapshots. Unchanged counts never produce an entry. -/
theorem changes_timeline_iff (path : List A) (n : Nat) (s : S) (a : A) (t : S)
    (es : List E) (delta : IssueDelta D) :
    .failed n s a t es delta ∈ (changes issues).timeline game path ↔
      (∃ prior rest signals, path = prior ++ a :: rest ∧ n = prior.length ∧
        game.replay prior = some ⟨s,signals⟩) ∧
      game.step s a = some ⟨t,es⟩ ∧
      delta = IssueDelta.between (issues s) (issues t) ∧
      ∃ d, (issues s).count d ≠ (issues t).count d := by
  rw [timeline_failed_iff]
  simp only [changes,IssueDelta.report]
  split
  · rename_i empty
    simp [IssueDelta.added_nil,IssueDelta.removed_nil] at empty
    have eq := fun d => Nat.le_antisymm (empty.2 d) (empty.1 d)
    simp [eq]
  · rename_i diff
    have someDiff : ∃ d, (issues s).count d ≠ (issues t).count d := by
      apply Classical.byContradiction
      intro same
      simp at same
      exact diff (by simp [IssueDelta.added_nil,IssueDelta.removed_nil,same])
    simp only [someDiff,and_true,Option.some.injEq]
    grind

variable [DecidableEq S] [Hashable S] [DecidableEq A]

/-- A shortest regression replay ends on a strict count increase. -/
theorem regressions_last {actions path : List A} {limit : Nat}
    (found : (regressions issues).findIssue game actions limit = .found path) :
    ∃ setup a before out, path = setup ++ [a] ∧ game.replay setup = some before ∧
      game.step before.state a = some out ∧
      (regressions issues).diagnose game path =
        some (IssueDelta.between (issues before.state) (issues out.state)).added ∧
      ∃ d, (issues before.state).count d < (issues out.state).count d := by
  rcases (regressions issues).findIssue_last game found with opening |
    ⟨setup,a,before,out,ds,eq,run,step,hit,diag⟩
  · simp [regressions] at opening
  simp [regressions,batch,IssueDelta.added_nil] at hit
  obtain ⟨increase,rfl⟩ := hit
  exact ⟨setup,a,before,out,eq,run,step,diag,increase⟩

/-- Within the certified depth, no listed accepted step can increase a count.
The bound includes the final action. -/
theorem regressions_clear_after {actions path : List A} {limit : Nat}
    (bound : ((regressions issues).findIssue game actions limit).ExcludesThrough limit
      (path.length + 1))
    (allowed : ∀ b ∈ path, b ∈ actions) {before : Change S E} (run : game.replay path = some before)
    {a : A} (listed : a ∈ actions) {out : Change S E} (step : game.step before.state a = some out)
    (d : D) :
    (issues out.state).count d ≤ (issues before.state).count d := by
  have ok := game.findInputIssue_clear_after (regressions issues).issue bound allowed run listed
  simp [issue,step,regressions,batch_none,IssueDelta.added_nil] at ok
  exact ok d

end ReplayAudit
end Gamelib

namespace Gamelib.IssueDelta
variable {D K : Type} [DecidableEq K] (key : D → K)

private def excessBy (xs ys : List D) :=
  ys.foldl (fun rest y => rest.eraseP (fun x => key y == key x)) xs

private theorem excessBy_map (xs ys : List D) :
    (excessBy key xs ys).map key = excess (xs.map key) (ys.map key) := by
  unfold excessBy excess
  induction ys generalizing xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons,List.map_cons,ih,List.erase_eq_eraseP,List.eraseP_map]
    rfl

private theorem excessBy_sublist (xs ys : List D) : (excessBy key xs ys).Sublist xs := by
  unfold excessBy
  induction ys generalizing xs with
  | nil => exact List.Sublist.refl _
  | cons y ys ih => exact (ih _).trans List.eraseP_sublist

/-- Cancel the earliest matching occurrence by key. Preserve the original
records so reports can include locations and other fields outside the key. -/
def betweenBy (before after : List D) : IssueDelta D :=
  ⟨excessBy key after before,excessBy key before after⟩

theorem betweenBy_order (before after : List D) :
    (betweenBy key before after).added.Sublist after ∧
      (betweenBy key before after).removed.Sublist before :=
  ⟨excessBy_sublist _ _ _,excessBy_sublist _ _ _⟩

/-- Projecting after cancellation gives exactly the same ordered keys as
projecting both snapshots first. -/
theorem betweenBy_map (before after : List D) :
    let delta := betweenBy key before after
    IssueDelta.mk (delta.added.map key) (delta.removed.map key) =
      between (before.map key) (after.map key) := by
  simp [betweenBy,between,excessBy_map]

private theorem eraseKey (xs : List D) (y : D) (k : K) :
    (xs.eraseP (fun x => key y == key x)).filter (fun x => key x == k) =
      (xs.filter (fun x => key x == k)).drop (if key y == k then 1 else 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases eq : key y = key x <;> by_cases hit : key x = k <;>
      simp [List.eraseP_cons,eq,hit,ih] <;> grind

private theorem excessBy_filter (xs ys : List D) (k : K) :
    (excessBy key xs ys).filter (fun x => key x == k) =
      (xs.filter (fun x => key x == k)).drop ((ys.map key).count k) := by
  unfold excessBy
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons,ih,eraseKey,List.drop_drop,List.map_cons,List.count_cons,Nat.add_comm]

/-- For each key, retain the suffix of unmatched destination records. -/
theorem betweenBy_added (before after : List D) (k : K) :
    (betweenBy key before after).added.filter (fun x => key x == k) =
      (after.filter (fun x => key x == k)).drop ((before.map key).count k) :=
  excessBy_filter _ _ _ _

theorem betweenBy_removed (before after : List D) (k : K) :
    (betweenBy key before after).removed.filter (fun x => key x == k) =
      (before.filter (fun x => key x == k)).drop ((after.map key).count k) :=
  excessBy_filter _ _ _ _

theorem betweenBy_added_nil (before after : List D) :
    (betweenBy key before after).added = [] ↔
      ∀ k, (after.map key).count k ≤ (before.map key).count k := by
  rw [← added_nil,← betweenBy_map key before after]
  simp

theorem betweenBy_removed_nil (before after : List D) :
    (betweenBy key before after).removed = [] ↔
      ∀ k, (before.map key).count k ≤ (after.map key).count k :=
  betweenBy_added_nil key after before

end Gamelib.IssueDelta

namespace Gamelib.ReplayAudit
variable {S A E D K : Type} [DecidableEq K] (key : D → K) (issues : S → List D)
  (game : System S A E)

/-- Compare consecutive snapshots by key and report the original unmatched
records. A change to a field outside the key alone produces no report. -/
def changesBy : ReplayAudit S A E (IssueDelta D) where
  step s _ out :=
    let delta := IssueDelta.betweenBy key (issues s) (issues out.state)
    if delta.added.isEmpty && delta.removed.isEmpty then none else some delta

/-- Return destination records for keys whose counts increased. -/
def regressionsBy : ReplayAudit S A E (List D) where
  step s _ out := batch (IssueDelta.excessBy key (issues out.state) (issues s))

theorem regressionsBy_step (s : S) (a : A) (out : Change S E) (ds : List D) :
    (regressionsBy key issues).step s a out = some ds ↔
      ds = (IssueDelta.betweenBy key (issues s) (issues out.state)).added ∧ ds ≠ [] := by
  change batch (IssueDelta.betweenBy key (issues s) (issues out.state)).added = some ds ↔ _
  cases (IssueDelta.betweenBy key (issues s) (issues out.state)).added <;>
    simp [batch,eq_comm] <;> grind

theorem changesBy_pass (s : S) (a : A) (out : Change S E) :
    (changesBy key issues).step s a out = none ↔
      (changes (fun t => (issues t).map key)).step s a out = none := by
  simp [changesBy,changes,IssueDelta.report,IssueDelta.betweenBy_added_nil,
    IssueDelta.betweenBy_removed_nil,IssueDelta.added_nil,IssueDelta.removed_nil]

theorem regressionsBy_pass (s : S) (a : A) (out : Change S E) :
    (regressionsBy key issues).step s a out = none ↔
      (regressions (fun t => (issues t).map key)).step s a out = none := by
  change batch (IssueDelta.betweenBy key (issues s) (issues out.state)).added = none ↔ _
  simp [batch_none,IssueDelta.betweenBy_added_nil,regressions,IssueDelta.added_nil]

theorem changesBy_valid :
    (changesBy key issues).Valid game ↔
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out →
        ∀ k, ((issues s).map key).count k = ((issues out.state).map key).count k := by
  rw [← changes_valid (fun t => (issues t).map key) game]
  simp only [Valid,changesBy_pass]
  simp [changesBy,changes]

theorem regressionsBy_valid :
    (regressionsBy key issues).Valid game ↔
      ∀ s, game.Reachable s → ∀ a out, game.step s a = some out →
        ∀ k, ((issues out.state).map key).count k ≤ ((issues s).map key).count k := by
  rw [← regressions_valid (fun t => (issues t).map key) game]
  simp only [Valid,regressionsBy_pass]
  simp [regressionsBy,regressions]

variable [DecidableEq S] [Hashable S] [DecidableEq A]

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

theorem changesBy_findIssue (actions : List A) (limit : Nat) :
    (changesBy key issues).findIssue game actions limit =
      (changes (fun s => (issues s).map key)).findIssue game actions limit :=
  findIssue_congr game _ _ (iff_of_true rfl rfl) (fun s a out _ => changesBy_pass key issues s a out) actions limit

theorem regressionsBy_findIssue (actions : List A) (limit : Nat) :
    (regressionsBy key issues).findIssue game actions limit =
      (regressions (fun s => (issues s).map key)).findIssue game actions limit :=
  findIssue_congr game _ _ (iff_of_true rfl rfl) (fun s a out _ => regressionsBy_pass key issues s a out) actions limit

end Gamelib.ReplayAudit

namespace Gamelib.IssueDelta
variable {D K : Type} [DecidableEq K] (key : D → K)

private theorem excessBy_cons (x : D) (xs ys : List D) :
    excessBy key (x :: xs) ys =
      if key x ∈ ys.map key then
        excessBy key xs (ys.eraseP (fun y => key x == key y))
      else x :: excessBy key xs ys := by
  induction ys generalizing xs with
  | nil => simp [excessBy]
  | cons y ys ih =>
    by_cases eq : key x = key y
    · simp [excessBy,eq]
    · have ne := Ne.symm eq
      simp only [List.map_cons,List.mem_cons,eq,false_or,List.eraseP_cons,
        beq_iff_eq,↓reduceIte]
      unfold excessBy at ih ⊢
      simp only [List.foldl_cons,List.eraseP_cons,beq_iff_eq,ne,↓reduceIte,ih]

variable [Hashable K]

private def frequencies (xs : List D) : Std.HashMap K Nat :=
  xs.foldr (fun x table =>
    let k := key x
    table.insert k (table[k]?.getD 0 + 1)) ∅

private theorem frequencies_count (xs : List D) (k : K) :
    (frequencies key xs)[k]?.getD 0 = (xs.map key).count k := by
  induction xs with
  | nil => simp [frequencies]
  | cons x xs ih =>
    unfold frequencies at ih ⊢
    simp only [List.foldr_cons,Std.HashMap.getElem?_insert,List.map_cons,List.count_cons]
    by_cases h : key x = k <;> simp [h,ih]

private def scan (table : Std.HashMap K Nat) (acc : List D) : List D → List D
  | [] => acc.reverse
  | x :: xs =>
    let k := key x
    let n := table[k]?.getD 0
    if 0 < n then scan (table.insert k (n-1)) acc xs
    else scan table (x::acc) xs

private theorem scan_eq (table : Std.HashMap K Nat) (acc xs ys : List D)
    (counts : ∀ k, table[k]?.getD 0 = (ys.map key).count k) :
    scan key table acc xs = acc.reverse ++ excessBy key xs ys := by
  induction xs generalizing table acc ys with
  | nil =>
    have empty := excessBy_sublist key [] ys
    simp at empty
    simp [scan,empty]
  | cons x xs ih =>
    rw [scan,excessBy_cons]
    simp only [counts,List.count_pos_iff]
    split
    · apply ih
      intro k
      have erase : (ys.eraseP (fun y => key x == key y)).map key = (ys.map key).erase (key x) := by
        rw [List.erase_eq_eraseP,List.eraseP_map]
        rfl
      rw [erase,List.count_erase,Std.HashMap.getElem?_insert]
      by_cases h : key x = k <;> simp [h,counts]
    · rw [ih table (x::acc) ys counts]
      simp

private def indexedExcess (xs ys : List D) := scan key (frequencies key ys) [] xs

private theorem indexedExcess_eq (xs ys : List D) :
    indexedExcess key xs ys = excessBy key xs ys := by
  simpa [indexedExcess] using scan_eq key _ [] xs ys (frequencies_count key ys)

/-- Count occurrences in a hash table, then scan each snapshot in order.
Only the key needs equality and hashing. Use `id` to compare full records. -/
def indexedBy (before after : List D) : IssueDelta D :=
  ⟨indexedExcess key after before,indexedExcess key before after⟩

/-- The index preserves every original record and its order, including
unmatched duplicates and keys that share a hash. -/
theorem indexedBy_eq (before after : List D) :
    indexedBy key before after = betweenBy key before after := by
  simp [indexedBy,betweenBy,indexedExcess_eq]

end Gamelib.IssueDelta

namespace Gamelib.ReplayAudit
variable {S A E D K : Type} [DecidableEq K] [Hashable K] (key : D → K) (issues : S → List D)

/-- Compare large snapshots using a count index for each side. -/
def indexedChangesBy : ReplayAudit S A E (IssueDelta D) where
  step s _ out :=
    let delta := IssueDelta.indexedBy key (issues s) (issues out.state)
    if delta.added.isEmpty && delta.removed.isEmpty then none else some delta

/-- Index only the source snapshot when searching for increases. -/
def indexedRegressionsBy : ReplayAudit S A E (List D) where
  step s _ out := batch (IssueDelta.indexedExcess key (issues out.state) (issues s))

theorem indexedChangesBy_eq :
    indexedChangesBy (A := A) (E := E) key issues = changesBy key issues := by
  simp [indexedChangesBy,changesBy,IssueDelta.indexedBy_eq]

theorem indexedRegressionsBy_eq :
    indexedRegressionsBy (A := A) (E := E) key issues = regressionsBy key issues := by
  simp [indexedRegressionsBy,regressionsBy,IssueDelta.indexedExcess_eq]

end Gamelib.ReplayAudit
