import Gamelib.Verification.Dialogue
import Gamelib.Verification.ReplayAudit.Inspect

/-! Audit a one-time reward across dialogue branches, including branches
that rejoin at the same page with identical game state. -/

namespace Gamelib.Dialogue

/-- A menu error, a repeated grant, or a required ending without a grant. -/
inductive RewardIssue (A : Type) where
  | menu (problem : Problem A)
  | duplicate
  | missing
  deriving DecidableEq, Repr

namespace Script
variable {N S A P K R E : Type} [DecidableEq A] (d : Script N S A P K R E)
  (actions : List A) (grant : E → Bool) (required : R → S → Bool)

private def issueAt (s : N × S) (count : Nat) : Option (RewardIssue A) :=
  match d.problem? actions s with
  | some problem => some (.menu problem)
  | none =>
    if 2 ≤ count then some .duplicate
    else if count == 0 && (d.ending? s.1).any (fun r => required r s.2) then some .missing
    else none

/-- Inspect the final page and all signals of a successful replay. Menu errors
take priority. Only selected endings require a grant, but repeats fail anywhere. -/
def rewardIssue? (out : Change (N × S) E) : Option (RewardIssue A) :=
  d.issueAt actions required out.state (out.signals.countP grant)

theorem rewardIssue?_eq_none_iff (out : Change (N × S) E) :
    d.rewardIssue? actions grant required out = none ↔
      d.problem? actions out.state = none ∧ out.signals.countP grant ≤ 1 ∧
      (∀ r, d.ending? out.state.1 = some r → required r out.state.2 →
        out.signals.countP grant = 1) := by
  unfold rewardIssue?
  generalize out.signals.countP grant = n
  cases h : d.problem? actions out.state <;> cases e : d.ending? out.state.1 <;>
    simp [issueAt,h,e] <;> grind

private def counted : System ((N × S) × Nat) (Input A) E where
  initial := (d.system.initial,0)
  step s a := (d.system.step s.1 a).map fun c =>
    ⟨(c.state,min 2 (s.2 + c.signals.countP grant)),c.signals⟩

private theorem counted_run (path : List (Input A)) (s : N × S) (n : Nat) :
    (d.counted grant).runFrom (s,min 2 n) path =
      (d.system.runFrom s path).map fun c =>
        ⟨(c.state,min 2 (n + c.signals.countP grant)),c.signals⟩ := by
  induction path generalizing s n with
  | nil => simp [System.runFrom]
  | cons a rest ih =>
    cases step : d.system.step s a with
    | none => simp [System.runFrom,counted,step]
    | some c =>
      rw [System.runFrom,System.runFrom]
      simp only [show (d.counted grant).step (s,min 2 n) a =
        some ⟨(c.state,min 2 (n + c.signals.countP grant)),c.signals⟩ by simp [counted,step]; omega,
        step,Option.bind_eq_bind,Option.bind_some,ih]
      cases h : d.system.runFrom c.state rest <;> simp [List.countP_append] <;> omega

private def monitor : ReplayAudit ((N × S) × Nat) (Input A) E (RewardIssue A) where
  initial s := d.issueAt actions required s.1 s.2
  step _ _ out := d.issueAt actions required out.state.1 out.state.2

/-- Inspect the opening and then each input until a rejection or the first issue.
Indices start at zero. States include the grant count capped at two. A failed
step reports only that input's signals. -/
def inspectReward (path : List (Input A)) :
    ReplayReport ((N × S) × Nat) (Input A) E (RewardIssue A) :=
  (d.monitor actions required).inspect (d.counted grant) path

private theorem counted_replay {path : List (Input A)} {s : (N × S) × Nat} {es : List E}
    (run : (d.counted grant).replay path = some ⟨s,es⟩) :
    d.system.replay path = some ⟨s.1,es⟩ ∧ s.2 = min 2 (es.countP grant) ∧
      d.rewardIssue? actions grant required ⟨s.1,es⟩ = d.issueAt actions required s.1 s.2 := by
  unfold System.replay at *
  rw [show (d.counted grant).initial = (d.system.initial,min 2 0) from rfl,
    d.counted_run grant path _ 0] at run
  cases h : d.system.runFrom d.system.initial path with
  | none => simp [h] at run
  | some c =>
    simp [h] at run
    obtain ⟨rfl,rfl⟩ := run
    simp [rewardIssue?,issueAt]
    grind

private theorem clean_take {s t : (N × S) × Nat} {path : List (Input A)} {es : List E}
    (opening : d.issueAt actions required s.1 s.2 = none)
    (run : (d.counted grant).runFrom s path = some ⟨t,es⟩)
    (clear : (d.counted grant).firstInputIssue (d.monitor actions required).issue s path = none)
    (n : Nat) : ∃ u history,
      (d.counted grant).runFrom s (path.take n) = some ⟨u,history⟩ ∧
        d.issueAt actions required u.1 u.2 = none := by
  induction n generalizing path s es with
  | zero => exact ⟨s,[],rfl,opening⟩
  | succ n ih =>
    cases path with
    | nil => exact ⟨s,[],rfl,opening⟩
    | cons a rest =>
      cases step : (d.counted grant).step s a with
      | none => simp [System.runFrom,step] at run
      | some out =>
        rw [System.firstInputIssue,step] at clear
        cases next : (d.monitor actions required).issue s a (some out) with
        | some => simp [next] at clear
        | none =>
          cases tail : (d.counted grant).runFrom out.state rest with
          | none => simp [System.runFrom,step,tail] at run
          | some c =>
            simp [System.runFrom,step,tail] at run
            obtain ⟨rfl,rfl⟩ := run
            obtain ⟨u,hist,ok,h⟩ := ih next tail (by simpa [next] using clear)
            exact ⟨u,out.signals ++ hist,by simp [System.runFrom,step,ok],h⟩

/-- Replay reaches the reported page, game state and capped grant count.
Every prefix, including the opening, passes the menu and reward checks. -/
def CleanRewardPath (path : List (Input A)) (s : (N × S) × Nat) : Prop :=
  (∃ es, d.system.replay path = some ⟨s.1,es⟩ ∧ s.2 = min 2 (es.countP grant)) ∧
    ∀ n, ∃ c, d.system.replay (path.take n) = some c ∧
      d.rewardIssue? actions grant required c = none

private theorem clean_path {path : List (Input A)} {s : (N × S) × Nat} {es : List E}
    (opening : (d.monitor actions required).initial (d.counted grant).initial = none)
    (run : (d.counted grant).replay path = some ⟨s,es⟩)
    (clear : (d.counted grant).firstInputIssue (d.monitor actions required).issue
      (d.counted grant).initial path = none) : d.CleanRewardPath actions grant required path s := by
  obtain ⟨ok,count,_⟩ := d.counted_replay actions grant required run
  refine ⟨⟨es,ok,count⟩,fun n => ?_⟩
  obtain ⟨u,hist,replay,valid⟩ := d.clean_take actions grant required opening run clear n
  obtain ⟨hit,_,eq⟩ := d.counted_replay actions grant required (path := path.take n) replay
  exact ⟨_,hit,eq.trans valid⟩

/-- The report identifies the first stop. Every preceding prefix is playable
and clean. A failed input's diagnostic agrees with the full replay through it. -/
theorem inspectReward_spec (path : List (Input A)) :
    match d.inspectReward actions grant required path with
    | .passed s => d.CleanRewardPath actions grant required path s
    | .opening s issue => s = (d.system.initial,0) ∧
        d.rewardIssue? actions grant required ⟨d.system.initial,[]⟩ = some issue
    | .rejected n s a => path[n]? = some a ∧
        d.CleanRewardPath actions grant required (path.take n) s ∧ d.system.step s.1 a = none
    | .failed n s a t es issue => path[n]? = some a ∧
        d.CleanRewardPath actions grant required (path.take n) s ∧
        d.system.step s.1 a = some ⟨t.1,es⟩ ∧ t.2 = min 2 (s.2 + es.countP grant) ∧
        ∃ c, d.system.replay (path.take (n+1)) = some c ∧
          d.rewardIssue? actions grant required c = some issue := by
  have spec := (d.monitor actions required).inspect_spec (d.counted grant) path
  unfold inspectReward
  cases h : (d.monitor actions required).inspect (d.counted grant) path <;> rw [h] at spec
  case passed s =>
    obtain ⟨diag,es,run⟩ := spec
    unfold ReplayAudit.diagnose at diag
    cases start : (d.monitor actions required).initial (d.counted grant).initial with
    | some => simp [start] at diag
    | none => exact d.clean_path actions grant required start run (by simpa [start] using diag)
  case opening s issue =>
    obtain ⟨rfl,err⟩ := spec
    exact ⟨rfl,err⟩
  case rejected n s a =>
    obtain ⟨start,⟨prior,rest,hist,rfl,rfl,run,ok⟩,step⟩ := spec
    have clean := d.clean_path actions grant required start run ok
    simp [clean]
    simpa [counted] using step
  case failed n s a t es issue =>
    obtain ⟨start,⟨prior,rest,hist,rfl,rfl,run,ok⟩,step,bad⟩ := spec
    have clean := d.clean_path actions grant required start run ok
    have replay : (d.counted grant).replay (prior ++ [a]) = some ⟨t,hist ++ es⟩ := by
      simp [System.replay,System.run_append,run,System.runFrom,step]
    obtain ⟨hit,_,eq⟩ := d.counted_replay actions grant required replay
    obtain ⟨c,st,eqStep⟩ := Option.map_eq_some_iff.mp step
    obtain ⟨rfl,rfl⟩ := Change.mk.inj eqStep
    simp [List.take_append,List.take_of_length_le,clean,st]
    exact ⟨_,hit,eq.trans bad⟩

private def offered (s : (N × S) × Nat) :=
  inputs ((d.choices s.1).map Prod.fst)

private theorem covered (s : (N × S) × Nat) (a : Input A) (out : Change ((N × S) × Nat) E)
    (hit : (d.counted grant).step s a = some out) : a ∈ d.offered s := by
  cases a with
  | advance => simp [offered,inputs]
  | choose a =>
    obtain ⟨c,step,_⟩ := Option.map_eq_some_iff.mp hit
    have len := (d.choose_iff s.1 a).mp (Option.isSome_iff_exists.mpr ⟨c,step⟩)
    obtain ⟨row,mem⟩ := List.exists_mem_of_ne_nil
      ((d.choices s.1).filter fun row => decide (row.1 = a)) (by intro eq; simp [eq] at len)
    obtain ⟨m,eq⟩ := List.mem_filter.mp mem
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,List.mem_map.mpr ⟨row,m,of_decide_eq_true eq⟩,rfl⟩)

variable [BEq N] [Hashable N] [BEq S] [Hashable S]

/-- Search for the shortest playable prefix with a menu or reward issue.
Keep three grant counts per dialogue state, distinguishing zero, one and
two or more. The limit counts player inputs, including line advances. -/
def auditReward (limit : Nat) : RouteResult (Input A) :=
  (d.counted grant).findRouteBy d.offered limit fun s =>
    (d.issueAt actions required s.1 s.2).isSome

variable [LawfulBEq N] [LawfulBEq S]

theorem auditReward_spec (limit : Nat) :
    RouteResult.Spec (fun path => ∃ out, d.system.replay path = some out ∧
      (d.rewardIssue? actions grant required out).isSome)
      limit (d.auditReward actions grant required limit) := by
  apply RouteResult.Spec.transfer ((d.counted grant).findRouteBy_sound_of_coverage
    (actions := d.offered) (limit := limit) (goal := fun s =>
      (d.issueAt actions required s.1 s.2).isSome) rfl (fun s _ => d.covered grant s))
  intro path
  unfold System.replay
  rw [show (d.counted grant).initial = (d.system.initial,min 2 0) from rfl,
    d.counted_run grant path _ 0]
  cases h : d.system.runFrom d.system.initial path with
  | none => simp
  | some c =>
    unfold rewardIssue?
    generalize c.signals.countP grant = n
    simp [issueAt]
    grind

/-- With both reward checks off, the search has the same specification as `audit`.
Tied shortest paths may differ because this search follows menu row order. -/
theorem auditReward_menu_spec (limit : Nat) :
    RouteResult.Spec (d.HasProblem actions) limit
      (d.auditReward actions (fun _ => false) (fun _ _ => false) limit) := by
  apply RouteResult.Spec.transfer
    (d.auditReward_spec actions (fun _ => false) (fun _ _ => false) limit)
  intro path
  have same (out : Change (N × S) E) :
      d.rewardIssue? actions (fun _ => false) (fun _ _ => false) out =
        (d.problem? actions out.state).map RewardIssue.menu := by
    cases h : d.problem? actions out.state <;> cases e : d.ending? out.state.1 <;>
      simp [rewardIssue?,issueAt,h,e]
  simp only [HasProblem,same,Option.isSome_map]

/-- An exhaustive clear result covers every playable input sequence. -/
theorem auditReward_clear {limit : Nat}
    (clear : d.auditReward actions grant required limit = .unreachable)
    {path : List (Input A)} {out : Change (N × S) E} (ok : d.system.replay path = some out) :
    d.problem? actions out.state = none ∧ out.signals.countP grant ≤ 1 ∧
      (∀ r, d.ending? out.state.1 = some r → required r out.state.2 →
        out.signals.countP grant = 1) := by
  rw [← d.rewardIssue?_eq_none_iff actions grant required out]
  have spec := d.auditReward_spec actions grant required limit
  rw [clear] at spec
  exact Option.not_isSome_iff_eq_none.mp fun hit => spec path ⟨out,ok,hit⟩

end Script
end Gamelib.Dialogue
