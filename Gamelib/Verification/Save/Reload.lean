import Gamelib.Verification.ReplayAudit.Inspect
import Gamelib.Verification.Observation.Attempts
import Gamelib.Verification.Save.Commands
import Gamelib.Verification.Observation.Recording

namespace Gamelib.SaveCodec
variable {S D A E : Type} (codec : SaveCodec S D) (game : System S A E)
  (canSave : S → Bool)

/-- The first permitted reload that fails to restore the exact state. Positions start at one. -/
structure ReloadLoss (S D : Type) where
  index : Nat
  state : S
  issue : Issue S D
  deriving Repr, DecidableEq

variable [DecidableEq S]
variable {V W : Type} (view : Observation S E V W)

/-- Check accepted reloads on the reference system, where reloading preserves
the state. A disabled reload is a rejected command. -/
def reloadAudit : ReplayAudit S (Command A) E (Issue S D) where
  step s cmd _ := match cmd with
    | .input _ => none
    | .reload => codec.diagnose s

/-- A zero-based report on the reference run. On failure the reference state
stays unchanged. The diagnostic carries the actual decoder result. -/
def inspectReloads (commands : List (Command A)) :=
  (codec.reloadAudit (A := A) (E := E)).inspect (reference game canSave) commands

/-- First restoration failure, counting commands from one. Both rejection
and completion return none. Use inspectReloads to distinguish them. -/
def firstLoss (commands : List (Command A)) : Option (ReloadLoss S D) :=
  match codec.inspectReloads game canSave commands with
  | .failed n s _ _ _ issue => some ⟨n+1,s,issue⟩
  | _ => none

private theorem clean_eq {s : S} {commands : List (Command A)}
    (clean : (reference game canSave).firstInputIssue codec.reloadAudit.issue s commands = none) :
    (reference game canSave).runFrom s commands = (codec.withReload game canSave).runFrom s commands ∧
    view.steps (reference game canSave) s commands =
      view.steps (codec.withReload game canSave) s commands := by
  induction commands generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons cmd rest ih =>
    have advance (out : Change S E)
        (l : (reference game canSave).step s cmd = some out)
        (r : (codec.withReload game canSave).step s cmd = some out)
        (ok : (codec.reloadAudit (A := A) (E := E)).step s cmd out = none) :
        (reference game canSave).runFrom s (cmd::rest) =
          (codec.withReload game canSave).runFrom s (cmd::rest) ∧
        view.steps (reference game canSave) s (cmd::rest) =
          view.steps (codec.withReload game canSave) s (cmd::rest) := by
      simp [System.firstInputIssue,ReplayAudit.issue,l,ok] at clean
      obtain ⟨run,obs⟩ := ih clean
      simp [System.runFrom,Observation.steps,l,r,run,obs]
    cases cmd with
    | input a =>
      cases h : game.step s a with
      | none => simp [System.runFrom,Observation.steps,reference,withReload,h]
      | some out => exact advance out h h rfl
    | reload =>
      cases h : canSave s with
      | false => simp [System.runFrom,Observation.steps,reference,withReload,h]
      | true =>
        cases issue : codec.diagnose s with
        | some err =>
          simp [System.firstInputIssue,ReplayAudit.issue,reloadAudit,reference,withReload,h,issue] at clean
        | none =>
          exact advance ⟨s,[]⟩ (by simp [reference,withReload,h])
            (by simp [withReload,h,(codec.diagnose_iff s).mp issue]) issue

private theorem noLoss_iff (commands : List (Command A)) :
    codec.firstLoss game canSave commands = none ↔
      (reference game canSave).firstInputIssue codec.reloadAudit.issue game.initial commands = none := by
  change _ ↔ codec.reloadAudit.diagnose (reference game canSave) commands = none
  rw [← ReplayAudit.inspect_diagnostic]
  have spec := codec.reloadAudit.inspect_spec (reference game canSave) commands
  unfold firstLoss inspectReloads
  cases h : codec.reloadAudit.inspect (reference game canSave) commands <;>
    rw [h] at spec <;> simp [ReplayReport.diagnostic]
  exact nomatch spec.2

theorem reloadAudit_valid_iff :
    codec.reloadAudit.Valid (reference game canSave) ↔ codec.Lossless game canSave := by
  constructor
  · intro valid s reach enabled
    have step : (reference game canSave).step s .reload = some ⟨s,[]⟩ := by
      simp [reference,withReload,enabled]
    exact (codec.diagnose_iff s).mp
      (valid.2 s ((reference_reachable_iff game canSave s).mpr reach) .reload _ step)
  · intro ok
    refine ⟨rfl,?_⟩
    intro s reach cmd out step
    cases cmd with
    | input => rfl
    | reload =>
      simp [reference,withReload] at step
      exact (codec.diagnose_iff s).mpr
        (ok s ((reference_reachable_iff game canSave s).mp reach) step.1)

/-- The codec restores every reachable permitted save exactly when no finite
command log reports a loss. This quantifies over logs of every length. -/
theorem lossless_iff_firstLoss :
    codec.Lossless game canSave ↔ ∀ commands, codec.firstLoss game canSave commands = none := by
  rw [← codec.reloadAudit_valid_iff game canSave,ReplayAudit.valid_iff_diagnose]
  exact forall_congr' fun commands => (codec.noLoss_iff game canSave commands).symm

theorem inspectReloads_ne_opening (commands : List (Command A)) (s : S) (issue : Issue S D) :
    codec.inspectReloads game canSave commands ≠ .opening s issue := by
  intro hit
  have spec := codec.reloadAudit.inspect_spec (reference game canSave) commands
  unfold inspectReloads at hit
  rw [hit] at spec
  exact nomatch spec.2

theorem inspectReloads_passed_iff (commands : List (Command A)) (state : S) :
    codec.inspectReloads game canSave commands = .passed state ↔
      codec.firstLoss game canSave commands = none ∧
      ∃ signals, (reference game canSave).replay commands = some ⟨state,signals⟩ := by
  rw [codec.noLoss_iff]
  exact codec.reloadAudit.inspect_passed_iff (reference game canSave) commands state

theorem replay_eq_of_no_loss {commands : List (Command A)}
    (hit : codec.firstLoss game canSave commands = none) :
    (reference game canSave).replay commands = (codec.withReload game canSave).replay commands :=
  (codec.clean_eq game canSave (⟨id,List.singleton⟩ : Observation S E S E)
    ((codec.noLoss_iff game canSave commands).mp hit)).1

theorem record_eq_of_no_loss {commands : List (Command A)}
    (hit : codec.firstLoss game canSave commands = none) :
    view.record (reference game canSave) commands =
      view.record (codec.withReload game canSave) commands := by
  exact Prod.ext rfl (codec.clean_eq game canSave view
    ((codec.noLoss_iff game canSave commands).mp hit)).2

private theorem before_stop {commands : List (Command A)} {n : Nat} {s : S} {cmd : Command A}
    (atCmd : codec.reloadAudit.AtInput (reference game canSave) game.initial 0 commands n s cmd) :
    commands[n]? = some cmd ∧ codec.inspectReloads game canSave (commands.take n) = .passed s := by
  obtain ⟨prior,rest,signals,rfl,rfl,run,clean⟩ := atCmd
  simp only [Nat.zero_add]
  refine ⟨by simp,?_⟩
  rw [List.take_left,codec.inspectReloads_passed_iff,codec.noLoss_iff]
  exact ⟨clean,signals,run⟩

/-- The command at this index is disabled or rejected by gameplay. Every
earlier command completed with exact restoration. -/
theorem inspectReloads_rejected {commands : List (Command A)} {n : Nat} {s : S} {cmd : Command A}
    (hit : codec.inspectReloads game canSave commands = .rejected n s cmd) :
    commands[n]? = some cmd ∧ codec.inspectReloads game canSave (commands.take n) = .passed s ∧
      (reference game canSave).step s cmd = none ∧ (codec.withReload game canSave).step s cmd = none := by
  have spec := codec.reloadAudit.inspect_spec (reference game canSave) commands
  unfold inspectReloads at hit
  rw [hit] at spec
  obtain ⟨_,atCmd,refused⟩ := spec
  obtain ⟨act,prior⟩ := codec.before_stop game canSave atCmd
  refine ⟨act,prior,refused,?_⟩
  cases cmd with
  | input => exact refused
  | reload =>
    cases h : canSave s <;> simp [reference,withReload,h] at refused ⊢

theorem inspectReloads_failed {commands : List (Command A)} {n : Nat} {s t : S}
    {cmd : Command A} {signals : List E} {issue : Issue S D}
    (hit : codec.inspectReloads game canSave commands = .failed n s cmd t signals issue) :
    commands[n]? = some .reload ∧ codec.inspectReloads game canSave (commands.take n) = .passed s ∧
      cmd = .reload ∧ t = s ∧ signals = [] ∧ canSave s ∧ codec.diagnose s = some issue := by
  have spec := codec.reloadAudit.inspect_spec (reference game canSave) commands
  unfold inspectReloads at hit
  rw [hit] at spec
  obtain ⟨_,atCmd,step,bad⟩ := spec
  obtain ⟨act,prior⟩ := codec.before_stop game canSave atCmd
  cases cmd with
  | input => contradiction
  | reload =>
    simp [reference,withReload] at step
    exact ⟨act,prior,rfl,step.2.1.symm,step.2.2,step.1,bad⟩

/-- Both reports identify the same permitted reload, state and diagnostic.
The command at zero-based index n has one-based position n + 1. Neither a
rejected command nor a completed run produces a loss. -/
theorem firstLoss_eq_some_iff (commands : List (Command A)) (loss : ReloadLoss S D) :
    codec.firstLoss game canSave commands = some loss ↔
      ∃ n, loss.index = n + 1 ∧ codec.inspectReloads game canSave commands =
        .failed n loss.state .reload loss.state [] loss.issue := by
  constructor
  · unfold firstLoss
    intro hit
    split at hit
    · rename_i n s cmd t signals issue failed
      cases hit
      obtain ⟨_,_,rfl,rfl,rfl,_⟩ := codec.inspectReloads_failed game canSave failed
      exact ⟨n,rfl,failed⟩
    · contradiction
  · rintro ⟨n,idx,failed⟩
    simp only [firstLoss,failed,← idx]

/-- A passed report certifies successful replay of both systems, with the
same final state and the same ordered signals. -/
theorem inspectReloads_passed {commands : List (Command A)} {state : S}
    (hit : codec.inspectReloads game canSave commands = .passed state) :
    ∃ signals, (reference game canSave).replay commands = some ⟨state,signals⟩ ∧
      (codec.withReload game canSave).replay commands = some ⟨state,signals⟩ := by
  obtain ⟨clean,signals,run⟩ := (codec.inspectReloads_passed_iff game canSave _ _).mp hit
  exact ⟨signals,run,(codec.replay_eq_of_no_loss game canSave clean).symm.trans run⟩

theorem firstLoss_sound {commands : List (Command A)} {loss : ReloadLoss S D}
    (hit : codec.firstLoss game canSave commands = some loss) :
    ∃ n, loss.index = n+1 ∧ commands[n]? = some .reload ∧
      (reference game canSave).endpoint game.initial (commands.take n) = some loss.state ∧
      (codec.withReload game canSave).endpoint game.initial (commands.take n) = some loss.state ∧
      canSave loss.state ∧ codec.diagnose loss.state = some loss.issue ∧
      view.record (reference game canSave) (commands.take n) =
        view.record (codec.withReload game canSave) (commands.take n) := by
  obtain ⟨n,idx,failed⟩ := (codec.firstLoss_eq_some_iff game canSave commands loss).mp hit
  obtain ⟨act,prior,_,_,_,ok,bad⟩ := codec.inspectReloads_failed game canSave failed
  obtain ⟨_,left,right⟩ := codec.inspectReloads_passed game canSave prior
  have clear := ((codec.inspectReloads_passed_iff game canSave _ _).mp prior).1
  refine ⟨n,idx,act,?_,?_,ok,bad,codec.record_eq_of_no_loss game canSave view clear⟩
  · exact (System.endpoint_eq _ _ _).trans (congrArg (Option.map Change.state) left)
  · exact (System.endpoint_eq _ _ _).trans (congrArg (Option.map Change.state) right)

end Gamelib.SaveCodec
