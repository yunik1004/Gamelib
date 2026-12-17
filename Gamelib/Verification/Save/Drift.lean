import Gamelib.Verification.Save.Reload
import Gamelib.Verification.Observation.Difference

namespace Gamelib.SaveCodec
variable {S D A E : Type} (codec : SaveCodec S D) (game : System S A E)
  (canSave : S → Bool)

variable [DecidableEq S]
variable [Hashable S] [DecidableEq A]
variable {V W : Type} (view : Observation S E V W)
variable [DecidableEq V] [DecidableEq W]

omit [Hashable S] [DecidableEq A] in
/-- Visible drift requires an exact restoration failure at or before the first visible change. -/
theorem loss_of_drift {commands : List (Command A)}
    {d : Observation.Difference (Command A) V W}
    (hit : view.diagnose view (reference game canSave) (codec.withReload game canSave)
      commands = some d) :
    ∃ loss, codec.firstLoss game canSave commands = some loss ∧ loss.index ≤ d.index := by
  let ref := reference game canSave
  let actual := codec.withReload game canSave
  cases h : codec.firstLoss game canSave commands with
  | none =>
    have same := codec.record_eq_of_no_loss game canSave view h
    have no := (view.diagnose_iff view ref actual commands).mpr same
    cases hit.symm.trans no
  | some loss =>
    obtain ⟨n,idx,_,_,_,_,_,same⟩ := codec.firstLoss_sound game canSave view h
    have before := (view.diagnose_first view ref actual hit).2 n
    have lt : ¬ d.index ≤ n := fun le => (before.mpr le) same
    exact ⟨loss,rfl,by omega⟩

/-- Detect a change in observed gameplay, including failures that occur after later inputs
or multiple reloads. Each reload counts as one command. -/
def findDrift (actions : List A) (limit : Nat) :=
  view.findDifference view (reference game canSave) (codec.withReload game canSave)
    (.reload :: actions.map Command.input) limit

theorem findDrift_sound {actions : List A} {limit : Nat} {result : RouteResult (Command A)}
    (hit : codec.findDrift game canSave view actions limit = result) :
    RouteResult.Spec (fun path => (∀ cmd ∈ path, cmd ∈ Command.reload :: actions.map Command.input) ∧
      view.record (reference game canSave) path ≠
        view.record (codec.withReload game canSave) path) limit result :=
  view.findDifference_sound view _ _ hit

end Gamelib.SaveCodec
