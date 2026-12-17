import Gamelib.Verification.Save.Commands
import Gamelib.Verification.Observation.Diagnosis

namespace Gamelib.SaveCodec
variable {S D A E : Type} (codec : SaveCodec S D) (game : System S A E)
  (canSave : S → Bool)

variable {V W : Type} (view : Observation S E V W)
variable [DecidableEq V] [DecidableEq W]

private def indexed (repair : Nat → Bool) : System S (Command A × Nat) E where
  initial := game.initial
  step s item :=
    if repair (item.2+1) then (reference game canSave).step s item.1
    else (codec.withReload game canSave).step s item.1

/-- Replay with exact restoration at selected one-based command positions. Inputs and
checkpoint permissions stay unchanged. -/
def repairRecord (repair : Nat → Bool) (commands : List (Command A)) :=
  view.record (codec.indexed game canSave repair) commands.zipIdx

omit [DecidableEq V] [DecidableEq W] in
private theorem indexed_steps (repair : Nat → Bool) (original : System S (Command A) E)
    (s : S) (commands : List (Command A)) (offset : Nat)
    (same : ∀ i, offset ≤ i → i < offset + commands.length → ∀ t cmd,
      (codec.indexed game canSave repair).step t (cmd,i) = original.step t cmd) :
    view.steps (codec.indexed game canSave repair) s (commands.zipIdx offset) =
      view.steps original s commands := by
  induction commands generalizing offset s with
  | nil => rfl
  | cons cmd rest ih =>
    simp only [List.length_cons] at same
    rw [List.zipIdx_cons,Observation.steps,Observation.steps,same offset (by omega) (by omega)]
    cases original.step s cmd with
    | none => rfl
    | some out =>
      exact congrArg (List.cons _) (ih out.state (offset+1) fun i lo hi =>
        same i (by omega) (by omega))

omit [DecidableEq V] [DecidableEq W] in
theorem repairRecord_all (commands : List (Command A)) :
    codec.repairRecord game canSave view (fun _ => true) commands =
      view.record (reference game canSave) commands := by
  exact Prod.ext rfl (codec.indexed_steps game canSave view _ _ game.initial commands 0
    (by intros; rfl))

omit [DecidableEq V] [DecidableEq W] in
theorem repairRecord_none (commands : List (Command A)) :
    codec.repairRecord game canSave view (fun _ => false) commands =
      view.record (codec.withReload game canSave) commands := by
  exact Prod.ext rfl (codec.indexed_steps game canSave view _ _ game.initial commands 0
    (by intros; rfl))

private def restoresAt (rows : List (Command A × Nat)) (index : Nat) :=
  (view.diagnose view (codec.indexed game canSave (· == index))
    (codec.indexed game canSave (fun _ => true)) rows).isNone

/-- All single reloads whose exact restoration eliminates every observed difference
in this log. A matching log has no repairs. -/
def singleRepairs (commands : List (Command A)) : List Nat :=
  match view.diagnose view (reference game canSave) (codec.withReload game canSave) commands with
  | none => []
  | some d =>
    let rows := commands.zipIdx
    (rows.take d.index).filterMap fun
      | (.input _,_) => none
      | (.reload,i) => if codec.restoresAt game canSave view rows (i+1) then some (i+1) else none

private theorem zip_take (commands : List (Command A)) (n : Nat) :
    (commands.take n).zipIdx = commands.zipIdx.take n := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < n
  · simp [List.getElem?_take_of_lt h]
  · simp [List.getElem?_take, h]

omit [DecidableEq V] [DecidableEq W] in
private theorem unchanged_before {commands : List (Command A)} {index n : Nat}
    (later : n < index)
    (fixed : codec.repairRecord game canSave view (· == index) commands =
      view.record (reference game canSave) commands) :
    view.record (reference game canSave) (commands.take n) =
      view.record (codec.withReload game canSave) (commands.take n) := by
  have earlier := congrArg (fun p => p.2.take n) fixed
  simp only [repairRecord,Observation.record,← Observation.steps_take] at earlier
  rw [← zip_take commands n] at earlier
  refine Prod.ext rfl (earlier.symm.trans ?_)
  apply codec.indexed_steps game canSave view _ (codec.withReload game canSave)
    game.initial (commands.take n) 0
  intro i lo hi t cmd
  have len := List.length_take_le n commands
  have ne : i + 1 ≠ index := by omega
  simp [indexed,ne]

theorem mem_singleRepairs (commands : List (Command A)) (i : Nat) :
    i+1 ∈ codec.singleRepairs game canSave view commands ↔
      commands[i]? = some .reload ∧
      view.record (reference game canSave) commands ≠
        view.record (codec.withReload game canSave) commands ∧
      codec.repairRecord game canSave view (· == i+1) commands =
        view.record (reference game canSave) commands := by
  unfold singleRepairs
  cases hit : view.diagnose view (reference game canSave) (codec.withReload game canSave) commands with
  | none => simp [(view.diagnose_iff view _ _ commands).mp hit]
  | some d =>
    have diff := mt (view.diagnose_iff view (reference game canSave)
      (codec.withReload game canSave) commands).mpr (by simp [hit])
    have check : codec.restoresAt game canSave view commands.zipIdx (i+1) ↔
        codec.repairRecord game canSave view (· == i+1) commands =
          view.record (reference game canSave) commands := by
      rw [← codec.repairRecord_all game canSave view commands]
      simp only [restoresAt,Option.isNone_iff_eq_none,Observation.diagnose_iff,repairRecord]
    simp only [← zip_take,List.mem_filterMap]
    constructor
    · rintro ⟨⟨cmd,j⟩,mem,eq⟩
      cases cmd with
      | input => contradiction
      | reload =>
        dsimp only at eq
        split at eq
        case isFalse => contradiction
        rename_i ok
        have ji := Nat.succ.inj (Option.some.inj eq)
        subst j
        have lt := (List.mem_zipIdx mem).2.1
        have act := List.mem_zipIdx_iff_getElem?.mp mem
        simp only [Nat.zero_add,List.length_take] at lt
        rw [List.getElem?_take_of_lt (Nat.lt_of_lt_of_le lt (Nat.min_le_left _ _))] at act
        exact ⟨act,diff,check.mp ok⟩
    · rintro ⟨act,_,fixed⟩
      have lt : i < d.index := by
        apply Nat.lt_of_not_ge
        intro le
        have changed := ((view.diagnose_first view _ _ hit).2 i).mpr le
        exact changed (codec.unchanged_before game canSave view (Nat.lt_succ_self i) fixed)
      refine ⟨(.reload,i),List.mem_zipIdx_iff_getElem?.mpr ?_,?_⟩
      · simpa only [List.getElem?_take_of_lt lt] using act
      · simp [check.mpr fixed]

end Gamelib.SaveCodec
