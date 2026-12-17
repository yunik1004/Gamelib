import Gamelib.Simulation.StandingIndex.Save
import Gamelib.Core.Grouping.Distinct
import Std.Data.HashMap

/-! Check long cause histories and identify the first invalid relationship row. -/

namespace Gamelib.Standing
namespace Index

variable {K C : Type} [DecidableEq K] [Hashable K] [DecidableEq C]
variable {rules : K → Standing C}

open Internal

private def checkHistory [Hashable C] (r : Standing C) (e : Entry C) :
    Decidable (WellFormed r e) := by
  unfold WellFormed Valid
  letI : Decidable e.seen.Nodup :=
    if e.seen[8]?.isSome then decidable_of_bool _ (nodupIndexed_iff e.seen)
    else inferInstance
  infer_instance

/-- Load a checkpoint with hashable cause IDs. Check histories longer than
eight causes with a separate hash set per row. A cause may appear under
different keys. Repeated causes within one row still invalidate the save. -/
def loadIndexed? [Hashable C] (rules : K → Standing C) (rows : List (K × Entry C)) :=
  loadFast checkHistory rules rows

@[simp] theorem loadIndexed?_eq [Hashable C] (rules : K → Standing C)
    (rows : List (K × Entry C)) : loadIndexed? rules rows = load? rules rows :=
  (loadFast_eq checkHistory rules rows).symm

/-- The first invalid saved row. Row and cause positions start at zero.
A repeated cause points to its second occurrence within the row. -/
inductive LoadIssue (K C : Type) where
  | duplicateKey (row : Nat) (key : K)
  | invalidLevel (row : Nat) (key : K) (level low high : Int)
  | duplicateCause (row : Nat) (key : K) (position : Nat) (cause : C)
  deriving DecidableEq, Repr

section Checked
variable [Hashable C]

private def inspectRow (rules : K → Standing C) (i : Nat) (k : K) (e : Entry C) :
    Option (LoadIssue K C) :=
  let r := rules k
  if r.low ≤ e.level ∧ e.level ≤ r.high then
    (firstDuplicateIndexed? e.seen).map fun (j,c) => .duplicateCause i k j c
  else some (.invalidLevel i k e.level r.low r.high)

omit [DecidableEq K] [Hashable K] in
private theorem inspectRow_iff (rules : K → Standing C) (i : Nat) (k : K) (e : Entry C) :
    inspectRow rules i k e = none ↔ WellFormed (rules k) e := by
  unfold inspectRow
  dsimp only
  split <;> simp_all [WellFormed,Valid,firstDuplicateIndexed?_eq_none_iff] <;> omega

/-- Restore the saved index or report the first bad row. On that row, check
the key first, then the level and finally the history. Different keys may
record the same cause. -/
def loadChecked (rules : K → Standing C) (rows : List (K × Entry C)) :
    Except (LoadIssue K C) (Index rules) :=
  restore LoadIssue.duplicateKey (inspectRow rules) rules (inspectRow_iff rules) rows

@[simp] theorem loadChecked_toOption (rules : K → Standing C) (rows : List (K × Entry C)) :
    (loadChecked rules rows).toOption = load? rules rows :=
  restore_eq _ _ _ _ _

/-- All earlier rows are valid. A level error has a fresh key. A cause error
also has a valid level and a duplicate-free history up to the reported offset. -/
def LoadIssue.Evidence (rules : K → Standing C) (rows : List (K × Entry C))
    (issue : LoadIssue K C) : Prop :=
  ∃ before k e rest, rows = before ++ (k,e) :: rest ∧ Accepts rules before ∧
    match issue with
    | .duplicateKey i key => i = before.length ∧ key = k ∧ k ∈ before.map Prod.fst
    | .invalidLevel i key level low high =>
      i = before.length ∧ key = k ∧ k ∉ before.map Prod.fst ∧
      level = e.level ∧ low = (rules k).low ∧ high = (rules k).high ∧ ¬ (rules k).Valid e
    | .duplicateCause i key j c =>
      i = before.length ∧ key = k ∧ k ∉ before.map Prod.fst ∧ (rules k).Valid e ∧
      ∃ prior tail, e.seen = prior ++ c :: tail ∧ j = prior.length ∧ prior.Nodup ∧ c ∈ prior

private theorem collect_evidence (rules : K → Standing C) (rows before : List (K × Entry C))
    (table : Std.HashMap K (Entry C)) (ok : Accepts rules before)
    (inv : ∀ k : K, k ∈ table ↔ k ∈ before.map Prod.fst) {issue : LoadIssue K C}
    (bad : collect LoadIssue.duplicateKey (inspectRow rules) table before.length rows =
      .error issue) : issue.Evidence rules (before ++ rows) := by
  induction rows generalizing before table with
  | nil => contradiction
  | cons p rows ih =>
    obtain ⟨k,e⟩ := p
    rw [collect] at bad
    dsimp only at bad
    rw [Std.HashMap.containsThenInsert_fst,Std.HashMap.containsThenInsert_snd] at bad
    split at bad
    · rename_i seen
      cases bad
      exact ⟨before,k,e,rows,rfl,ok,rfl,rfl,(inv k).mp (Std.HashMap.contains_iff_mem.mp seen)⟩
    rename_i unseen
    have fresh : k ∉ before.map Prod.fst := by simpa [inv] using unseen
    cases h : inspectRow rules before.length k e with
    | none =>
      rw [h] at bad
      have valid := (inspectRow_iff _ _ _ _).mp h
      have next : Accepts rules (before ++ [(k,e)]) := by
        obtain ⟨nd,all⟩ := ok
        simp [Accepts,List.nodup_append,nd]
        grind
      have mem : ∀ a : K, a ∈ table.insert k e ↔
          a ∈ (before ++ [(k,e)]).map Prod.fst := by
        intro a
        simp only [Std.HashMap.mem_insert,beq_iff_eq,inv,List.map_append,List.mem_append,
          List.map_cons,List.map_nil,List.mem_singleton]
        grind
      simpa using ih _ _ next mem (by simpa using bad)
    | some err =>
      rw [h] at bad
      cases bad
      refine ⟨before,k,e,rows,rfl,ok,?_⟩
      unfold inspectRow at h
      dsimp only at h
      split at h
      · rename_i level
        obtain ⟨⟨i,c⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨rfl,rfl,fresh,level,firstDuplicateIndexed?_evidence hit⟩
      · rename_i invalid
        cases h
        exact ⟨rfl,rfl,fresh,rfl,rfl,rfl,invalid⟩

theorem loadChecked_evidence (rules : K → Standing C) {rows : List (K × Entry C)}
    {issue : LoadIssue K C} (bad : loadChecked rules rows = .error issue) :
    issue.Evidence rules rows := by
  unfold loadChecked restore at bad
  split at bad
  · rename_i err h
    cases bad
    exact collect_evidence rules rows [] ∅ (by simp [Accepts]) (by simp) h
  · contradiction

end Checked

end Index
end Gamelib.Standing
