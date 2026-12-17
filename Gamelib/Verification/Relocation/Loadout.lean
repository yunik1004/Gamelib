import Gamelib.Presentation.Assembly.Basic
import Gamelib.Verification.Relocation.Placement
import Gamelib.Verification.Relocation.Roster

namespace Gamelib

/-- Paths are relative to one owner. Include containers and their contents. -/
abbrev Loadout (K T : Type) := List (List K × T)

namespace Loadout
variable {I K T : Type} (kit : Loadout K T)

def placements (owner : I) : List (MountPath I K × T) :=
  kit.map fun (path,item) => (⟨owner,path⟩,item)

/-- Parents precede descendants. Preserve the supplied order at equal depths. -/
def ordered : Loadout K T := kit.mergeSort fun a b => a.1.length ≤ b.1.length

theorem ordered_perm : kit.ordered.Perm kit := List.mergeSort_perm _ _

theorem ordered_depth :
    kit.ordered.Pairwise (fun a b => a.1.length ≤ b.1.length) := by
  simpa only [decide_eq_true_eq,ordered] using
    List.pairwise_mergeSort (le := fun a b : List K × T => a.1.length ≤ b.1.length)
      (by simp; intros; omega) (by simp; intros; omega) kit

end Loadout

namespace RosterEdit
variable {I K T : Type} (owner : I) (kit : Loadout K T)

private def grants : List (RosterEdit I K T) :=
  (kit.placements owner).map fun (q,k) => .equipment (.grant q k)

private def costs : List (RosterEdit I K T) :=
  (kit.placements owner).map fun (q,k) => .equipment (.consume q k)

/-- Expand one arrival into a join followed by parent-first grants. -/
def joinWith : List (RosterEdit I K T) :=
  .join owner :: grants owner kit.ordered

/-- Expand one departure into child-first consumption followed by a leave. -/
def leaveWith : List (RosterEdit I K T) :=
  costs owner kit.ordered.reverse ++ [.leave owner]

variable [DecidableEq I] [DecidableEq K] [DecidableEq T]
  {owners final : List I} {items after : List (MountPath I K × T)} {n : Nat}

private theorem run_grants
    (ok : run owners items (grants owner kit) n = .ok (final,after)) :
    final = owners ∧ after.Perm (kit.placements owner ++ items) := by
  induction kit generalizing items n with
  | nil => simp [grants,Loadout.placements,run] at ok; simp [ok.1,ok.2,Loadout.placements]
  | cons x xs ih =>
    obtain ⟨path,k⟩ := x
    let q : MountPath I K := ⟨owner,path⟩
    change run owners items (.equipment (.grant q k) :: grants owner xs) n = _ at ok
    rw [run,PlacementEdit.applyEdit] at ok
    split at ok
    · contradiction
    rename_i next step
    have eq : next = (q,k)::items := by
      dsimp only at step
      repeat' first | contradiction | split at step
      all_goals exact (Except.ok.inj step).symm
    subst next
    obtain ⟨same,perm⟩ := ih ok
    exact ⟨same,perm.trans List.perm_middle⟩

private theorem run_costs
    (ok : run owners items (costs owner kit ++ [.leave owner]) n = .ok (final,after)) :
    final = owners.erase owner ∧ items.Perm (kit.placements owner ++ after) ∧
      after.filter (fun x => x.1.root == owner) = [] := by
  induction kit generalizing items n with
  | nil =>
    change run owners items [.leave owner] n = _ at ok
    rw [run] at ok
    split at ok
    · contradiction
    split at ok
    · contradiction
    rename_i absent
    simp [run] at ok
    refine ⟨ok.1.symm,by simp [ok.2,Loadout.placements],?_⟩
    rw [← ok.2]
    exact List.filter_eq_nil_iff.mpr (List.find?_eq_none.mp absent)
  | cons x xs ih =>
    obtain ⟨path,k⟩ := x
    let q : MountPath I K := ⟨owner,path⟩
    change run owners items (.equipment (.consume q k) :: (costs owner xs ++ [.leave owner])) n =
      _ at ok
    rw [run,PlacementEdit.applyEdit] at ok
    split at ok
    · contradiction
    rename_i next step
    split at step
    · contradiction
    split at step
    · rename_i mem
      split at step
      · contradiction
      cases step
      obtain ⟨same,perm,empty⟩ := ih ok
      exact ⟨same,(List.perm_cons_erase mem).trans (.cons _ perm),empty⟩
    · split at step <;> contradiction

theorem run_joinWith
    (ok : run owners items (joinWith owner kit) n = .ok (final,after)) :
    final = owner :: owners ∧ after.Perm (kit.placements owner ++ items) := by
  rw [joinWith,run] at ok
  split at ok
  · contradiction
  obtain ⟨same,perm⟩ := run_grants owner kit.ordered ok
  exact ⟨same,perm.trans ((kit.ordered_perm.map _).append_right items)⟩

theorem run_leaveWith
    (ok : run owners items (leaveWith owner kit) n = .ok (final,after)) :
    final = owners.erase owner ∧ items.Perm (kit.placements owner ++ after) ∧
      after.filter (fun x => x.1.root == owner) = [] := by
  obtain ⟨same,perm,empty⟩ := run_costs owner kit.ordered.reverse ok
  have reorder := (List.reverse_perm kit.ordered).trans kit.ordered_perm
  exact ⟨same,perm.trans ((reorder.map _).append_right after),empty⟩

/-- A successful departure accounts for every previously equipped item
of the leaving owner, with its full path and multiplicity. -/
theorem leaveWith_exact
    (ok : run owners items (leaveWith owner kit) n = .ok (final,after)) :
    (items.filter (fun x => x.1.root == owner)).Perm (kit.placements owner) := by
  obtain ⟨_,perm,empty⟩ := run_leaveWith owner kit ok
  have keep : (kit.placements owner).filter (fun x => x.1.root == owner) =
      kit.placements owner := by
    apply List.filter_eq_self.mpr
    intro x mem
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp mem
    simp
  simpa only [List.filter_append,empty,keep,List.append_nil] using
    perm.filter (fun x => x.1.root == owner)

end RosterEdit
end Gamelib
