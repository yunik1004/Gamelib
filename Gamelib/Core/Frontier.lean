import Std.Data.HashMap
import Gamelib.Core.BudgetIndex
import Gamelib.Core.Pareto

namespace Gamelib.Pareto

variable {A : Type} (price usage : A → Nat)

def noMore (a b : A) : Bool := price a ≤ price b && usage a ≤ usage b

-- Use a width above all usage values so one price unit outweighs any usage difference.
private def rank (width : Nat) (a : A × Nat) :=
  price a.1 * width + usage a.1

private theorem rank_le {width : Nat} {x y : A × Nat}
    (hy : usage y.1 < width) :
    (usage x.1 ≤ usage y.1 ∧ rank price usage width x ≤ rank price usage width y) ↔
      noMore price usage x.1 y.1 := by
  simp only [rank,noMore,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨le,h⟩
    refine ⟨?_,le⟩
    apply Nat.le_of_not_gt
    intro gt
    have step := Nat.mul_le_mul_right width gt
    rw [Nat.succ_mul] at step
    omega
  · rintro ⟨le,h⟩
    exact ⟨h,Nat.add_le_add (Nat.mul_le_mul_right width le) h⟩

-- Reverse before indexing so stable lookup prefers the last equivalent row.
private def table (width : Nat) (xs : List A) (i : Nat) :=
  BudgetIndex.build (rank price usage width) (fun x => usage x.1) (xs.zipIdx i).reverse

private def selected (idx : BudgetIndex (A × Nat)) (x : A × Nat) : Bool :=
  (idx.lookup (usage x.1)).any (fun y => y.2 == x.2)

private theorem table_cons (width : Nat) (xs : List A) (i : Nat) (a : A) (b : Nat) :
    (table price usage width (a::xs) i).lookup b =
      let old := (table price usage width xs (i+1)).lookup b
      if usage a ≤ b then
        some (old.elim (a,i) (fun p => minOn (rank price usage width) p (a,i)))
      else old := by
  simp only [table,BudgetIndex.lookup_build,List.zipIdx_cons,List.reverse_cons,
    List.filter_append,List.minOn?_append]
  split <;> rename_i h <;> simp [h]
  all_goals cases List.minOn? (rank price usage width) _ <;> rfl

private theorem lookup_spec (width : Nat) (xs : List A) (i b : Nat) :
    match (table price usage width xs i).lookup b with
    | none => ∀ x ∈ xs.zipIdx i, ¬usage x.1 ≤ b
    | some p => p ∈ xs.zipIdx i ∧ usage p.1 ≤ b ∧
        ∀ q ∈ xs.zipIdx i, usage q.1 ≤ b → rank price usage width p ≤ rank price usage width q := by
  rw [table,BudgetIndex.lookup_build]
  cases h : List.minOn? (rank price usage width) _ with
  | none =>
    intro x m le
    have mem := (List.mem_filter (p := fun y : A × Nat => decide (usage y.1 ≤ b))).mpr
      ⟨List.mem_reverse.mpr m,decide_eq_true le⟩
    have yes := List.isSome_minOn?_of_mem (f := rank price usage width) mem
    rw [h] at yes
    contradiction
  | some p =>
    obtain ⟨m,ok⟩ := List.mem_filter.mp (List.minOn?_mem h)
    refine ⟨List.mem_reverse.mp m,of_decide_eq_true ok,fun q mq le => ?_⟩
    have mem := (List.mem_filter (p := fun y : A × Nat => decide (usage y.1 ≤ b))).mpr
      ⟨List.mem_reverse.mpr mq,decide_eq_true le⟩
    have best := List.apply_get_minOn?_le_of_mem (f := rank price usage width) mem
    rw [Option.get_of_eq_some _ h] at best
    exact best

private def strict (a b : A) := noMore price usage a b && !noMore price usage b a

private theorem selected_tail {width : Nat} {xs : List A} {i : Nat} (a : A)
    {y : A × Nat} (m : y ∈ xs.zipIdx (i+1)) (bound : usage y.1 < width)
    (ba : usage a < width) :
    selected usage (table price usage width (a::xs) i) y =
      (!strict price usage a y.1 && selected usage (table price usage width xs (i+1)) y) := by
  obtain ⟨x,j⟩ := y
  have different : i ≠ j := by have := (List.mem_zipIdx m).1; omega
  unfold selected
  rw [table_cons]
  dsimp only
  by_cases ok : usage a ≤ usage x
  · rw [ite_eq_left ok]
    have spec := lookup_spec price usage width xs (i+1) (usage x)
    cases h : (table price usage width xs (i+1)).lookup (usage x) <;> rw [h] at spec
    · exact absurd (Nat.le_refl _) (spec (x,j) m)
    · rename_i p
      obtain ⟨u,v⟩ := p
      by_cases eq : v = j
      · subst v
        have same := (List.mem_zipIdx spec.1).2.2.trans (List.mem_zipIdx m).2.2.symm
        subst u
        have le := rank_le price usage (x := (a,i)) (y := (x,j)) bound
        have less : usage a < usage x → price a ≤ price x →
            rank price usage width (a,i) < rank price usage width (x,j) :=
          fun h k => Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right width k) h
        have cheaper : price a < price x →
            rank price usage width (a,i) < rank price usage width (x,j) := by
          intro h
          have step := Nat.mul_le_mul_right width h
          rw [Nat.succ_mul] at step
          simp only [rank]
          omega
        have rev := rank_le price usage (x := (x,j)) (y := (a,i)) ba
        simp only [noMore,Bool.and_eq_true,decide_eq_true_eq] at le rev bound
        simp only [Option.elim,minOn,Option.any,strict]
        split <;> apply Bool.eq_iff_iff.mpr <;> simp [noMore,different] <;> grind
      · simp only [Option.elim,minOn,Option.any]
        split <;> apply Bool.eq_iff_iff.mpr <;> simp [eq,different]
  · simp [ok,strict,noMore]

private theorem selected_head {width : Nat} (xs : List A) (i : Nat) (a : A)
    (bound : usage a < width) :
    selected usage (table price usage width (a::xs) i) (a,i) =
      !(xs.any fun x => noMore price usage x a) := by
  have spec := lookup_spec price usage width xs (i+1) (usage a)
  simp only [selected,table_cons,Nat.le_refl,↓reduceIte]
  have mem (x : A) (h : x ∈ xs) : ∃ j, (x,j) ∈ xs.zipIdx (i+1) := by
    rw [← List.zipIdx_map_fst (i+1) xs] at h
    obtain ⟨⟨_,j⟩,hit,rfl⟩ := List.mem_map.mp h
    exact ⟨j,hit⟩
  cases h : (table price usage width xs (i+1)).lookup (usage a) <;> rw [h] at spec
  · simp only [Option.elim,Option.any,beq_self_eq_true]
    symm
    simp only [Bool.not_eq_true',List.any_eq_false]
    intro x m
    obtain ⟨j,mj⟩ := mem x m
    have bad : ¬usage x ≤ usage a := spec (x,j) mj
    simp [noMore,bad]
  · rename_i p
    obtain ⟨x,j⟩ := p
    have diff : j ≠ i := by have := (List.mem_zipIdx spec.1).1; omega
    have equiv : (xs.any fun x => noMore price usage x a) ↔
        rank price usage width (x,j) ≤ rank price usage width (a,i) := by
      constructor
      · intro hit
        obtain ⟨y,my,dom⟩ := List.any_eq_true.mp hit
        obtain ⟨k,mk⟩ := mem y my
        obtain ⟨le,key⟩ := (rank_le price usage (x := (y,k)) (y := (a,i)) bound).mpr dom
        exact Nat.le_trans (spec.2.2 _ mk le) key
      · intro le
        have mx : x ∈ xs := by
          rw [← List.zipIdx_map_fst (i+1) xs]
          exact List.mem_map_of_mem spec.1
        exact List.any_eq_true.mpr ⟨x,mx,(rank_le price usage (x := (x,j))
          (y := (a,i)) bound).mp ⟨spec.2.1,le⟩⟩
    simp only [Option.elim,minOn]
    split <;> apply Bool.eq_iff_iff.mpr <;> simp [diff] <;> grind

private theorem step (x : A) (xs : List A) :
    frontier (noMore price usage) (x::xs) =
      let rest := (frontier (noMore price usage) xs).filter (fun y => !strict price usage x y)
      if xs.any (fun y => noMore price usage y x) then rest else x::rest := by
  let rel := noMore price usage
  have refl (a : A) : rel a a := by simp [rel,noMore]
  have trans {a b c : A} : rel a b → rel b c → rel a c := by
    simp [rel,noMore]
    omega
  rw [frontier]
  by_cases h : xs.any (fun y => noMore price usage y x)
  · obtain ⟨y,m,le⟩ := List.any_eq_true.mp h
    obtain ⟨z,mz,better⟩ := covers rel refl trans xs y m
    have zx := trans better le
    rw [ite_eq_left (List.any_eq_true.mpr ⟨z,mz,zx⟩)]
    dsimp only
    rw [ite_eq_left h]
    symm
    apply List.filter_eq_self.mpr
    intro w mw
    by_cases dom : rel x w
    · have eq := eq_of_better rel mz mw (trans zx dom)
      subst w
      simp [strict,show noMore price usage z x = true from zx]
    · simp [strict,show ¬noMore price usage x w from dom]
  · have no (y) (m : y ∈ frontier rel xs) : ¬rel y x :=
      fun yes => h (List.any_eq_true.mpr ⟨y,subset rel xs m,yes⟩)
    rw [ite_eq_right (fun hit => by
      obtain ⟨y,m,yes⟩ := List.any_eq_true.mp hit
      exact no y m yes)]
    dsimp only
    rw [ite_eq_right h]
    congr 1
    apply List.filter_congr
    intro y m
    simp [strict,show ¬noMore price usage y x from no y m]

private def collect (width : Nat) (xs : List A) (i : Nat) :=
  let idx := table price usage width xs i
  ((xs.zipIdx i).filter (selected usage idx)).map Prod.fst

private theorem collect_eq (width : Nat) (xs : List A) (i : Nat)
    (bound : ∀ x ∈ xs, usage x < width) :
    collect price usage width xs i = frontier (noMore price usage) xs := by
  induction xs generalizing i with
  | nil => simp [collect,frontier]
  | cons a xs ih =>
    obtain ⟨ba,bs⟩ := List.forall_mem_cons.mp bound
    rw [step,← ih (i+1) bs]
    have tail := List.filter_congr (l := xs.zipIdx (i+1)) (fun y m =>
      selected_tail price usage a m (bs y.1 (by
        have h := List.mem_map_of_mem (f := Prod.fst) m
        simpa using h)) ba)
    simp only [collect,List.zipIdx_cons,List.filter_cons,selected_head price usage xs i a ba,
      tail,List.filter_map,List.filter_filter,Function.comp_def]
    cases xs.any (fun x => noMore price usage x a) <;> simp

/-- Two natural-number measures, both minimized. Equal pairs keep the last
occurrence and surviving choices retain their input order. -/
def frontier₂ (xs : List A) : List A :=
  collect price usage ((xs.map usage).max?.getD 0 + 1) xs 0

theorem frontier₂_eq (xs : List A) :
    frontier₂ price usage xs = frontier (noMore price usage) xs := by
  apply collect_eq
  intro x m
  have le := List.le_max?_get_of_mem (List.mem_map_of_mem (f := usage) m)
  apply Nat.lt_succ_of_le
  have eq := Option.some_get (List.isSome_max?_of_mem (List.mem_map_of_mem (f := usage) m))
  rw [← eq]
  exact le

private def positions (xs : List Rat) (i : Nat) : Std.HashMap Rat Nat :=
  (xs.zipIdx i).foldr (fun e m => m.insert e.1 e.2) ∅

private theorem positions_mem (xs : List Rat) (i : Nat) (x : Rat) (m : x ∈ xs) :
    (x, ((positions xs i)[x]?).getD 0) ∈ xs.zipIdx i := by
  induction xs generalizing i with
  | nil => simp at m
  | cons a xs ih =>
    have step : positions (a :: xs) i = (positions xs (i+1)).insert a i := by
      simp [positions,List.zipIdx_cons]
    rw [step,Std.HashMap.getElem?_insert,List.zipIdx_cons]
    by_cases h : a = x
    · simp [h]
    · simp [h,ih (i+1) ((List.mem_cons.mp m).resolve_left (Ne.symm h))]

private def indexCosts (read : A → Rat) (xs : List A) :=
  positions ((xs.map read).mergeSort fun a b => a ≤ b) 0

private def ranks (read : A → Rat) (idx : Std.HashMap Rat Nat) (x : A) :=
  (idx[read x]?).getD 0

private theorem ranks_le (read : A → Rat) (xs : List A) {x y : A}
    (mx : x ∈ xs) (my : y ∈ xs) :
    ranks read (indexCosts read xs) x ≤ ranks read (indexCosts read xs) y ↔ read x ≤ read y := by
  let sorted := (xs.map read).mergeSort fun a b => a ≤ b
  have order : sorted.Pairwise (fun a b => decide (a ≤ b) = true) :=
    List.pairwise_mergeSort (by simp; intros; grind) (by simp; intros; grind) _
  let pos := ranks read (indexCosts read xs)
  have atRank (a : A) (m : a ∈ xs) :
      ∃ h : pos a < sorted.length, read a = sorted[pos a]'h := by
    have h := List.mem_zipIdx (positions_mem sorted 0 (read a)
      (by simpa [sorted] using List.mem_map_of_mem (f := read) m))
    simp only [Nat.zero_add,Nat.sub_zero] at h
    exact ⟨h.2.1,h.2.2⟩
  have mono (a b : A) (ma : a ∈ xs) (mb : b ∈ xs)
      (le : pos a ≤ pos b) : read a ≤ read b := by
    obtain ⟨ha,ea⟩ := atRank a ma
    obtain ⟨hb,eb⟩ := atRank b mb
    rw [ea,eb]
    rcases Nat.eq_or_lt_of_le le with e | lt
    · simp [e]
    · exact of_decide_eq_true (List.pairwise_iff_getElem.mp order _ _ ha hb lt)
  refine ⟨mono x y mx my,fun le => ?_⟩
  apply Classical.byContradiction
  intro h
  have eq := Rat.le_antisymm le (mono y x my mx (Nat.le_of_not_ge h))
  simp [ranks,eq] at h

/-- Minimize two exact rational costs. Equal pairs keep the last witness. -/
def frontierRat (first second : A → Rat) (xs : List A) :=
  let left := indexCosts first xs
  let right := indexCosts second xs
  frontier₂ (ranks first left) (ranks second right) xs

theorem frontierRat_eq (first second : A → Rat) (xs : List A) :
    frontierRat first second xs =
      frontier (fun a b => first a ≤ first b && second a ≤ second b) xs := by
  simp only [frontierRat]
  rw [frontier₂_eq]
  apply frontier_congr
  intro a ma b mb
  apply Bool.eq_iff_iff.mpr
  simp only [noMore,Bool.and_eq_true,decide_eq_true_eq,ranks_le _ xs ma mb]

end Gamelib.Pareto
