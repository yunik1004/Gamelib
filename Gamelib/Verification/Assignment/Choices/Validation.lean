import Gamelib.Verification.Assignment.Picks

/-! Validate proposed choices and identify failures by occurrence index. -/

namespace Gamelib.Assignment

variable {A C : Type} (compatible : A × C → A × C → Bool)
variable (options : A → List C) (fits : A × C → Bool)

/-- Keep the item with each permitted choice, in the original option order. -/
def choices (b : A) :=
  ((options b).filter fun c => fits (b,c)).map (b,·)

theorem mem_choices (a : A) (c : C) :
    (a,c) ∈ choices options fits a ↔ c ∈ options a ∧ fits (a,c) := by
  simp [choices]

/-- Tagging each row with its item preserves order and repeated occurrences. -/
theorem picks_tagged
    (items : List A) (plan : List (A × C)) :
    Picks (items.map (fun a => (options a).map (a,·))) plan ↔ plan.map Prod.fst = items ∧
      ∀ e ∈ plan, e.2 ∈ options e.1 := by
  induction items generalizing plan with
  | nil => cases plan <;> simp [Picks]
  | cons b items ih =>
    cases plan with
    | nil => simp [Picks]
    | cons e plan =>
      obtain ⟨x,c⟩ := e
      simp [Picks,ih]
      grind

theorem picks_choices
    (items : List A) (plan : List (A × C)) :
    Picks (items.map (choices options fits)) plan ↔ plan.map Prod.fst = items ∧
      ∀ e ∈ plan, e.2 ∈ options e.1 ∧ fits e := by
  unfold choices
  simpa using
    picks_tagged (fun a => (options a).filter fun c => fits (a,c)) items plan

/-- Check one choice per item, including repeated items. Only choices need equality. -/
def checkChoices [DecidableEq C] (items : List A) (slots : List C) :=
  let ps := items.zipWith Prod.mk slots
  items.length == slots.length &&
    ps.all (fun e => (options e.1).contains e.2 && fits e) &&
    decide (ps.Pairwise fun a b => compatible a b)

theorem checkChoices_iff [DecidableEq C] (items : List A) (slots : List C) :
    checkChoices compatible options fits items slots ↔
      items.length = slots.length ∧
        Valid compatible (items.map (choices options fits)) (items.zip slots) := by
  by_cases eq : items.length = slots.length
  · simp [← List.zip_eq_zipWith,checkChoices,Valid,picks_choices,eq,List.map_fst_zip (Nat.le_of_eq eq)]
  · simp [checkChoices,eq]

/-- Positions count occurrences from zero, even for repeated items. -/
inductive ChoiceIssue where
  | count (expected actual : Nat)
  | unavailable (index : Nat)
  | rejected (index : Nat)
  | incompatible (earlier later : Nat)
  deriving Repr, DecidableEq

namespace Internal

def rowIssue? [DecidableEq C] (entry : (A × C) × Nat) : Option ChoiceIssue :=
  let (e,i) := entry
  if e.2 ∉ options e.1 then some (.unavailable i)
  else if fits e then none else some (.rejected i)

def pairIssue? (a b : (A × C) × Nat) : Option ChoiceIssue :=
  if compatible a.1 b.1 then none else some (.incompatible a.2 b.2)

def rowIssues [DecidableEq C] (ps : List (A × C)) : List ChoiceIssue :=
  ps.zipIdx.filterMap (rowIssue? options fits)

def pairIssues (ps : List (A × C)) : List ChoiceIssue :=
  let entries := ps.zipIdx
  entries.flatMap fun a =>
    (entries.drop (a.2+1)).filterMap (pairIssue? compatible a)

def pairs : List ((A × C) × Nat) → List ChoiceIssue
  | [] => []
  | a :: xs => xs.filterMap (pairIssue? compatible a) ++ pairs xs

theorem pairs_eq (all : List ((A × C) × Nat)) (ps : List (A × C)) (n : Nat)
    (suffix : all.drop n = ps.zipIdx n) :
    pairs compatible (ps.zipIdx n) =
      (ps.zipIdx n).flatMap fun a =>
        (all.drop (a.2+1)).filterMap (pairIssue? compatible a) := by
  induction ps generalizing n with
  | nil => rfl
  | cons a ps ih =>
    have next : all.drop (n+1) = ps.zipIdx (n+1) := by
      rw [← List.drop_drop,suffix,List.zipIdx_cons,List.drop_succ_cons,List.drop_zero]
    rw [List.zipIdx_cons,pairs,List.flatMap_cons,ih _ next]
    simp only [next]

end Internal

open Assignment.Internal (rowIssue? pairIssue? rowIssues pairIssues pairs pairs_eq)

/-- Report a count mismatch first. With matching counts, report all ineligible
choices in input order. Only when every choice is eligible, report all
incompatible pairs in lexicographic order of their positions. -/
def choiceIssues [DecidableEq C] (items : List A) (slots : List C) : List ChoiceIssue :=
  if items.length ≠ slots.length then [.count items.length slots.length] else
    let ps := items.zipWith Prod.mk slots
    let issues := rowIssues options fits ps
    if issues.isEmpty then pairIssues compatible ps else issues

private theorem rows_clear [DecidableEq C] (ps : List (A × C)) :
    rowIssues options fits ps = [] ↔ ∀ e ∈ ps, e.2 ∈ options e.1 ∧ fits e := by
  simp only [rowIssues,rowIssue?,List.filterMap_eq_nil_iff,Prod.forall,List.mem_zipIdx_iff_getElem?]
  constructor
  · intro h a c he
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
    specialize h a c i hi
    split at h <;> simp_all
  · intro h a c i hi
    obtain ⟨mem,ok⟩ := h a c (List.mem_iff_getElem?.mpr ⟨i,hi⟩)
    simp [mem,ok]

private theorem later_mem {ps : List (A × C)} {e : A × C} {i j : Nat} :
    (e,j) ∈ ps.zipIdx.drop (i+1) ↔ i < j ∧ ps[j]? = some e := by
  simp only [List.mem_iff_getElem?,List.getElem?_drop,List.getElem?_zipIdx,
    Option.map_eq_some_iff,Prod.mk.injEq,Nat.zero_add]
  constructor
  · rintro ⟨k,b,hit,rfl,rfl⟩
    exact ⟨by omega,hit⟩
  · rintro ⟨lt,hit⟩
    refine ⟨j-(i+1),e,?_,rfl,by omega⟩
    rwa [Nat.add_sub_of_le lt]

theorem Internal.pairIssues_eq_nil_iff (ps : List (A × C)) :
    pairIssues compatible ps = [] ↔ ps.Pairwise (fun a b => compatible a b) := by
  simp only [pairIssues,pairIssue?,List.flatMap_eq_nil_iff,List.filterMap_eq_nil_iff,
    Prod.forall,List.mem_zipIdx_iff_getElem?,later_mem,List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj lt
    have ok := h ps[i].1 ps[i].2 i (List.getElem?_eq_getElem hi)
      ps[j].1 ps[j].2 j ⟨lt,List.getElem?_eq_getElem hj⟩
    simpa using ok
  · rintro h a x i hi b y j ⟨lt,hj⟩
    obtain ⟨u,ha⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨v,hb⟩ := List.getElem?_eq_some_iff.mp hj
    simpa [ha,hb] using h i j u v lt

theorem choiceIssues_eq_nil_iff [DecidableEq C] (items : List A) (slots : List C) :
    choiceIssues compatible options fits items slots = [] ↔
      checkChoices compatible options fits items slots := by
  rw [checkChoices_iff]
  unfold choiceIssues
  split
  · simp_all
  · rename_i eq
    simp at eq
    simp only [← List.zip_eq_zipWith,List.isEmpty_iff,Valid,picks_choices,
      List.map_fst_zip (Nat.le_of_eq eq),eq,true_and,← rows_clear]
    split <;> rename_i h <;> simp [h,Assignment.Internal.pairIssues_eq_nil_iff]

/-- A diagnostic names the exact failed check in the original proposal.
Pair checks require all individual choices to be eligible. -/
def ChoiceIssue.Applies (items : List A) (slots : List C) (issue : ChoiceIssue) : Prop :=
  let ps := items.zip slots
  match issue with
  | .count n m => items.length ≠ slots.length ∧ n = items.length ∧ m = slots.length
  | .unavailable i => items.length = slots.length ∧
      ∃ e, ps[i]? = some e ∧ e.2 ∉ options e.1
  | .rejected i => items.length = slots.length ∧
      ∃ e, ps[i]? = some e ∧ e.2 ∈ options e.1 ∧ fits e = false
  | .incompatible i j => items.length = slots.length ∧
      (∀ e ∈ ps, e.2 ∈ options e.1 ∧ fits e) ∧ i < j ∧
      ∃ a b, ps[i]? = some a ∧ ps[j]? = some b ∧ compatible a b = false

private theorem row_mem [DecidableEq C] (ps : List (A × C)) (issue : ChoiceIssue) :
    issue ∈ rowIssues options fits ps ↔
      ∃ e i, ps[i]? = some e ∧
        ((e.2 ∉ options e.1 ∧ issue = .unavailable i) ∨
         (e.2 ∈ options e.1 ∧ fits e = false ∧ issue = .rejected i)) := by
  simp only [rowIssues,rowIssue?,List.mem_filterMap,Prod.exists,List.mem_zipIdx_iff_getElem?]
  apply exists_congr; intro a
  apply exists_congr; intro c
  apply exists_congr; intro i
  by_cases h : c ∈ options a <;> cases fits (a,c) <;> simp [h,eq_comm]

private theorem pair_mem (ps : List (A × C)) (issue : ChoiceIssue) :
    issue ∈ pairIssues compatible ps ↔
      ∃ i j, issue = .incompatible i j ∧ i < j ∧
        ∃ a b, ps[i]? = some a ∧ ps[j]? = some b ∧ compatible a b = false := by
  simp only [pairIssues,pairIssue?,List.mem_flatMap,List.mem_filterMap,Prod.exists,
    List.mem_zipIdx_iff_getElem?,later_mem]
  constructor
  · rintro ⟨a,x,i,hi,b,y,j,⟨lt,hj⟩,hit⟩
    split at hit
    · contradiction
    · exact ⟨i,j,(Option.some.inj hit).symm,lt,a,x,b,y,hi,hj,by simp_all⟩
  · rintro ⟨i,j,rfl,lt,a,x,b,y,hi,hj,bad⟩
    exact ⟨a,x,i,hi,b,y,j,⟨lt,hj⟩,by simp [bad]⟩

theorem mem_choiceIssues [DecidableEq C] (items : List A) (slots : List C) (issue : ChoiceIssue) :
    issue ∈ choiceIssues compatible options fits items slots ↔
      ChoiceIssue.Applies compatible options fits items slots issue := by
  by_cases eq : items.length = slots.length
  · have all : issue ∈ choiceIssues compatible options fits items slots ↔
        issue ∈ rowIssues options fits (items.zip slots) ∨
        (rowIssues options fits (items.zip slots) = [] ∧
          issue ∈ pairIssues compatible (items.zip slots)) := by
      simp only [← List.zip_eq_zipWith,choiceIssues,eq,ne_eq,not_true_eq_false,ite_false,List.isEmpty_iff]
      split <;> rename_i h <;> simp [h]
    rw [all,row_mem,rows_clear,pair_mem]
    cases issue <;> simp [ChoiceIssue.Applies,eq] <;> grind
  · cases issue <;> simp [choiceIssues,ChoiceIssue.Applies,eq]

private def firstPair : List ((A × C) × Nat) → Option ChoiceIssue
  | [] => none
  | a :: rest =>
    match rest.findSome? (pairIssue? compatible a) with
    | some hit => some hit
    | none => firstPair rest

private theorem firstPair_eq (xs : List ((A × C) × Nat)) :
    firstPair compatible xs = (pairs compatible xs).head? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [firstPair,pairs,List.head?_append,List.head?_filterMap,ih]
    cases xs.findSome? (pairIssue? compatible a) <;> rfl

/-- Stop at the first count, eligibility or pair failure, in the order of
`choiceIssues`. No list of failures is allocated. -/
def firstChoiceIssue? [DecidableEq C] (items : List A) (slots : List C) : Option ChoiceIssue :=
  if items.length ≠ slots.length then some (.count items.length slots.length) else
    let entries := (items.zipWith Prod.mk slots).zipIdx
    match entries.findSome? (rowIssue? options fits) with
    | some hit => some hit
    | none => firstPair compatible entries

theorem firstChoiceIssue?_eq [DecidableEq C] (items : List A) (slots : List C) :
    firstChoiceIssue? compatible options fits items slots =
      (choiceIssues compatible options fits items slots).head? := by
  unfold firstChoiceIssue? choiceIssues
  split
  · rfl
  dsimp only
  rw [← List.head?_filterMap]
  cases h : rowIssues options fits (items.zipWith Prod.mk slots) with
  | nil =>
    unfold rowIssues at h
    rw [h]
    rw [firstPair_eq,pairs_eq compatible _ _ 0 List.drop_zero]
    rfl
  | cons =>
    unfold rowIssues at h
    rw [h]
    rfl

theorem firstChoiceIssue?_eq_none_iff [DecidableEq C] (items : List A) (slots : List C) :
    firstChoiceIssue? compatible options fits items slots = none ↔
      checkChoices compatible options fits items slots := by
  rw [firstChoiceIssue?_eq,List.head?_eq_none_iff,choiceIssues_eq_nil_iff]

end Gamelib.Assignment
