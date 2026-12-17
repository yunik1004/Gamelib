import Gamelib.Verification.Cover.Basic
import Gamelib.Verification.Cover.Capacity
import Gamelib.Verification.Cover.Overload

namespace Gamelib.Cover
variable {C I : Type} [DecidableEq C]

variable (allowed : I → List (List C))

private def search (board : List C) : List I → List (List (List C))
  | [] => if board.isEmpty then [[]] else []
  | i::is =>
    if (reachableIssue allowed board (i::is) (fun _ => false)).isSome then [] else
    (allowed i).eraseDups.flatMap fun cells =>
      if cells.isEmpty then [] else
      match removeCells? board cells with
      | none => []
      | some left => (search left is).map (cells :: ·)

/-- Results follow item order. Every item occupies a nonempty allowed footprint. -/
def solve (board : List C) (items : List I) :=
  if board.Nodup ∧ overload? allowed board items = none then search allowed board items else []

private theorem search_iff (board : List C) (items : List I) (ps : List (List C)) :
    ps ∈ search allowed board items ↔ legal allowed items ps ∧ board.Perm ps.flatten := by
  induction items generalizing board ps with
  | nil => cases ps <;> cases board <;> simp [search,legal]
  | cons i is ih =>
    rw [search]
    split
    · rename_i bad
      refine iff_of_false (by simp) ?_
      rintro ⟨valid,perm⟩
      have ok := reachableIssue_none allowed board (i::is) ps (fun _ => false) [] valid
        (by simpa using perm) rfl
      simp [ok] at bad
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨p,hp,h⟩
      split at h
      · simp at h
      · rename_i ne
        split at h
        · simp at h
        · rename_i left eq
          obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp h
          obtain ⟨valid,perm⟩ := (ih left tail).mp ht
          exact ⟨⟨by simpa using ne,by simpa using hp,valid⟩,
            (removeCells_iff board p tail.flatten).mp ⟨left,eq,perm⟩⟩
    · cases ps with
      | nil => simp [legal]
      | cons p tail =>
        rintro ⟨⟨ne,hp,valid⟩,perm⟩
        obtain ⟨left,eq,h⟩ := (removeCells_iff board p tail.flatten).mpr perm
        refine ⟨p,by simpa using hp,?_⟩
        simp [ne,eq,ih,valid,h]

theorem solve_iff (board : List C) (items : List I) (ps : List (List C)) :
    ps ∈ solve allowed board items ↔ legal allowed items ps ∧ exactFit board ps = true := by
  by_cases h : overload? allowed board items = none
  · by_cases nd : board.Nodup <;> simp [solve,h,nd,search_iff,exactFit]
  · refine iff_of_false (by simp [solve,h]) ?_
    rintro ⟨valid,fit⟩
    have perm := (of_decide_eq_true fit : board.Nodup ∧ board.Perm ps.flatten).2
    exact h (no_overload allowed board items ps [] valid (by simpa using perm))

/-- A proposed layout occurs in the exact cover search precisely when
validation accepts it with no cells left over. -/
theorem mem_solve_iff_validate (board : List C) (items : List I) (ps : List (List C)) :
    ps ∈ solve allowed board items ↔
      (validate? allowed board items ps (fun _ => false)).isSome := by
  rw [solve_iff,exactFit_iff,validate_iff]
  simp only [Bool.false_eq_true,not_false_eq_true,true_implies]
  constructor
  · rintro ⟨valid,nd,unique,h⟩
    exact ⟨nd,valid,unique,fun c m => (h c).mpr m,fun c m => (h c).mp m⟩
  · rintro ⟨nd,valid,unique,sub,cover⟩
    exact ⟨valid,nd,unique,fun c => ⟨cover c,fun m => sub m⟩⟩

variable (spare : C → Bool)

private def packFrom (board : List C) : List I → Option (Packing C)
  | [] => if board.all spare then some ⟨[],board⟩ else none
  | i :: rest =>
    if (reachableIssue allowed board (i :: rest) spare).isSome then none else
    (allowed i).eraseDups.findSome? fun cells => do
      if cells.isEmpty then none else
        let left ← removeCells? board cells
        let tail ← packFrom left rest
        return ⟨cells :: tail.footprints,tail.free⟩

/-- Stop after the first packing. Only cells accepted by `spare` may remain empty. -/
def pack? (board : List C) (items : List I) (spare : C → Bool := fun _ => true) :=
  if board.Nodup ∧ overload? allowed board items = none then packFrom allowed spare board items else none

private theorem packFrom_spec (board : List C) (items : List I) :
    let ok := fun r : Packing C => legal allowed items r.footprints ∧
      board.Perm (r.footprints.flatten ++ r.free) ∧ r.free.all spare
    match packFrom allowed spare board items with
    | some r => ok r
    | none => ∀ r, ¬ ok r := by
  induction items generalizing board with
  | nil =>
    rw [packFrom]
    by_cases no : board.all spare
    · rw [ite_eq_left no]
      exact ⟨trivial,by simp,no⟩
    · rw [ite_eq_right no]
      dsimp only
      rintro ⟨ps,free⟩ ⟨valid,perm,yes⟩
      cases ps with
      | cons => contradiction
      | nil =>
        have eq : board.Perm free := by simpa using perm
        exact no (eq.all_eq.trans yes)
  | cons i rest ih =>
    rw [packFrom]
    dsimp only
    by_cases bad : (reachableIssue allowed board (i :: rest) spare).isSome
    · rw [ite_eq_left bad]
      rintro r ⟨valid,perm,yes⟩
      have ok := reachableIssue_none allowed board (i :: rest) r.footprints spare r.free valid perm yes
      simp [ok] at bad
    rw [ite_eq_right bad]
    generalize h : List.findSome? _ _ = result
    cases result with
    | some r =>
      obtain ⟨before,cells,after,order,hit,_⟩ := List.findSome?_eq_some_iff.mp h
      have mem : cells ∈ allowed i := by
        have m : cells ∈ (allowed i).eraseDups := by rw [order]; simp
        simpa using m
      by_cases empty : cells.isEmpty
      · simp [empty] at hit
      cases removed : removeCells? board cells with
      | none => simp [empty,removed] at hit
      | some left =>
        specialize ih left
        cases tail : packFrom allowed spare left rest with
        | none => simp [empty,removed,tail] at hit
        | some out =>
          simp [empty,removed,tail] at hit
          subst r
          rw [tail] at ih
          obtain ⟨valid,perm,yes⟩ := ih
          refine ⟨⟨by simpa using empty,mem,valid⟩,?_,yes⟩
          simp only [List.flatten_cons,List.append_assoc]
          exact (removeCells_iff _ _ _).mp ⟨left,removed,perm⟩
    | none =>
      rintro ⟨ps,free⟩ ⟨valid,perm,yes⟩
      cases ps with
      | nil => contradiction
      | cons cells ps =>
        obtain ⟨ne,mem,valid⟩ := valid
        simp only [List.flatten_cons,List.append_assoc] at perm
        obtain ⟨left,removed,leftover⟩ := (removeCells_iff _ _ _).mpr perm
        have miss := List.findSome?_eq_none_iff.mp h cells (by simpa using mem)
        specialize ih left
        cases tail : packFrom allowed spare left rest with
        | some out => simp [ne,removed,tail] at miss
        | none =>
          rw [tail] at ih
          exact ih ⟨ps,free⟩ ⟨valid,leftover,yes⟩

theorem pack_spec (board : List C) (items : List I) :
    match pack? allowed board items spare with
    | some r => Fits allowed spare board items r
    | none => ∀ r, ¬ Fits allowed spare board items r := by
  unfold pack?
  by_cases nd : board.Nodup ∧ overload? allowed board items = none
  · rw [ite_eq_left nd]
    have spec := packFrom_spec allowed spare board items
    cases h : packFrom allowed spare board items <;> rw [h] at spec <;>
      simpa only [Fits,nd.1,true_and] using spec
  · rw [ite_eq_right nd]
    exact fun r h => nd ⟨h.1,no_overload allowed board items r.footprints r.free h.2.1 h.2.2.1⟩

/-- Search succeeds exactly when some proposed layout passes direct validation. -/
theorem pack_iff_validate (board : List C) (items : List I) :
    (pack? allowed board items spare).isSome ↔
      ∃ ps, (validate? allowed board items ps spare).isSome := by
  have spec := pack_spec allowed spare board items
  constructor
  · intro yes
    obtain ⟨r,hit⟩ := Option.isSome_iff_exists.mp yes
    rw [hit] at spec
    have ok : Fits allowed spare board items r := spec
    exact ⟨r.footprints,(validate_iff allowed spare board items _).mpr
      (Fits.conditions allowed spare ok)⟩
  · rintro ⟨ps,yes⟩
    obtain ⟨r,hit⟩ := Option.isSome_iff_exists.mp yes
    have ok := ((validate_eq_some_iff allowed spare board items ps r).mp hit).1
    cases found : pack? allowed board items spare with
    | some => rfl
    | none => rw [found] at spec; exact (spec r ok).elim

/-- Existence depends only on legal footprints, disjointness, board membership
and coverage of every cell that cannot be left empty. -/
theorem pack_iff (board : List C) (items : List I) :
    (pack? allowed board items spare).isSome ↔ board.Nodup ∧
      ∃ ps, legal allowed items ps ∧ ps.flatten.Nodup ∧ ps.flatten ⊆ board ∧
        ∀ c ∈ board, ¬ spare c → c ∈ ps.flatten := by
  simp only [pack_iff_validate,validate_iff,exists_and_left]

omit [DecidableEq C] in
private theorem restrictLegal {xs ys : List I} {ps : List (List C)}
    (sub : xs.Sublist ys) (ok : legal allowed ys ps) :
    ∃ qs, legal allowed xs qs ∧ qs.flatten.Sublist ps.flatten := by
  induction sub generalizing ps with
  | slnil => exact ⟨[],trivial,List.nil_sublist _⟩
  | cons i _ ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨qs,h,s⟩ := ih ok.2.2
      exact ⟨qs,h,s.trans (List.sublist_append_right _ _)⟩
  | cons_cons i _ ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨qs,h,s⟩ := ih ok.2.2
      exact ⟨p::qs,⟨ok.1,ok.2.1,h⟩,s.append_left p⟩

/-- Removing items preserves packability when every cell may stay empty. -/
theorem pack_sublist {board : List C} {xs ys : List I} (sub : xs.Sublist ys)
    (ok : (pack? allowed board ys).isSome) : (pack? allowed board xs).isSome := by
  obtain ⟨nd,ps,h,unique,inside,_⟩ := (pack_iff allowed _ _ _).mp ok
  obtain ⟨qs,legalQs,s⟩ := restrictLegal allowed sub h
  exact (pack_iff allowed _ _ _).mpr
    ⟨nd,qs,legalQs,unique.sublist s,s.subset.trans inside,by simp⟩

/-- Relaxing occupancy requirements on the board preserves feasibility. -/
theorem pack_relax {board : List C} {items : List I} {before after : C → Bool}
    (relax : ∀ c ∈ board, before c → after c)
    (ok : (pack? allowed board items before).isSome) :
    (pack? allowed board items after).isSome := by
  obtain ⟨nd,ps,h,unique,inside,covered⟩ := (pack_iff allowed _ _ _).mp ok
  exact (pack_iff allowed _ _ _).mpr ⟨nd,ps,h,unique,inside,
    fun c mem req => covered c mem (fun free => req (relax c mem free))⟩

end Gamelib.Cover
