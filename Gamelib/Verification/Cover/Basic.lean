namespace Gamelib.Cover
variable {C I : Type} [DecidableEq C]

/-- Each footprint lists occupied cells in the caller's coordinate space. -/
def exactFit (board : List C) (placements : List (List C)) : Bool :=
  decide (board.Nodup ∧ board.Perm placements.flatten)

theorem exactFit_iff (board : List C) (ps : List (List C)) :
    exactFit board ps = true ↔ board.Nodup ∧ ps.flatten.Nodup ∧
      ∀ c, c ∈ board ↔ c ∈ ps.flatten := by
  simp only [exactFit,decide_eq_true_eq]
  constructor
  · rintro ⟨nd,h⟩
    exact ⟨nd,h.nodup nd,fun _ => h.mem_iff⟩
  · rintro ⟨nd,nd',h⟩
    exact ⟨nd,(List.perm_ext_iff_of_nodup nd nd').mpr h⟩

/-- Remove each listed occurrence once. Fail if any occurrence is missing. -/
def removeCells? (board : List C) : List C → Option (List C)
  | [] => some board
  | c::cs => if c ∈ board then removeCells? (board.erase c) cs else none

theorem removeCells_iff (board cells rest : List C) :
    (∃ left, removeCells? board cells = some left ∧ left.Perm rest) ↔ board.Perm (cells ++ rest) := by
  induction cells generalizing board with
  | nil => simp [removeCells?]
  | cons c cs ih =>
    simp only [removeCells?,List.cons_append]
    split
    · rename_i h
      rw [ih,← List.perm_cons c]
      exact ⟨(List.perm_cons_erase h).trans, (List.perm_cons_erase h).symm.trans⟩
    · rename_i h
      exact iff_of_false (by simp) (fun hp => h (hp.mem_iff.mpr (by simp)))

variable (allowed : I → List (List C))

/-- Each item takes one nonempty footprint from its own list. Footprint equality
includes cell order. This check ignores the board and other items. -/
def legal : List I → List (List C) → Prop
  | [],[] => True
  | i::is,p::ps => p ≠ [] ∧ p ∈ allowed i ∧ legal is ps
  | _,_ => False

/-- Footprints follow item order. Free cells are the unused part of the board. -/
structure Packing (C : Type) where
  footprints : List (List C)
  free : List C
  deriving Repr, DecidableEq

variable (spare : C → Bool)

/-- A valid packing partitions a duplicate-free board into allowed footprints
and optional free cells. The order of the free cells does not affect validity. -/
def Fits (board : List C) (items : List I) (r : Packing C) : Prop :=
  board.Nodup ∧ legal allowed items r.footprints ∧
    board.Perm (r.footprints.flatten ++ r.free) ∧ r.free.all spare

omit [DecidableEq C] in
theorem Fits.free_iff {board : List C} {items : List I} {r : Packing C}
    (ok : Fits allowed spare board items r) (c : C) :
    c ∈ r.free ↔ c ∈ board ∧ c ∉ r.footprints.flatten := by
  have nd := List.nodup_append.mp (ok.2.2.1.nodup ok.1)
  rw [ok.2.2.1.mem_iff,List.mem_append]
  exact ⟨fun m => ⟨.inr m,fun used => nd.2.2 c used c m rfl⟩,
    fun h => h.1.resolve_left h.2⟩

omit [DecidableEq C] in
theorem Fits.conditions {board : List C} {items : List I} {r : Packing C}
    (ok : Fits allowed spare board items r) :
    board.Nodup ∧ legal allowed items r.footprints ∧ r.footprints.flatten.Nodup ∧
      r.footprints.flatten ⊆ board ∧ ∀ c ∈ board, ¬ spare c → c ∈ r.footprints.flatten := by
  have perm := ok.2.2.1
  refine ⟨ok.1,ok.2.1,(List.nodup_append.mp (perm.nodup ok.1)).1,
    fun _ m => perm.mem_iff.mpr (List.mem_append_left _ m),?_⟩
  intro c mem required
  exact Classical.byContradiction fun miss => required
    (List.all_eq_true.mp ok.2.2.2 c ((Fits.free_iff allowed spare ok c).mpr ⟨mem,miss⟩))

instance instDecidableLegal : (items : List I) → (ps : List (List C)) →
    Decidable (legal allowed items ps)
  | [], [] => isTrue trivial
  | [], _ :: _ | _ :: _, [] => isFalse id
  | i :: items, p :: ps =>
    let _ := instDecidableLegal items ps
    inferInstanceAs (Decidable (p ≠ [] ∧ p ∈ allowed i ∧ legal allowed items ps))

instance instDecidableFits (board : List C) (items : List I) (r : Packing C) :
    Decidable (Fits allowed spare board items r) := by
  unfold Fits
  infer_instance

/-- Check one proposed footprint per item without searching alternatives.
On success, return the original footprints and unused cells in board order. -/
def validate? (board : List C) (items : List I) (ps : List (List C))
    (spare : C → Bool := fun _ => true) : Option (Packing C) :=
  let used := ps.flatten
  let r : Packing C := ⟨ps,board.filter fun c => !used.contains c⟩
  if Fits allowed spare board items r then some r else none

theorem validate_eq_some_iff (board : List C) (items : List I) (ps : List (List C)) (r : Packing C) :
    validate? allowed board items ps spare = some r ↔
      Fits allowed spare board items r ∧ r.footprints = ps ∧
        r.free = board.filter fun c => !ps.flatten.contains c := by
  constructor
  · intro hit
    unfold validate? at hit
    dsimp only at hit
    split at hit
    · cases hit
      exact ⟨by assumption,rfl,rfl⟩
    · contradiction
  · cases r
    dsimp only
    rintro ⟨ok,rfl,rfl⟩
    exact ite_eq_left ok

theorem validate_iff (board : List C) (items : List I) (ps : List (List C)) :
    (validate? allowed board items ps spare).isSome ↔
      board.Nodup ∧ legal allowed items ps ∧ ps.flatten.Nodup ∧ ps.flatten ⊆ board ∧
        ∀ c ∈ board, ¬ spare c → c ∈ ps.flatten := by
  constructor
  · intro yes
    obtain ⟨r,hit⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨ok,rfl,_⟩ := (validate_eq_some_iff allowed spare board items ps r).mp hit
    exact Fits.conditions allowed spare ok
  · rintro ⟨nd,legalPs,unique,sub,required⟩
    let free := board.filter fun c => !ps.flatten.contains c
    have free_iff (c) : c ∈ free ↔ c ∈ board ∧ c ∉ ps.flatten := by simp [free]
    have both : (ps.flatten ++ free).Nodup := by
      refine List.nodup_append.mpr ⟨unique,nd.filter _,?_⟩
      rintro c used _ m rfl
      exact ((free_iff _).mp m).2 used
    have perm : board.Perm (ps.flatten ++ free) := by
      apply (List.perm_ext_iff_of_nodup nd both).mpr
      intro c
      rw [List.mem_append,free_iff]
      have : c ∈ ps.flatten → c ∈ board := fun m => sub m
      grind
    have all : free.all spare := by
      apply List.all_eq_true.mpr
      intro c m
      obtain ⟨mem,unused⟩ := (free_iff _).mp m
      exact Classical.byContradiction fun bad => unused (required c mem bad)
    exact Option.isSome_iff_exists.mpr ⟨⟨ps,free⟩,
      (validate_eq_some_iff allowed spare board items ps _).mpr ⟨⟨nd,legalPs,perm,all⟩,rfl,rfl⟩⟩

end Gamelib.Cover
