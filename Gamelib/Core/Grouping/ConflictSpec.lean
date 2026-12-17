/-! Shared list specification for ordered and hash-based conflict searches. -/

namespace Gamelib.KeyConflicts

variable {K A V : Type} [BEq K] [DecidableEq V] (key : A → K) (value : A → V)

/-- Compare a row with the earliest occurrence of its key in the input. -/
def compareFirst (all : List A) (x : A) :=
  match all.find? (fun a => key a == key x) with
  | some y => if value y = value x then none else some (y,x)
  | none => none

variable [LawfulBEq K]

theorem first_some {xs : List A} {x y : A}
    (hit : xs.findSome? (compareFirst key value xs) = some (x,y)) :
    x ∈ xs ∧ y ∈ xs ∧ key x = key y ∧ value x ≠ value y := by
  obtain ⟨before,a,after,rows,bad,_⟩ := List.findSome?_eq_some_iff.mp hit
  unfold compareFirst at bad
  split at bad
  · rename_i b first
    split at bad
    · cases bad
    cases bad
    exact ⟨List.mem_of_find?_eq_some first,by simp [rows],
      by simpa using List.find?_some first,by assumption⟩
  · cases bad

theorem first_none (xs : List A) :
    xs.findSome? (compareFirst key value xs) = none ↔
      ∀ x ∈ xs, ∀ y ∈ xs, key x = key y → value x = value y := by
  constructor
  · intro clear
    rw [List.findSome?_eq_none_iff] at clear
    have agree (x : A) (mem : x ∈ xs) :
        ∃ a, xs.find? (fun b => key b == key x) = some a ∧ value a = value x := by
      have check := clear x mem
      obtain ⟨a,hit⟩ := Option.isSome_iff_exists.mp
        (List.find?_isSome.mpr ⟨x,mem,by simp⟩ : (xs.find? (fun b => key b == key x)).isSome)
      exact ⟨a,hit,by simpa [compareFirst,hit] using check⟩
    intro x hx y hy same
    obtain ⟨a,left,l⟩ := agree x hx
    obtain ⟨b,right,r⟩ := agree y hy
    rw [same,right] at left
    cases left
    exact l.symm.trans r
  · intro consistent
    cases h : xs.findSome? (compareFirst key value xs) with
    | none => rfl
    | some pair =>
      obtain ⟨x,y⟩ := pair
      obtain ⟨hx,hy,same,bad⟩ := first_some key value h
      exact (bad (consistent x hx y hy same)).elim

/-- The prefix before `y` agrees on every key. Its first row with the key of
`y` is `x`, whose value differs from that of `y`. -/
def First (xs : List A) (x y : A) : Prop :=
  ∃ before after, xs = before ++ y :: after ∧
    (∀ a ∈ before, ∀ b ∈ before, key a = key b → value a = value b) ∧
    before.find? (fun a => key a == key y) = some x ∧ value x ≠ value y

private theorem prefix_clear (before rest : List A) :
    (∀ a ∈ before, compareFirst key value (before ++ rest) a = none) ↔
      ∀ a ∈ before, ∀ b ∈ before, key a = key b → value a = value b := by
  rw [← first_none key value before,List.findSome?_eq_none_iff]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro mem
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨a,mem,by simp⟩ : (before.find? (fun b => key b == key a)).isSome)
  simp [compareFirst,List.find?_append,hit]

theorem first_some_iff (xs : List A) (x y : A) :
    xs.findSome? (compareFirst key value xs) = some (x,y) ↔ First key value xs x y := by
  rw [List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨before,a,after,rfl,bad,prior⟩
    rw [compareFirst,List.find?_append] at bad
    cases hit : before.find? (fun b => key b == key a) with
    | none => simp [hit] at bad
    | some b =>
      by_cases eq : value b = value a
      · simp [hit,eq] at bad
      simp [hit,eq] at bad
      obtain ⟨rfl,rfl⟩ := bad
      exact ⟨before,after,rfl,(prefix_clear key value ..).mp prior,hit,eq⟩
  · rintro ⟨before,after,rfl,prior,hit,bad⟩
    exact ⟨before,y,after,rfl,by simp [compareFirst,List.find?_append,hit,bad],
      (prefix_clear key value ..).mpr prior⟩

variable {key value}

omit [DecidableEq V] [LawfulBEq K] in
/-- Appending rows preserves the first disagreement. -/
theorem First.append {xs : List A} {x y : A} (h : First key value xs x y) (rest : List A) :
    First key value (xs ++ rest) x y := by
  obtain ⟨before,after,rfl,prior,hit,bad⟩ := h
  exact ⟨before,after ++ rest,by simp,prior,hit,bad⟩

end Gamelib.KeyConflicts
