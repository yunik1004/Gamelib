/-! Prepare repeated queries when keys support equality. -/

namespace Gamelib

/-- A prepared lookup. Construct it once, then reuse `run` for each query. -/
structure Memoized (A B : Type) where
  run : A → B

variable {A B : Type}

/-- Pass the prepared lookup once for the entire batch. Return one result per
input, preserving order and duplicates. Each occurrence calls `run`. -/
@[noinline] def Memoized.runMany (m : Memoized A B) (keys : List A) : List B :=
  keys.map m.run

theorem Memoized.runMany_eq (m : Memoized A B) (keys : List A) :
    m.runMany keys = keys.map m.run := rfl

@[simp] theorem Memoized.getElem?_runMany (m : Memoized A B) (keys : List A) (i : Nat) :
    (m.runMany keys)[i]? = keys[i]?.map m.run := by
  rw [runMany, List.getElem?_map]

variable [DecidableEq A]

/-- Store one result per list entry. Lookup scans the list and falls back to
the original function for an unlisted input. Pass distinct inputs to avoid
repeating the computation during preparation. -/
def memoList (xs : List A) (f : A → B) : Memoized A B :=
  let table := xs.map fun x => (x,f x)
  ⟨fun x => match table.lookup x with
    | some value => value
    | none => f x⟩

theorem memoList_eq (xs : List A) (f : A → B) : (memoList xs f).run = f := by
  funext x
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases e : x = y
    · subst y; simp [memoList]
    · simpa [memoList,List.lookup_cons,show (x == y) = false by simp [e]] using ih

@[simp] theorem memoList_runMany (xs : List A) (f : A → B) (keys : List A) :
    (memoList xs f).runMany keys = keys.map f := by
  rw [Memoized.runMany_eq, memoList_eq]

end Gamelib
