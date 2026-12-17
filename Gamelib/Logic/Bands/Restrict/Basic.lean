import Gamelib.Core.Grouping.Hashed
import Gamelib.Logic.Bands.Fitting
import Gamelib.Core.Memo

/-! Intersect each candidate range with the required ranges for its key. -/

namespace Gamelib.Band

variable {K R O : Type} [DecidableEq K] [Hashable K] (required : List (K × Band R))

private def unrestricted : Band Unit := ⟨"",0,none,()⟩

/-- Cache the intersection of the required rows for each key. Applying the
lookup preserves the candidate's key, label and output. Keys absent from
the requirements keep their original range. A conflict gives an empty range. -/
@[noinline] def restrictBy : Memoized (K × Band O) (K × Band O) :=
  let groups := groupValuesByKey Prod.fst Prod.snd required
  let table := groups.map fun _ rows => rows.foldl intersect unrestricted
  ⟨fun p => (p.1,p.2.intersect (table.getD p.1 unrestricted))⟩

@[simp] theorem restrictBy_key (p : K × Band O) : ((restrictBy required).run p).1 = p.1 := rfl

@[simp] theorem restrictBy_output (p : K × Band O) :
    ((restrictBy required).run p).2.output = p.2.output := rfl

theorem restrictBy_accepts (p : K × Band O) (n : Nat) :
    ((restrictBy required).run p).2.accepts n ↔
      p.2.accepts n ∧ ∀ r, (p.1,r) ∈ required → r.accepts n := by
  have lookup : (groupValuesByKey Prod.fst Prod.snd required).getD p.1 [] =
      atKey required p.1 := groupValuesByKey_snd required p.1
  simp only [restrictBy,intersect_accepts,← mem_atKey,← lookup,
    Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_map]
  cases (groupValuesByKey Prod.fst Prod.snd required)[p.1]? <;>
    simp [fold_accepts,show unrestricted.accepts n by simp [unrestricted,accepts]]

end Gamelib.Band
