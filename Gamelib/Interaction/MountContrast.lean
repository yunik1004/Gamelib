import Gamelib.Interaction.SRGB
import Gamelib.Presentation.Assembly.Paths

/-! Check a mounted asset's color against a solid background after inherited opacity. -/

namespace Gamelib.Assembly

variable {I S D : Type}

private def placement (level : Asset I D → Rat) (depth : Nat)
    (chain : List (Asset I D)) : Option (Asset I D × Rat) := do
  let opacity ← opacityProduct level chain
  let item ← chain[depth]?
  return (item,opacity)

private def comparePlacement (color : Asset I D → RGB) (scene : RGB) (minimum : Rat)
    (iterations : Nat) (item : Asset I D × Rat) :=
  SRGB.inkContrast (color item.1) scene item.2 minimum iterations

/-- Use the indexed placement's final color and all local opacity factors.
A missing placement or invalid local opacity returns none. -/
def Index.contrastAt (idx : Index I S D) (color : Asset I D → RGB) (level : Asset I D → Rat)
    (root : I) (path : List S) (scene : RGB) (minimum : Rat) (iterations : Nat := 24) :
    Option SRGB.Verdict :=
  ((idx.lineage root path).bind (placement level path.length)).map
    (comparePlacement color scene minimum iterations)

variable [DecidableEq I] [DecidableEq S] (a : Assembly I S D)

/-- Composite the selected asset over a solid background in linear light.
Use the first match at each slot. A missing path or invalid opacity returns none.
A threshold below one returns some invalid on an otherwise valid path. -/
def contrastAt (color : Asset I D → RGB) (level : Asset I D → Rat)
    (root : I) (path : List S) (scene : RGB) (minimum : Rat) (iterations : Nat := 24) :
    Option SRGB.Verdict :=
  ((a.lineage root path).bind (placement level path.length)).map
    (comparePlacement color scene minimum iterations)

@[simp] theorem index_contrastAt [Hashable I] [Hashable S]
    (color : Asset I D → RGB) (level : Asset I D → Rat)
    (root : I) (path : List S) (scene : RGB) (minimum : Rat) (iterations : Nat) :
    a.index.contrastAt color level root path scene minimum iterations =
      a.contrastAt color level root path scene minimum iterations := by
  simp [Index.contrastAt,contrastAt]

theorem contrastAt_iff (color : Asset I D → RGB) (level : Asset I D → Rat)
    (root : I) (path : List S) (scene : RGB) (minimum : Rat) (iterations : Nat)
    (verdict : SRGB.Verdict) :
    a.contrastAt color level root path scene minimum iterations = some verdict ↔
      ∃ opacity item, a.opacityAt level root path = some opacity ∧
        a.resolve root path = some item ∧
        SRGB.inkContrast (color item) scene opacity minimum iterations = verdict := by
  unfold contrastAt opacityAt
  cases found : a.lineage root path with
  | none => simp
  | some chain =>
    have last := (a.lineage_spec found).2 path.length (Nat.le_refl _)
    rw [List.take_length] at last
    simp [placement,comparePlacement,last,Option.bind_eq_some_iff]

/-- Higher precision preserves a definite verdict, including missing or invalid input. -/
theorem contrastAt_stable (color : Asset I D → RGB) (level : Asset I D → Rat)
    (root : I) (path : List S) (scene : RGB) (minimum : Rat) {m n : Nat} (le : m ≤ n)
    (decided : a.contrastAt color level root path scene minimum m ≠ some .uncertain) :
    a.contrastAt color level root path scene minimum n =
      a.contrastAt color level root path scene minimum m := by
  unfold contrastAt at *
  cases h : (a.lineage root path).bind (placement level path.length) with
  | none => rfl
  | some item =>
    rw [h] at decided
    simp only [Option.map_some,ne_eq,Option.some.injEq,comparePlacement] at decided ⊢
    exact SRGB.inkContrast_stable (color item.1) scene item.2 minimum le decided

end Gamelib.Assembly
