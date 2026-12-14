import Gamelib.Logic.Decision

namespace Gamelib

/-- A natural-number range includes its lower bound. A missing stop means no upper bound. -/
structure Band (Output : Type) where
  label : String
  first : Nat
  stop : Option Nat
  output : Output

namespace Band
variable {O : Type} (rows : List (Band O))

def accepts (row : Band O) (n : Nat) : Bool :=
  row.first ≤ n && !(row.stop.any (· ≤ n))

def table : Decision Nat O :=
  rows.map fun r => onValue r.label r.accepts r.output

/-- Membership can change only at a lower bound or an exclusive stop. -/
def boundaries : List Nat :=
  (0 :: rows.flatMap (fun r => r.first :: r.stop.toList)).eraseDups

def audit : Decision.Audit Nat := (table rows).audit (boundaries rows)

def partitioned : Bool :=
  (boundaries rows).all fun n => ((table rows).labels n).length == 1

theorem representative (x : Nat) : ∃ y ∈ boundaries rows,
    (table rows).labels x = (table rows).labels y := by
  let prior := (boundaries rows).filter (· ≤ x)
  have zero : 0 ∈ prior := by simp [prior, boundaries]
  have nonempty := List.ne_nil_of_mem zero
  let y := prior.max nonempty
  have hy : y ∈ prior := List.max_mem nonempty
  obtain ⟨mem, le⟩ := List.mem_filter.mp hy
  have yx : y ≤ x := of_decide_eq_true le
  have stable (n : Nat) (hn : n ∈ boundaries rows) : n ≤ x ↔ n ≤ y := by
    constructor
    · intro nx
      have hp : n ∈ prior := List.mem_filter.mpr ⟨hn,decide_eq_true nx⟩
      exact List.le_max_of_mem hp
    · omega
  refine ⟨y,mem,?_⟩
  unfold Decision.labels
  congr 1
  apply List.filter_congr
  intro r hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
  have start := stable b.first (by
    apply List.mem_eraseDups.mpr
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b,hb,by simp⟩))
  cases h : b.stop with
  | none => simp [onValue, accepts, h, start]
  | some n =>
    have stop := stable n (by
      apply List.mem_eraseDups.mpr
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨b,hb,by simp [h]⟩))
    simp [onValue, accepts, h, start, stop]

/-- A finite check certifies exact coverage of every natural number, including the unbounded tail. -/
theorem partitioned_iff : partitioned rows = true ↔
    ∀ x, ((table rows).labels x).length = 1 := by
  simp only [partitioned, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h x
    obtain ⟨y,hy,eq⟩ := representative rows x
    rw [eq]
    exact h y hy
  · exact fun h n _ => h n

def resolve (proof : partitioned rows = true) : Nat → O :=
  (table rows).resolve ((partitioned_iff rows).mp proof)

end Band
end Gamelib
