import Gamelib.Core.History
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
  obtain ⟨y,mem,_,stable⟩ := boundaryRepresentative (boundaries rows) x
    ⟨0,by simp [boundaries],Nat.zero_le _⟩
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
