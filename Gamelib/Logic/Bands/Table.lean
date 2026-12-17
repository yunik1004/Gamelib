import Gamelib.Logic.Bands.Basic
import Gamelib.Core.History
import Gamelib.Logic.Decision

/-! Check a decision table at the boundaries where membership can change. -/

namespace Gamelib.Band
variable {O : Type} (rows : List (Band O))

def table : Decision Nat O :=
  rows.map fun r => onValue r.label r.accepts r.output

/-- Membership can change only at a lower bound or an exclusive stop. -/
def boundaries : List Nat :=
  (0 :: rows.flatMap (fun r => r.first :: r.stop.toList)).eraseDups

def audit : Decision.Audit Nat := (table rows).audit (boundaries rows)

def partitioned : Bool :=
  (boundaries rows).all fun n => ((table rows).labels n).length == 1

private theorem accepts_stable (r : Band O) (mem : r ∈ rows) (x y : Nat)
    (stable : ∀ n ∈ boundaries rows, n ≤ x ↔ n ≤ y) :
    r.accepts x = r.accepts y := by
  have start := stable r.first (by
    apply List.mem_eraseDups.mpr
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,mem,by simp⟩))
  cases h : r.stop with
  | none => simp [accepts,h,start]
  | some n =>
    have stop := stable n (by
      apply List.mem_eraseDups.mpr
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,mem,by simp [h]⟩))
    simp [accepts,h,start,stop]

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
  exact accepts_stable rows b hb x y stable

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

theorem run_mapOutput {A : Type} (f : O → A) (n : Nat) :
    (table (rows.map (mapOutput f))).run n = ((table rows).run n).map f := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [table,List.map_cons] at ih ⊢
    cases h : r.accepts n with
    | true =>
      rw [Decision.first _ _ _ h,Decision.first _ _ _ h]
      rfl
    | false =>
      rw [Decision.skip _ _ _ h,Decision.skip _ _ _ h]
      exact ih

theorem run_stable (x y : Nat)
    (stable : ∀ n ∈ boundaries rows, n ≤ x ↔ n ≤ y) :
    (table rows).run x = (table rows).run y := by
  have same : ∀ r ∈ rows, r.accepts x = r.accepts y :=
    fun r mem => accepts_stable rows r mem x y stable
  clear stable
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp same
    simp only [table,List.map_cons] at ih ⊢
    cases h : r.accepts y with
    | true =>
      rw [Decision.first _ _ _ (head.trans h),Decision.first _ _ _ h]
      rfl
    | false =>
      rw [Decision.skip _ _ _ (head.trans h),Decision.skip _ _ _ h]
      exact ih tail

end Gamelib.Band
