import Gamelib.Core.Foundation.Sum
import Gamelib.Space.Rect

namespace Gamelib

inductive StackAxis where
  | horizontal
  | vertical
  deriving Repr, DecidableEq

/-- Lay out rows from the top or columns from the left. -/
structure StackLayout where
  axis : StackAxis := .vertical
  gap : Nat := 0
  deriving Repr, DecidableEq

namespace StackLayout

variable (s : StackLayout)

def start (r : Rect) := match s.axis with
  | .horizontal => r.x
  | .vertical => r.y

def extent (r : Rect) := match s.axis with
  | .horizontal => r.width
  | .vertical => r.height

def breadth (r : Rect) := match s.axis with
  | .horizontal => r.height
  | .vertical => r.width

/-- Count the gaps between items, with no trailing gap. -/
def required (sizes : List Nat) := sizes.sum + s.gap * (sizes.length - 1)

private def requiredTR (sizes : List Nat) := sumBy id sizes + s.gap * (sizes.length - 1)

@[csimp] private theorem required_eq : required = requiredTR := by
  funext layout sizes
  simp [required,requiredTR]

/-- Allow spare space before, between or after items and arbitrary cross-axis alignment. -/
def Valid (r : Rect) (sizes : List Nat) (frames : List Rect) : Prop :=
  frames.map s.extent = sizes ∧ (∀ b ∈ frames, r.fits b) ∧
    frames.Pairwise fun a b => s.start a + s.extent a + s.gap ≤ s.start b

private def strip (r : Rect) (pos n : Nat) : Rect := match s.axis with
  | .horizontal => ⟨pos,r.y,n,r.height⟩
  | .vertical => ⟨r.x,pos,r.width,n⟩

private def pack (r : Rect) (pos : Nat) (sizes : List Nat) :=
  List.zipWith (s.strip r) (sizes.scanl (fun x n => x + n + s.gap) pos) sizes

/-- Fill the cross axis. Reject the whole list if an item is empty or space runs out. -/
def place (r : Rect) (sizes : List Nat) : Option (List Rect) :=
  if (sizes = [] ∨ 0 < s.breadth r) ∧ 0 ∉ sizes ∧ s.required sizes ≤ s.extent r then
    some (s.pack r (s.start r) sizes)
  else none

private theorem required_cons (n : Nat) (ns : List Nat) :
    s.required (n :: ns) = n + (if ns = [] then 0 else s.gap) + s.required ns := by
  cases ns <;> simp [required,Nat.mul_succ] <;> omega

private theorem pack_valid (r : Rect) (pos : Nat) (ns : List Nat)
    (wide : ns = [] ∨ 0 < s.breadth r) (positive : 0 ∉ ns)
    (lo : s.start r ≤ pos)
    (hi : ns = [] ∨ pos + s.required ns ≤ s.start r + s.extent r) :
    s.Valid r ns (s.pack r pos ns) ∧ ∀ b ∈ s.pack r pos ns, pos ≤ s.start b := by
  induction ns generalizing pos with
  | nil => simp [pack,Valid]
  | cons n ns ih =>
    have width := wide.resolve_left (by simp)
    simp only [List.mem_cons,not_or] at positive
    rw [required_cons] at hi
    have bound := hi.resolve_left (by simp)
    have tail : ns = [] ∨ pos + n + s.gap + s.required ns ≤ s.start r + s.extent r := by
      by_cases e : ns = []
      · exact Or.inl e
      · simp [e] at bound
        exact Or.inr (by omega)
    obtain ⟨⟨sizes,fits,order⟩,after⟩ :=
      ih (pos+n+s.gap) (Or.inr width) positive.2 (by omega) tail
    have base : s.start (s.strip r pos n) = pos := by cases e : s.axis <;> simp [start,strip,e]
    have size : s.extent (s.strip r pos n) = n := by cases e : s.axis <;> simp [extent,strip,e]
    have ok : r.fits (s.strip r pos n) := by
      cases e : s.axis <;> simp [strip,Rect.fits,start,extent,breadth,e] at width lo bound ⊢ <;> omega
    have step : s.pack r pos (n :: ns) = s.strip r pos n :: s.pack r (pos+n+s.gap) ns := by
      simp [pack,List.scanl_cons]
    rw [step]
    simp only [Valid,List.map_cons,size,sizes,List.forall_mem_cons,List.pairwise_cons,base]
    exact ⟨⟨trivial,⟨ok,fits⟩,after,order⟩,Nat.le_refl _,fun b m => Nat.le_trans (by omega) (after b m)⟩

theorem place_valid {r : Rect} {ns : List Nat} {bs : List Rect}
    (h : s.place r ns = some bs) : s.Valid r ns bs := by
  unfold place at h
  split at h
  · rename_i ok
    cases h
    exact (s.pack_valid r (s.start r) ns ok.1 ok.2.1 (Nat.le_refl _)
      (Or.inr (Nat.add_le_add_left ok.2.2 _))).1
  · contradiction

private theorem bounds {r b : Rect} (fit : r.fits b) :
    0 < s.breadth r ∧ 0 < s.extent b ∧ s.start r ≤ s.start b ∧
      s.start b + s.extent b ≤ s.start r + s.extent r := by
  cases e : s.axis <;> simp [Rect.fits,start,extent,breadth,e] at fit ⊢ <;> omega

private theorem needed (r : Rect) (bs : List Rect)
    (fits : ∀ b ∈ bs, r.fits b)
    (order : bs.Pairwise fun a b => s.start a + s.extent a + s.gap ≤ s.start b)
    (pos : Nat) (lo : ∀ b ∈ bs, pos ≤ s.start b) :
    bs = [] ∨ pos + s.required (bs.map s.extent) ≤ s.start r + s.extent r := by
  induction bs generalizing pos with
  | nil => exact Or.inl rfl
  | cons a bs ih =>
    have head := (s.bounds (fits a (by simp))).2.2.2
    have first := lo a (by simp)
    obtain ⟨later,ord⟩ := List.pairwise_cons.mp order
    have tail := ih (fun b m => fits b (List.mem_cons_of_mem _ m)) ord _ later
    right
    rw [List.map_cons,required_cons]
    by_cases e : bs = []
    · simp [e,required] at *
      omega
    · simp [e] at tail ⊢
      omega

/-- Failure rules out even layouts that leave extra gaps or use narrower strips. -/
theorem place_iff (r : Rect) (ns : List Nat) :
    (s.place r ns).isSome ↔ ∃ bs, s.Valid r ns bs := by
  constructor
  · intro ok
    obtain ⟨bs,h⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨bs,s.place_valid h⟩
  · rintro ⟨bs,rfl,fits,order⟩
    have req := s.needed r bs fits order (s.start r) (fun b m => (s.bounds (fits b m)).2.2.1)
    have positive : 0 ∉ bs.map s.extent := by
      intro mem
      obtain ⟨b,m,eq⟩ := List.mem_map.mp mem
      have := (s.bounds (fits b m)).2.1
      omega
    unfold place
    rw [ite_eq_left]
    · rfl
    refine ⟨?_,positive,?_⟩
    · cases bs with
      | nil => exact Or.inl rfl
      | cons b bs => exact Or.inr (s.bounds (fits b (by simp))).1
    · rcases req with eq | bound
      · simp [eq,required]
      · omega

theorem disjoint {r : Rect} {ns : List Nat} {bs : List Rect}
    (h : s.Valid r ns bs) : bs.Pairwise fun a b => ¬a.overlaps b := by
  apply h.2.2.imp
  intro a b sep
  cases e : s.axis <;> simp [start,extent,Rect.overlaps,e] at sep ⊢ <;> omega

/-- Shrink the requested gap only as far as necessary. Keep it for zero or one item. -/
def fitGap (r : Rect) (ns : List Nat) : Option Nat :=
  if (ns = [] ∨ 0 < s.breadth r) ∧ 0 ∉ ns ∧ ns.sum ≤ s.extent r then
    let count := ns.length - 1
    some (if count = 0 then s.gap else min s.gap ((s.extent r - ns.sum) / count))
  else none

private def fitGapTR (r : Rect) (ns : List Nat) : Option Nat :=
  let total := sumBy id ns
  if (ns = [] ∨ 0 < s.breadth r) ∧ 0 ∉ ns ∧ total ≤ s.extent r then
    let count := ns.length - 1
    some (if count = 0 then s.gap else min s.gap ((s.extent r - total) / count))
  else none

@[csimp] private theorem fitGap_eq : fitGap = fitGapTR := by
  funext layout r ns
  simp [fitGap,fitGapTR]

/-- Every gap up to the result is feasible. Larger gaps exceed the request or run out of space. -/
theorem fitGap_iff (r : Rect) (ns : List Nat) (g : Nat) :
    (∃ best, s.fitGap r ns = some best ∧ g ≤ best) ↔
      g ≤ s.gap ∧ ∃ bs, ({s with gap := g}).Valid r ns bs := by
  rw [← place_iff]
  have eq : (StackLayout.mk s.axis g).extent r = s.extent r := rfl
  have wide : (StackLayout.mk s.axis g).breadth r = s.breadth r := rfl
  simp only [fitGap,place,required,eq,wide]
  by_cases zero : ns.length - 1 = 0
  · simp [zero]
    grind
  · have pos : 0 < ns.length - 1 := by omega
    simp [zero,and_assoc,Nat.le_min,Nat.le_div_iff_mul_le pos]
    grind

end StackLayout

end Gamelib
