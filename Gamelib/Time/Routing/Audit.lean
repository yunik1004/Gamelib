import Gamelib.Core.IndexedSearch
import Gamelib.Time.BookingScan

/-! Check eligibility, overlaps and changes of channel without searching for a routing. -/

namespace Gamelib.Booking
variable {I T C : Type} [DecidableEq C] (allowed : Booking I T → List C)

/-- Two assigned bookings may share a channel only if their windows are disjoint. -/
def coexist (a b : Booking I T × C) : Bool :=
  a.2 != b.2 || !a.1.slot.overlap b.1.slot

theorem coexist_iff (a b : Booking I T × C) :
    coexist a b ↔ (a.2 = b.2 → Compatible a.1 b.1) := by
  simp [coexist,Compatible]
  grind

theorem coexist_of_stop_le_start (a b : Booking I T × C)
    (h : a.1.slot.stop ≤ b.1.slot.start) : coexist a b := by
  simp [coexist,Window.overlap,Nat.not_lt.mpr h]

/-- One channel per input occurrence, fixed throughout its window. -/
def Routing (items : List (Booking I T)) (pairs : List (Booking I T × C)) : Prop :=
  pairs.map Prod.fst = items ∧
  (∀ p ∈ pairs, p.2 ∈ allowed p.1) ∧
  pairs.Pairwise (fun a b => a.2 = b.2 → Compatible a.1 b.1)

/-- Indices refer to the original booking order. Compare the two lengths to
locate any unmatched suffix. All other fields describe the paired prefix. -/
structure RoutingReport where
  expected : Nat
  supplied : Nat
  ineligible : List Nat
  overlaps : List (Nat × Nat)
  moved : List (Nat × Nat) := []
  deriving Repr, DecidableEq

def RoutingReport.ok (r : RoutingReport) :=
  r.expected == r.supplied && r.ineligible.isEmpty && r.overlaps.isEmpty && r.moved.isEmpty

section
variable {A : Type} (xs : List A) (bad : A → A → Bool)

private def pairIssues :=
  let indexed := xs.zipIdx
  indexed.flatMap fun (x,i) =>
    (indexed.filter fun (y,j) => i < j && bad x y).map fun p => (i,p.2)

private theorem pairIssues_iff (i j : Nat) :
    (i,j) ∈ pairIssues xs bad ↔
      ∃ (hi : i < xs.length) (hj : j < xs.length), i < j ∧ bad xs[i] xs[j] := by
  constructor
  · intro m
    obtain ⟨⟨x,a⟩,mx,rest⟩ := List.mem_flatMap.mp m
    obtain ⟨⟨y,b⟩,my,eq⟩ := List.mem_map.mp rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨mem,test⟩ := List.mem_filter.mp my
    simp only [List.mem_zipIdx_iff_getElem?,List.getElem?_eq_some_iff] at mx mem
    obtain ⟨hi,rfl⟩ := mx
    obtain ⟨hj,rfl⟩ := mem
    exact ⟨hi,hj,by simpa using test⟩
  · rintro ⟨hi,hj,lt,h⟩
    exact List.mem_flatMap.mpr ⟨(xs[i],i),List.mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_getElem hi),List.mem_map.mpr ⟨(xs[j],j),List.mem_filter.mpr
        ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj),by simp [lt,h]⟩,rfl⟩⟩

private theorem pairIssues_empty :
    pairIssues xs bad = [] ↔ xs.Pairwise (fun x y => bad x y = false) := by
  rw [List.eq_nil_iff_forall_not_mem,List.pairwise_iff_getElem]
  simp only [Prod.forall,pairIssues_iff,not_exists,not_and,Bool.not_eq_true]

end

section
variable (items : List (Booking I T)) (slots : List C)

private def overlapPairs (ps : List (Booking I T × C)) :=
  pairIssues ps fun a b => !coexist a b

private def scanPairs (ps : List (Booking I T × C)) :=
  BookingScan.conflicts coexist ps coexist_of_stop_le_start

@[csimp] private theorem overlapPairs_fast : @overlapPairs = @scanPairs := by
  funext I T C inst ps
  exact (BookingScan.conflicts_eq coexist ps coexist_of_stop_le_start).symm

/-- Check an existing slot list without searching for a replacement. -/
def auditRouting : RoutingReport :=
  let ps := items.zipWith Prod.mk slots
  { expected := items.length
    supplied := slots.length
    ineligible := indicesWhere (fun p => !(allowed p.1).contains p.2) ps
    overlaps := overlapPairs ps }

theorem auditRouting_ineligible (i : Nat) :
    i ∈ (auditRouting allowed items slots).ineligible ↔
      ∃ h : i < (items.zip slots).length,
        (items.zip slots)[i].2 ∉ allowed (items.zip slots)[i].1 := by
  simp [auditRouting,mem_indicesWhere,List.getElem?_eq_some_iff]
  grind

theorem auditRouting_overlaps (i j : Nat) :
    let ps := items.zip slots
    (i,j) ∈ (auditRouting allowed items slots).overlaps ↔
      ∃ (hi : i < ps.length) (hj : j < ps.length),
        i < j ∧ ps[i].2 = ps[j].2 ∧ ps[i].1.slot.overlap ps[j].1.slot := by
  simp [auditRouting,overlapPairs,pairIssues_iff,coexist]

private theorem ineligible_empty :
    (auditRouting allowed items slots).ineligible = [] ↔
      ∀ p ∈ items.zip slots, p.2 ∈ allowed p.1 := by
  rw [List.eq_nil_iff_forall_not_mem]
  simp only [auditRouting_ineligible,not_exists,Classical.not_not]
  constructor
  · intro ok p m
    obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp m
    exact ok i h
  · exact fun ok _ _ => ok _ (List.getElem_mem ..)

theorem auditRouting_iff :
    (auditRouting allowed items slots).ok ↔
      items.length = slots.length ∧ Routing allowed items (items.zip slots) := by
  simp only [RoutingReport.ok,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,ineligible_empty]
  by_cases eq : items.length = slots.length
  · simp [← List.zip_eq_zipWith,eq,Routing,List.map_fst_zip (Nat.le_of_eq eq),auditRouting,overlapPairs,pairIssues_empty,
      coexist,Compatible]
  · simp [eq,auditRouting]

/-- Check counts, eligibility and pairwise separation without collecting errors. -/
def checkRouting :=
  items.length == slots.length &&
    let ps := items.zipWith Prod.mk slots
    ps.all (fun p => (allowed p.1).contains p.2) &&
      BookingScan.separated coexist ps coexist_of_stop_le_start

theorem checkRouting_iff :
    checkRouting allowed items slots ↔
      items.length = slots.length ∧ Routing allowed items (items.zip slots) := by
  by_cases eq : items.length = slots.length
  · simp [← List.zip_eq_zipWith,checkRouting,eq,BookingScan.separated_iff,coexist_iff,Routing,
      List.map_fst_zip (Nat.le_of_eq eq)]
  · simp [checkRouting,eq]

theorem checkRouting_eq :
    checkRouting allowed items slots = (auditRouting allowed items slots).ok :=
  Bool.eq_iff_iff.mpr ((checkRouting_iff ..).trans (auditRouting_iff ..).symm)

end

def Routable (items : List (Booking I T)) := ∃ pairs, Routing allowed items pairs

section
variable {K : Type} [DecidableEq K] (key : Booking I T → K)

/-- All occurrences of a key use the same channel. Every occurrence still
occupies its full interval, so overlapping occurrences need distinct channels. -/
def StableRouting (items : List (Booking I T)) (pairs : List (Booking I T × C)) : Prop :=
  Routing allowed items pairs ∧
  pairs.Pairwise (fun a b => key a.1 = key b.1 → a.2 = b.2)

section
variable (items : List (Booking I T)) (slots : List C)

/-- Also report each pair of occurrences that changes slots for the same key. -/
def auditStable : RoutingReport :=
  { auditRouting allowed items slots with
    moved := pairIssues (items.zipWith Prod.mk slots) fun a b => key a.1 == key b.1 && a.2 != b.2 }

theorem auditStable_moved (i j : Nat) :
    let ps := items.zip slots
    (i,j) ∈ (auditStable allowed key items slots).moved ↔
      ∃ (hi : i < ps.length) (hj : j < ps.length),
        i < j ∧ key ps[i].1 = key ps[j].1 ∧ ps[i].2 ≠ ps[j].2 := by
  simp [auditStable,pairIssues_iff]

theorem auditStable_iff :
    (auditStable allowed key items slots).ok ↔
      items.length = slots.length ∧ StableRouting allowed key items (items.zip slots) := by
  rw [StableRouting,← and_assoc,← auditRouting_iff]
  simp [← List.zip_eq_zipWith,RoutingReport.ok,auditStable,auditRouting,overlapPairs,pairIssues_empty]

/-- Check a stable proposal using equality alone, without collecting errors.
For hashable keys, `checkStableIndexed` checks key consistency in one pass. -/
def checkStable :=
  checkRouting allowed items slots &&
    decide ((items.zipWith Prod.mk slots).Pairwise (fun a b => key a.1 = key b.1 → a.2 = b.2))

theorem checkStable_iff :
    checkStable allowed key items slots ↔
      items.length = slots.length ∧ StableRouting allowed key items (items.zip slots) := by
  simp only [← List.zip_eq_zipWith,checkStable,Bool.and_eq_true,checkRouting_iff,decide_eq_true_eq,
    StableRouting,and_assoc]

theorem checkStable_eq :
    checkStable allowed key items slots = (auditStable allowed key items slots).ok :=
  Bool.eq_iff_iff.mpr ((checkStable_iff ..).trans (auditStable_iff ..).symm)

end

theorem StableRouting.audit {items : List (Booking I T)} {pairs : List (Booking I T × C)}
    (h : StableRouting allowed key items pairs) :
    (auditStable allowed key items (pairs.map Prod.snd)).ok := by
  apply (auditStable_iff ..).mpr
  rw [← List.zip_of_prod h.1.1 rfl]
  exact ⟨by rw [← h.1.1]; simp,h⟩

end

end Gamelib.Booking
