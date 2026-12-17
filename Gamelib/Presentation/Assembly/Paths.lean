import Gamelib.Presentation.Assembly.Index

/-! Resolve slot paths and check inherited opacity. -/

namespace Gamelib

namespace Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S] (a : Assembly I S D)

/-- Multiply a chain's opacity factors. Reject any factor outside [0, 1],
including factors after a fully transparent ancestor. The empty product is one. -/
def opacityProduct (level : Asset I D → Rat) (chain : List (Asset I D)) :=
  let values := chain.map level
  if values.all (fun x => 0 ≤ x && x ≤ 1) then some (values.foldr (· * ·) 1) else none

/-- Multiply local opacities from the root to the requested placement.
Missing paths and factors outside the closed unit interval fail the query. -/
def opacityAt (level : Asset I D → Rat) (root : I) (path : List S) : Option Rat :=
  (a.lineage root path).bind (opacityProduct level)

def Index.opacityAt (idx : Index I S D) (level : Asset I D → Rat) (root : I) (path : List S) :=
  (idx.lineage root path).bind (opacityProduct level)

@[simp] theorem index_opacityAt [Hashable I] [Hashable S] (level : Asset I D → Rat)
    (root : I) (path : List S) :
    a.index.opacityAt level root path = a.opacityAt level root path := by
  rw [Index.opacityAt,index_lineage,opacityAt]

theorem opacityAt_iff (level : Asset I D → Rat) (root : I) (path : List S) (value : Rat) :
    a.opacityAt level root path = some value ↔
      ∃ chain, a.lineage root path = some chain ∧
        (∀ item ∈ chain, 0 ≤ level item ∧ level item ≤ 1) ∧
        (chain.map level).foldr (· * ·) 1 = value := by
  simp [opacityAt,opacityProduct,Option.bind_eq_some_iff,List.all_eq_true]

private theorem product_bounds (xs : List Rat) (ok : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ xs.foldr (· * ·) 1 ∧ xs.foldr (· * ·) 1 ≤ 1 ∧
      (xs.foldr (· * ·) 1 = 0 ↔ 0 ∈ xs) := by
  induction xs with
  | nil => simp; decide
  | cons x xs ih =>
    obtain ⟨⟨lo,hi⟩,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨pos,cap,zero⟩ := ih tail
    have le := Rat.mul_le_mul_of_nonneg_right hi pos
    rw [Rat.one_mul] at le
    exact ⟨Rat.mul_nonneg lo pos,Rat.le_trans le cap,by
      rw [List.foldr_cons,Rat.mul_eq_zero,zero,List.mem_cons,eq_comm (a := x)]⟩

/-- A zero result identifies a transparent part at some prefix of this path. -/
theorem opacityAt_spec {level : Asset I D → Rat} {root : I} {path : List S} {value : Rat}
    (found : a.opacityAt level root path = some value) :
    0 ≤ value ∧ value ≤ 1 ∧ (value = 0 ↔
      ∃ i ≤ path.length, ∃ item, a.resolve root (path.take i) = some item ∧ level item = 0) := by
  obtain ⟨chain,hit,ok,rfl⟩ := (a.opacityAt_iff ..).mp found
  obtain ⟨len,atIndex⟩ := a.lineage_spec hit
  obtain ⟨lo,hi,zero⟩ := product_bounds (chain.map level) (by simpa using ok)
  refine ⟨lo,hi,zero.trans ?_⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨item,mem,eq⟩
    obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem mem
    have le : i ≤ path.length := by omega
    exact ⟨i,le,_,(atIndex i le).symm.trans (List.getElem?_eq_getElem lt),eq⟩
  · rintro ⟨i,le,item,part,eq⟩
    exact ⟨item,List.mem_of_getElem? ((atIndex i le).trans part),eq⟩

end Assembly

inductive OpacityIssue (I S : Type) where
  | invalidMinimum (value : Rat)
  | missingPart (id : I)
  | missingSlot (parent : I) (slot : S)
  | invalidFactor (id : I) (value : Rat)
  | below (depth : Nat) (id : I) (before after : Rat)
  deriving DecidableEq, Repr

namespace Assembly
variable {I S D : Type} [DecidableEq I] [DecidableEq S] (a : Assembly I S D)

private def dimming (level : Asset I D → Rat) (minimum : Rat) (depth : Nat) (prior : Rat) :
    List (Asset I D) → Except (OpacityIssue I S) Rat
  | [] => .ok prior
  | item :: rest =>
    let next := prior * level item
    if next < minimum then .error (.below depth item.id prior next)
    else dimming level minimum (depth+1) next rest

omit [DecidableEq I] [DecidableEq S] in
private theorem dimming_ok (level : Asset I D → Rat) (minimum : Rat) (depth : Nat)
    (prior value : Rat) (chain : List (Asset I D)) (nonneg : 0 ≤ prior) (above : minimum ≤ prior)
    (valid : ∀ item ∈ chain, 0 ≤ level item ∧ level item ≤ 1) :
    dimming (S := S) level minimum depth prior chain = .ok value ↔
      prior * (chain.map level).foldr (· * ·) 1 = value ∧ minimum ≤ value := by
  induction chain generalizing depth prior with
  | nil => simp [dimming,Rat.mul_one]; grind
  | cons x xs ih =>
    obtain ⟨ok,tail⟩ := List.forall_mem_cons.mp valid
    have next := Rat.mul_nonneg nonneg ok.1
    simp only [dimming,List.map_cons,List.foldr_cons,← Rat.mul_assoc]
    split
    · rename_i low
      have cap := (product_bounds (xs.map level) (by simpa using tail)).2.1
      have bound := Rat.mul_le_mul_of_nonneg_left cap next
      rw [Rat.mul_one] at bound
      exact iff_of_false (by simp) fun ⟨eq,le⟩ =>
        (Rat.not_le.mpr low) (Rat.le_trans le (eq ▸ bound))
    · exact ih _ _ next (Rat.not_lt.mp (by assumption)) tail

/-- Report malformed input before any threshold crossing. The root has depth zero. -/
def Index.checkOpacity (idx : Index I S D) (level : Asset I D → Rat) (root : I) (path : List S) (minimum : Rat) :
    Except (OpacityIssue I S) Rat :=
  if 0 ≤ minimum ∧ minimum ≤ 1 then
    match idx.inspectChain root path with
    | .error (.missingPart id) => .error (.missingPart id)
    | .error (.missingSlot id slot) => .error (.missingSlot id slot)
    | .ok chain =>
      match chain.find? (fun item => !(0 ≤ level item && level item ≤ 1)) with
      | some item => .error (.invalidFactor item.id (level item))
      | none => dimming level minimum 0 1 chain
  else .error (.invalidMinimum minimum)

def checkOpacity (level : Asset I D → Rat) (root : I) (path : List S) (minimum : Rat) :=
  a.linearIndex.checkOpacity level root path minimum

@[simp] theorem index_checkOpacity [Hashable I] [Hashable S] (level : Asset I D → Rat)
    (root : I) (path : List S) (minimum : Rat) :
    a.index.checkOpacity level root path minimum = a.checkOpacity level root path minimum := by
  rw [index_eq_linearIndex,checkOpacity]

theorem checkOpacity_ok (level : Asset I D → Rat) (root : I) (path : List S)
    (minimum value : Rat) :
    a.checkOpacity level root path minimum = .ok value ↔
      (0 ≤ minimum ∧ minimum ≤ 1) ∧ a.opacityAt level root path = some value ∧
        minimum ≤ value := by
  rw [opacityAt_iff,← inspectChain_toOption,inspectChain]
  unfold checkOpacity Index.checkOpacity
  split
  · rename_i range
    cases h : a.linearIndex.inspectChain root path with
    | error issue => cases issue <;> simp [Except.toOption]
    | ok chain =>
      simp only [range,true_and,Except.toOption,Option.some.injEq,exists_eq_left']
      cases bad : chain.find? (fun item => !(0 ≤ level item && level item ≤ 1)) with
      | none =>
        have valid : ∀ item ∈ chain, 0 ≤ level item ∧ level item ≤ 1 := by
          simpa [List.find?_eq_none] using bad
        rw [dimming_ok _ _ _ _ _ _ (by decide) range.2 valid,Rat.one_mul]
        simp
        exact fun _ _ => valid
      | some item =>
        have mem := List.mem_of_find?_eq_some bad
        have wrong := List.find?_some bad
        simp at wrong
        simp
        intro ok
        have := ok item mem
        grind
  · simp_all

omit [DecidableEq I] [DecidableEq S] in
private theorem dimming_below {level : Asset I D → Rat} {minimum prior before after : Rat}
    {start depth : Nat} {id : I} {chain : List (Asset I D)}
    (hit : dimming (S := S) level minimum start prior chain =
      .error (.below depth id before after)) :
    ∃ i item, depth = start + i ∧ chain[i]? = some item ∧ item.id = id ∧
      before = prior * ((chain.take i).map level).foldr (· * ·) 1 ∧
      after = before * level item ∧ after < minimum ∧
      ∀ j < i, minimum ≤ prior * ((chain.take (j+1)).map level).foldr (· * ·) 1 := by
  induction chain generalizing start prior with
  | nil => contradiction
  | cons x xs ih =>
    simp only [dimming] at hit
    split at hit
    · rename_i low
      cases hit
      exact ⟨0,x,rfl,rfl,rfl,by simp [Rat.mul_one],rfl,low,by simp⟩
    · rename_i ok
      obtain ⟨i,item,d,m,eq,b,r,low,earlier⟩ := ih hit
      refine ⟨i+1,item,by omega,m,eq,?_,r,low,?_⟩
      · simpa [Rat.mul_assoc] using b
      · rintro (_|j) lt
        · simpa [Rat.mul_one] using Rat.not_lt.mp ok
        · simpa [Rat.mul_assoc] using earlier j (by omega)

/-- The reported part is the first crossing. All shorter nonempty prefixes
meet the requested minimum. -/
theorem checkOpacity_below {level : Asset I D → Rat} {root id : I} {path : List S}
    {minimum before after : Rat} {depth : Nat}
    (hit : a.checkOpacity level root path minimum = .error (.below depth id before after)) :
    ∃ chain item, a.lineage root path = some chain ∧
      chain[depth]? = some item ∧ item.id = id ∧
      before = ((chain.take depth).map level).foldr (· * ·) 1 ∧
      after = before * level item ∧ after < minimum ∧
      ∀ j < depth, minimum ≤ ((chain.take (j+1)).map level).foldr (· * ·) 1 := by
  unfold checkOpacity Index.checkOpacity at hit
  split at hit
  · cases run : a.linearIndex.inspectChain root path with
    | error err =>
      cases err <;> simp [run] at hit
    | ok chain =>
      simp only [run] at hit
      split at hit
      · cases hit
      · obtain ⟨i,item,d,m,eq,b,r,low,earlier⟩ := dimming_below hit
        simp only [Nat.zero_add,Rat.one_mul] at d b earlier
        subst depth
        exact ⟨chain,item,by rw [← inspectChain_toOption,inspectChain,run]; rfl,m,eq,b,r,low,earlier⟩
  · simp at hit

end Assembly

end Gamelib
