import Gamelib.Verification.Assignment.Constraints
import Gamelib.Verification.Assignment.Optimization.Minimum

namespace Gamelib.Assignment

variable {A : Type} (compatible : A → A → Bool)

section Alternatives
variable {K : Type} [DecidableEq K] (key : A → K) (rows : List (List A)) (i : Nat)
  (required : List (CountRule A)) (limits : List (Limit A)) (objective : Objective A)
  (accept : List A → Bool)

private def searchAtCost (cost j : Nat) (p : A → Bool) :=
  (minimizeWithin compatible (rows.modify j (List.filter p)) required
    (⟨objective,cost⟩ :: limits) (.ofScore fun _ => 0) accept).map Prod.fst

private def Optimal (xs : List A) :=
  let fits := fun ys => Valid compatible rows ys ∧ (∀ r ∈ required, r.accepts ys) ∧
    (∀ b ∈ limits, b.measure.score ys ≤ b.maximum) ∧ accept ys
  fits xs ∧ ∀ ys, fits ys → objective.score xs ≤ objective.score ys

private theorem searchAtCost_spec {xs : List A}
    (first : Optimal compatible rows required limits objective accept xs)
    (j : Nat) (lt : j < rows.length) (p : A → Bool) :
    let optimal := Optimal compatible rows required limits objective accept
    match searchAtCost compatible rows required limits objective accept (objective.score xs) j p with
    | none => ∀ ys, optimal ys → ∀ y, ys[j]? = some y → ¬ p y
    | some ys => optimal ys ∧ ∃ y, ys[j]? = some y ∧ p y := by
  obtain ⟨ok,best⟩ := first
  intro optimal
  unfold searchAtCost
  let cap : Limit A := ⟨objective,objective.score xs⟩
  let zero : Objective A := .ofScore fun _ => 0
  have check := minimizeWithin_spec compatible (rows.modify j (List.filter p)) required
    (cap :: limits) zero accept
  cases eq : minimizeWithin compatible (rows.modify j (List.filter p)) required
      (cap :: limits) zero accept with
  | none =>
    rw [eq] at check
    intro ys valid y atY pass
    obtain ⟨⟨⟨picks,pairs⟩,counts,bounds,yes⟩,minCost⟩ := valid
    apply check ys
    exact ⟨⟨(picks_modify _ _ _ _ lt).mpr ⟨picks,y,atY,pass⟩,pairs⟩,counts,
      List.forall_mem_cons.mpr ⟨minCost xs ok,bounds⟩,yes⟩
  | some found =>
    obtain ⟨ys,n⟩ := found
    rw [eq] at check
    obtain ⟨⟨picks,pairs⟩,counts,bounds,yes⟩ := check.1
    obtain ⟨base,changed⟩ := (picks_modify _ _ _ _ lt).mp picks
    obtain ⟨within,rest⟩ := List.forall_mem_cons.mp bounds
    exact ⟨⟨⟨⟨base,pairs⟩,counts,rest,yes⟩,fun zs hz =>
      Nat.le_trans within (best zs hz)⟩,changed⟩

private def supported (cost j : Nat) (row : List A) (first : A) :=
  (row.map key).eraseDups.filter fun k =>
    k == key first || (searchAtCost compatible rows required limits objective accept cost j
      (fun y => key y == k)).isSome

private theorem mem_supported {xs : List A}
    (best : Optimal compatible rows required limits objective accept xs)
    (j : Nat) (lt : j < rows.length) (k : K) :
    k ∈ supported compatible key rows required limits objective accept (objective.score xs)
      j rows[j] (xs[j]'(by rwa [best.1.1.1.length_eq])) ↔
    ∃ ys, Optimal compatible rows required limits objective accept ys ∧
      (ys.map key)[j]? = some k := by
  have hj : j < xs.length := by rwa [best.1.1.1.length_eq]
  let p := fun y => key y == k
  have check := searchAtCost_spec compatible rows required limits objective accept best j lt p
  simp only [supported,List.mem_filter,List.mem_eraseDups,List.mem_map,Bool.or_eq_true,
    beq_iff_eq,List.getElem?_map,Option.map_eq_some_iff]
  constructor
  · rintro ⟨_,same | other⟩
    · exact ⟨xs,best,_,List.getElem?_eq_getElem hj,same.symm⟩
    · obtain ⟨ys,found⟩ := Option.isSome_iff_exists.mp other
      unfold p at check
      rw [found] at check
      obtain ⟨valid,y,atY,h⟩ := check
      exact ⟨ys,valid,y,atY,beq_iff_eq.mp h⟩
  · rintro ⟨ys,valid,y,atY,e⟩
    obtain ⟨row,atRow,mem⟩ := valid.1.1.1.at_index atY
    rw [List.getElem?_eq_getElem lt] at atRow
    cases atRow
    refine ⟨⟨y,mem,e⟩,Or.inr ?_⟩
    cases h : searchAtCost compatible rows required limits objective accept (objective.score xs) j p with
    | none =>
      rw [h] at check
      exact (check ys valid y atY (beq_iff_eq.mpr e)).elim
    | some => rfl

/-- Return the minimum total and all keys that occur in a minimum-cost
assignment at each row. Choices from different rows need not coexist. -/
def optimalSupport (accept : List A → Bool := fun _ => true) : Option (Nat × List (List K)) :=
  (minimizeWithin compatible rows required limits objective accept).map fun (xs,n) =>
    (n,(rows.zipWith Prod.mk xs).zipIdx.map fun ((row,x),j) =>
      supported compatible key rows required limits objective accept n j row x)

theorem optimalSupport_spec :
    let fits := fun ys => Valid compatible rows ys ∧ (∀ r ∈ required, r.accepts ys) ∧
      (∀ b ∈ limits, b.measure.score ys ≤ b.maximum) ∧ accept ys
    match optimalSupport compatible key rows required limits objective accept with
    | none => ∀ ys, ¬ fits ys
    | some (n,choices) =>
      (∃ xs, fits xs ∧ objective.score xs = n) ∧ (∀ ys, fits ys → n ≤ objective.score ys) ∧
      choices.length = rows.length ∧ ∀ j (hj : j < choices.length) k,
        k ∈ choices[j] ↔ ∃ ys, fits ys ∧ objective.score ys = n ∧ (ys.map key)[j]? = some k := by
  intro fits
  have spec := minimizeWithin_spec compatible rows required limits objective accept
  unfold optimalSupport
  cases h : minimizeWithin compatible rows required limits objective accept with
  | none => rw [h] at spec; exact spec
  | some pair =>
    obtain ⟨xs,n⟩ := pair
    rw [h] at spec
    obtain ⟨ok,rfl,best⟩ := spec
    have len := ok.1.1.length_eq
    refine ⟨⟨xs,ok,rfl⟩,best,by simp [len],?_⟩
    intro j hj k
    have lt : j < rows.length := by simpa [len] using hj
    simp only [List.getElem_map,List.getElem_zipIdx,List.getElem_zipWith,Nat.zero_add]
    rw [mem_supported compatible key rows required limits objective accept (xs := xs) ⟨ok,best⟩ j lt k]
    constructor
    · rintro ⟨ys,⟨valid,least⟩,hit⟩
      exact ⟨ys,valid,Nat.le_antisymm (least xs ok) (best ys valid),hit⟩
    · rintro ⟨ys,valid,eq,hit⟩
      exact ⟨ys,⟨valid,fun zs hz => eq ▸ best zs hz⟩,hit⟩

/-- Compare minimum-cost assignments by their keys in row order. A second
solution, when present, has the same cost and differs at one or more rows. -/
def classifyMinimumBy (accept : List A → Bool := fun _ => true) : Multiplicity A :=
  match minimizeWithin compatible rows required limits objective accept with
  | none => .impossible
  | some (xs,cost) =>
    Multiplicity.fromFirst key xs (searchAtCost compatible rows required limits objective accept cost)

theorem classifyMinimumBy_sound :
    let fits := fun xs => Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧
      (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) ∧ accept xs
    let optimal := fun xs => fits xs ∧ ∀ ys, fits ys → objective.score xs ≤ objective.score ys
    Multiplicity.Spec key optimal
      (classifyMinimumBy compatible key rows required limits objective accept) := by
  intro fits optimal
  have spec := minimizeWithin_spec compatible rows required limits objective accept
  unfold classifyMinimumBy
  cases h : minimizeWithin compatible rows required limits objective accept with
  | none =>
    rw [h] at spec
    exact fun xs ok => spec xs ok.1
  | some result =>
    obtain ⟨xs,cost⟩ := result
    rw [h] at spec
    obtain ⟨ok,rfl,best⟩ := spec
    apply Multiplicity.fromFirst_spec key optimal _ _ ⟨ok,best⟩
      (fun _ h => h.1.1.1.length_eq.trans ok.1.1.length_eq.symm)
    intro j hj p
    exact searchAtCost_spec compatible rows required limits objective accept
      (xs := xs) ⟨ok,best⟩ j (by rwa [← ok.1.1.length_eq]) p

theorem classifyMinimumBy_impossible_iff :
    classifyMinimumBy compatible key rows required limits objective accept = .impossible ↔
      ∀ xs, Valid compatible rows xs → (∀ r ∈ required, r.accepts xs) →
        (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) → ¬ accept xs := by
  have spec := minimizeWithin_spec compatible rows required limits objective accept
  unfold classifyMinimumBy
  cases h : minimizeWithin compatible rows required limits objective accept with
  | none =>
    rw [h] at spec
    exact iff_of_true rfl (fun xs v c l a => spec xs ⟨v,c,l,a⟩)
  | some pair =>
    obtain ⟨xs,n⟩ := pair
    rw [h] at spec
    obtain ⟨v,c,l,a⟩ := spec.1
    apply iff_of_false _ (fun no => no xs v c l a)
    simp only [Multiplicity.fromFirst]
    split <;> simp

private def alternatives {B : Type} (project : K → List A × Nat → B) : List B :=
  (((rows[i]?.getD []).map key).eraseDups).filterMap fun k =>
    (minimizeWithin compatible (rows.modify i (List.filter fun x => key x == k))
      required limits objective accept).map (project k)

/-- Keep the first minimum-cost assignment for each feasible key at row i. -/
def solutionsByKey (accept : List A → Bool := fun _ => true) : List (K × List A × Nat) :=
  alternatives compatible key rows i required limits objective accept Prod.mk

/-- Minimum whole-assignment cost for each feasible key at a zero-based row.
Keep first occurrence order. An absent row or infeasible input gives no entries. -/
def minimumByKey (accept : List A → Bool := fun _ => true) : List (K × Nat) :=
  alternatives compatible key rows i required limits objective accept fun k r => (k,r.2)

theorem solutionsByKey_costs :
    (solutionsByKey compatible key rows i required limits objective accept).map
      (fun r => (r.1,r.2.2)) = minimumByKey compatible key rows i required limits objective accept := by
  simp only [solutionsByKey,minimumByKey,alternatives,List.map_filterMap,Option.map_map]
  rfl

theorem mem_minimumByKey (k : K) (n : Nat) :
    let fits := fun xs => Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧
      (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) ∧ accept xs ∧ (xs.map key)[i]? = some k
    (k,n) ∈ minimumByKey compatible key rows i required limits objective accept ↔
      (∃ xs, fits xs ∧ n = objective.score xs) ∧ ∀ ys, fits ys → n ≤ objective.score ys := by
  dsimp only
  let test := fun x => key x == k
  let result := minimizeWithin compatible (rows.modify i (List.filter test))
    required limits objective accept
  have member : (k,n) ∈ minimumByKey compatible key rows i required limits objective accept ↔
      (∃ x ∈ rows[i]?.getD [], key x = k) ∧ ∃ xs, result = some (xs,n) := by
    simp only [minimumByKey,alternatives,List.mem_filterMap,List.mem_eraseDups,List.mem_map,
      Option.map_eq_some_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨_,h,⟨xs,m⟩,hit,rfl,rfl⟩
      exact ⟨h,xs,hit⟩
    · rintro ⟨h,xs,hit⟩
      exact ⟨k,h,(xs,n),hit,rfl,rfl⟩
  rw [member]
  by_cases lt : i < rows.length
  · have spec := minimizeWithin_spec compatible (rows.modify i (List.filter test))
      required limits objective accept
    let fits := fun xs => Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧
      (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) ∧ accept xs ∧ (xs.map key)[i]? = some k
    have eq (xs : List A) :
        (Valid compatible (rows.modify i (List.filter test)) xs ∧
          (∀ r ∈ required, r.accepts xs) ∧
          (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) ∧ accept xs) ↔ fits xs := by
      simp only [fits,Valid,picks_modify _ _ _ _ lt,test,beq_iff_eq,List.getElem?_map,
        Option.map_eq_some_iff]
      grind
    have present {xs} (h : fits xs) : ∃ x ∈ rows[i]?.getD [], key x = k := by
      obtain ⟨x,atX,hk⟩ := Option.map_eq_some_iff.mp (List.getElem?_map ▸ h.2.2.2.2)
      obtain ⟨_,hit,mem⟩ := h.1.1.at_index atX
      exact ⟨x,by simpa [hit] using mem,hk⟩
    dsimp only at spec
    cases h : result with
    | none =>
      unfold result at h
      rw [h] at spec
      constructor
      · rintro ⟨_,_,bad⟩; contradiction
      · rintro ⟨⟨xs,ok,_⟩,_⟩
        exact (spec xs ((eq xs).mpr ok)).elim
    | some pair =>
      obtain ⟨xs,m⟩ := pair
      unfold result at h
      rw [h] at spec
      obtain ⟨ok,cost,best⟩ := spec
      have valid := (eq xs).mp ok
      constructor
      · rintro ⟨_,ys,hit⟩
        cases hit
        exact ⟨⟨_,valid,cost⟩,fun zs hz => best zs ((eq zs).mpr hz)⟩
      · rintro ⟨⟨ys,hy,rfl⟩,least⟩
        have same := Nat.le_antisymm (best ys ((eq ys).mpr hy)) (cost ▸ least xs valid)
        exact ⟨present valid,xs,by rw [same]⟩
  · have missing : rows[i]? = none := List.getElem?_eq_none (by omega)
    have absent (xs : List A) (ok : Valid compatible rows xs) : (xs.map key)[i]? = none :=
      List.getElem?_eq_none (by rw [List.length_map,ok.1.length_eq]; omega)
    constructor
    · simp [missing]
    · rintro ⟨⟨xs,ok,_⟩,_⟩
      exact (by simpa [absent xs ok.1] using ok.2.2.2.2 : False).elim

theorem solutionsByKey_sound {k : K} {xs : List A} {n : Nat}
    (hit : (k,xs,n) ∈ solutionsByKey compatible key rows i required limits objective accept) :
    Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧
      (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) ∧ accept xs ∧
      (xs.map key)[i]? = some k ∧ n = objective.score xs ∧
      ∀ ys, Valid compatible rows ys → (∀ r ∈ required, r.accepts ys) →
        (∀ b ∈ limits, b.measure.score ys ≤ b.maximum) → accept ys →
        (ys.map key)[i]? = some k → n ≤ objective.score ys := by
  have cost : (k,n) ∈ minimumByKey compatible key rows i required limits objective accept := by
    rw [← solutionsByKey_costs]
    exact List.mem_map.mpr ⟨_,hit,rfl⟩
  have best := (mem_minimumByKey compatible key rows i required limits objective accept k n).mp cost
  obtain ⟨_,mem,eq⟩ := List.mem_filterMap.mp hit
  obtain ⟨pair,found,same⟩ := Option.map_eq_some_iff.mp eq
  cases same
  have lt : i < rows.length := by
    apply Nat.lt_of_not_ge
    intro h
    simp [List.getElem?_eq_none h] at mem
  have spec := minimizeWithin_spec compatible
    (rows.modify i (List.filter fun x => key x == k)) required limits objective accept
  rw [found] at spec
  obtain ⟨⟨⟨picks,pairs⟩,counts,bounds,ok⟩,score,_⟩ := spec
  obtain ⟨base,x,hx,hk⟩ := (picks_modify _ _ _ _ lt).mp picks
  exact ⟨⟨base,pairs⟩,counts,bounds,ok,by simp [hx,beq_iff_eq.mp hk],score,
    fun ys fit c b a pos => best.2 ys ⟨fit,c,b,a,pos⟩⟩

/-- Keep every key tied for the least cost in a price list, in input order. -/
def cheapestKeys (costs : List (K × Nat)) : List K :=
  match (costs.map Prod.snd).min? with
  | none => []
  | some n => (costs.filter (fun p => p.2 == n)).map Prod.fst

omit [DecidableEq K] in
theorem mem_cheapestKeys (costs : List (K × Nat)) (k : K) :
    k ∈ cheapestKeys costs ↔ ∃ n, (k,n) ∈ costs ∧ ∀ p ∈ costs, n ≤ p.2 := by
  unfold cheapestKeys
  cases h : (costs.map Prod.snd).min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp h
    simp [List.map_eq_nil_iff.mp empty]
  | some n =>
    obtain ⟨mem,least⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
    simp only [List.mem_map,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨⟨x,m⟩,⟨hx,rfl⟩,rfl⟩
      exact ⟨_,hx,fun q hq => least _ (List.mem_map_of_mem hq)⟩
    · rintro ⟨m,hm,le⟩
      have mn := le p hp
      have nm : n ≤ m := least _ (List.mem_map.mpr ⟨(k,m),hm,rfl⟩)
      exact ⟨(k,m),⟨hm,by dsimp; omega⟩,rfl⟩

end Alternatives

end Gamelib.Assignment
