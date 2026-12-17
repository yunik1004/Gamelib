import Gamelib.Verification.Assignment.Optimization.Alternatives
import Gamelib.Presentation.Selection.Basic
import Gamelib.Verification.Assignment.Limits

namespace Gamelib
namespace AssetPlan

variable {I S D R : Type} (plan : AssetPlan I S D) [DecidableEq I] [DecidableEq S]

variable (root : Asset I D) (slots : List S)

/-- Minimize a combined cost on direct attachments under separate inclusive limits. -/
def minimizeWithin (required : List (Assignment.CountRule (S × Asset I D)))
    (limits : List (Assignment.Limit (S × Asset I D)))
    (objective : Assignment.Objective (S × Asset I D))
    (accept : Assembly I S D → Bool := fun _ => true) : Option (Assembly I S D × Nat) :=
  if (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup then
    let p := plan.forRoot root
    (Assignment.minimizeWithin p.compatible (slots.map p.choices) required limits objective
      (fun bs => accept (plan.joined root bs))).map fun (bs,total) =>
        (plan.joined root bs,total)
  else none

theorem minimizeWithin_spec (required : List (Assignment.CountRule (S × Asset I D)))
    (limits : List (Assignment.Limit (S × Asset I D)))
    (objective : Assignment.Objective (S × Asset I D)) (accept : Assembly I S D → Bool) :
    let valid := (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup
    let fits := fun bs => (plan.forRoot root).Fits slots bs ∧
      (∀ r ∈ required, r.accepts bs) ∧
      (∀ b ∈ limits, b.measure.score bs ≤ b.maximum) ∧ accept (plan.joined root bs)
    match plan.minimizeWithin root slots required limits objective accept with
    | none => valid → ∀ bs, ¬ fits bs
    | some (parts,total) =>
      valid ∧ parts.issues = [] ∧ parts.resolve root.id [] = some root ∧ accept parts ∧
      (∃ bs, fits bs ∧ parts = plan.joined root bs ∧ total = objective.score bs ∧
        ∀ b ∈ bs, parts.resolve root.id [b.1] = some b.2) ∧
      ∀ other, fits other → total ≤ objective.score other := by
  unfold minimizeWithin
  dsimp only
  by_cases good : (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup
  case neg =>
    rw [ite_eq_right good]
    exact fun h => (good h).elim
  rw [ite_eq_left good]
  let p := plan.forRoot root
  have spec := Assignment.minimizeWithin_spec p.compatible (slots.map p.choices) required limits objective
    (fun bs => accept (plan.joined root bs))
  cases h : Assignment.minimizeWithin p.compatible (slots.map p.choices) required limits objective
      (fun bs => accept (plan.joined root bs)) <;> rw [h] at spec
  · exact fun _ bs f => spec bs ⟨(p.fits_iff ..).mpr f.1,f.2⟩
  · rename_i result
    obtain ⟨bs,total⟩ := result
    obtain ⟨⟨valid,counts,bounds,ok⟩,eq,best⟩ := spec
    have fit := (p.fits_iff ..).mp valid
    exact ⟨good,plan.joined_valid good.1 good.2 fit,
      by simp [Assembly.resolve,Assembly.findPart,joined],ok,
      ⟨bs,⟨fit,counts,bounds,ok⟩,rfl,eq,plan.joined_resolves good.1 good.2 fit⟩,
      fun other f => best other ⟨(p.fits_iff ..).mpr f.1,f.2⟩⟩

/-- Classify minimum-cost bindings by asset ID in slot order. Duplicate
catalog IDs or repeated slots give none. -/
def classifyMinimum (required : List (Assignment.CountRule (S × Asset I D)))
    (limits : List (Assignment.Limit (S × Asset I D)))
    (objective : Assignment.Objective (S × Asset I D))
    (accept : Assembly I S D → Bool := fun _ => true) :
    Option (Assignment.Multiplicity (S × Asset I D)) :=
  if (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup then
    let p := plan.forRoot root
    some (Assignment.classifyMinimumBy p.compatible (fun b => b.2.id) (slots.map p.choices)
      required limits objective (fun bs => accept (plan.joined root bs)))
  else none

theorem classifyMinimum_spec (required : List (Assignment.CountRule (S × Asset I D)))
    (limits : List (Assignment.Limit (S × Asset I D)))
    (objective : Assignment.Objective (S × Asset I D)) (accept : Assembly I S D → Bool) :
    let valid := (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup
    let fits := fun bs => (plan.forRoot root).Fits slots bs ∧
      (∀ r ∈ required, r.accepts bs) ∧ (∀ b ∈ limits, b.measure.score bs ≤ b.maximum) ∧
      accept (plan.joined root bs)
    let optimal := fun bs => fits bs ∧ ∀ ys, fits ys → objective.score bs ≤ objective.score ys
    match plan.classifyMinimum root slots required limits objective accept with
    | none => ¬ valid
    | some result => valid ∧ Assignment.Multiplicity.Spec (fun b => b.2.id) optimal result := by
  unfold classifyMinimum
  dsimp only
  by_cases ok : (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup
  · rw [ite_eq_left ok]
    refine ⟨ok,?_⟩
    let p := plan.forRoot root
    simpa only [fits_iff,p] using Assignment.classifyMinimumBy_sound p.compatible
      (fun b => b.2.id) (slots.map p.choices) required limits objective
      (fun bs => accept (plan.joined root bs))
  · rw [ite_eq_right ok]; exact ok

/-- Minimum total and all optimal IDs per direct slot, in slot order.
Duplicate IDs, repeated slots and infeasible constraints give none. -/
def optimalIds (required : List (Assignment.CountRule (S × Asset I D)))
    (limits : List (Assignment.Limit (S × Asset I D)))
    (objective : Assignment.Objective (S × Asset I D))
    (accept : Assembly I S D → Bool := fun _ => true) : Option (Nat × List (S × List I)) :=
  if (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup then
    let p := plan.forRoot root
    (Assignment.optimalSupport p.compatible (fun b => b.2.id) (slots.map p.choices)
      required limits objective (fun bs => accept (plan.joined root bs))).map
        fun (n,ids) => (n,slots.zipWith Prod.mk ids)
  else none

theorem optimalIds_spec (required : List (Assignment.CountRule (S × Asset I D)))
    (limits : List (Assignment.Limit (S × Asset I D)))
    (objective : Assignment.Objective (S × Asset I D)) (accept : Assembly I S D → Bool) :
    let valid := (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup
    let fits := fun bs => (plan.forRoot root).Fits slots bs ∧
      (∀ r ∈ required, r.accepts bs) ∧ (∀ b ∈ limits, b.measure.score bs ≤ b.maximum) ∧
      accept (plan.joined root bs)
    match plan.optimalIds root slots required limits objective accept with
    | none => valid → ∀ bs, ¬ fits bs
    | some (n,choices) => valid ∧ (∃ bs, fits bs ∧ objective.score bs = n) ∧
      (∀ bs, fits bs → n ≤ objective.score bs) ∧ choices.map Prod.fst = slots ∧
      ∀ entry ∈ choices, ∀ i, i ∈ entry.2 ↔
        ∃ bs, fits bs ∧ objective.score bs = n ∧ ∃ a, (entry.1,a) ∈ bs ∧ a.id = i := by
  intro valid fits
  unfold optimalIds
  by_cases ok : valid
  case neg => rw [ite_eq_right ok]; exact fun h => (ok h).elim
  rw [ite_eq_left ok]
  let p := plan.forRoot root
  have spec := Assignment.optimalSupport_spec p.compatible (fun b => b.2.id)
    (slots.map p.choices) required limits objective (fun bs => accept (plan.joined root bs))
  dsimp only
  cases h : Assignment.optimalSupport p.compatible (fun b => b.2.id)
      (slots.map p.choices) required limits objective (fun bs => accept (plan.joined root bs)) with
  | none =>
    rw [h] at spec
    exact fun _ bs f => spec bs ⟨(p.fits_iff ..).mpr f.1,f.2⟩
  | some pair =>
    obtain ⟨n,ids⟩ := pair
    rw [h] at spec
    simp only [fits_iff,List.length_map] at spec
    obtain ⟨attained,best,len,keys⟩ := spec
    refine ⟨ok,attained,best,List.map_fst_zip (Nat.le_of_eq len.symm),?_⟩
    intro entry mem i
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
    have hi : j < ids.length := by simpa [len] using hj
    have hs : j < slots.length := by omega
    rw [List.getElem_zipWith,keys j hi i]
    simp only [List.getElem?_map,Option.map_eq_some_iff]
    constructor
    · rintro ⟨bs,f,cost,⟨s,a⟩,hit,eq⟩
      have same : slots[j]? = some s := by rw [← f.1.1,List.getElem?_map,hit]; rfl
      rw [List.getElem?_eq_getElem hs] at same
      exact ⟨bs,f,cost,a,by rw [Option.some.inj same]; exact List.mem_iff_getElem?.mpr ⟨j,hit⟩,eq⟩
    · rintro ⟨bs,f,cost,a,mem,eq⟩
      obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
      have same : slots[k]? = some slots[j] := by
        have h := congrArg (fun zs => zs[k]?) f.1.1.symm
        simpa [hit] using h
      have idx := ok.2.idxOf_getElem j hs
      obtain ⟨hk,e⟩ := List.getElem?_eq_some_iff.mp same
      rw [← e,ok.2.idxOf_getElem k hk] at idx
      exact ⟨bs,f,cost,_,idx ▸ hit,eq⟩

/-- Minimum complete assembly cost by asset ID at a direct slot. An invalid
catalog or slot request gives none. No feasible assembly gives some []. -/
def minimumById (slot : S) (required : List (Assignment.CountRule (S × Asset I D)))
    (limits : List (Assignment.Limit (S × Asset I D)))
    (objective : Assignment.Objective (S × Asset I D))
    (accept : Assembly I S D → Bool := fun _ => true) : Option (List (I × Nat)) :=
  if (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧ slot ∈ slots then
    let p := plan.forRoot root
    some (Assignment.minimumByKey p.compatible (fun b => b.2.id) (slots.map p.choices)
      (slots.idxOf slot) required limits objective (fun bs => accept (plan.joined root bs)))
  else none

theorem minimumById_spec (slot : S) (required : List (Assignment.CountRule (S × Asset I D)))
    (limits : List (Assignment.Limit (S × Asset I D)))
    (objective : Assignment.Objective (S × Asset I D)) (accept : Assembly I S D → Bool) :
    let valid := (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧ slot ∈ slots
    let fits := fun i bs => (plan.forRoot root).Fits slots bs ∧
      (∀ r ∈ required, r.accepts bs) ∧ (∀ b ∈ limits, b.measure.score bs ≤ b.maximum) ∧
      accept (plan.joined root bs) ∧ (bs.map fun b => b.2.id)[slots.idxOf slot]? = some i
    match plan.minimumById root slots slot required limits objective accept with
    | none => ¬ valid
    | some costs => valid ∧ ∀ i n, (i,n) ∈ costs ↔
        (∃ bs, fits i bs ∧ n = objective.score bs) ∧
        ∀ bs, fits i bs → n ≤ objective.score bs := by
  unfold minimumById
  dsimp only
  by_cases ok : (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧ slot ∈ slots
  · rw [ite_eq_left ok]
    refine ⟨ok,fun i n => ?_⟩
    let p := plan.forRoot root
    simpa only [fits_iff,p] using Assignment.mem_minimumByKey p.compatible (fun b => b.2.id)
      (slots.map p.choices) (slots.idxOf slot) required limits objective
      (fun bs => accept (plan.joined root bs)) i n
  · rw [ite_eq_right ok]; exact ok

section Alternatives
variable (slot : S) (required : List (Assignment.CountRule (S × Asset I D)))
    (limits : List (Assignment.Limit (S × Asset I D)))
    (objective : Assignment.Objective (S × Asset I D)) (accept : Assembly I S D → Bool)

/-- Keep one minimum-cost assembly for each feasible asset at the requested slot. -/
def assembliesById (accept : Assembly I S D → Bool := fun _ => true) :
    Option (List (I × Assembly I S D × Nat)) :=
  if (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup ∧ slot ∈ slots then
    let p := plan.forRoot root
    some ((Assignment.solutionsByKey p.compatible (fun b => b.2.id) (slots.map p.choices)
      (slots.idxOf slot) required limits objective (fun bs => accept (plan.joined root bs))).map
        fun (i,bs,n) => (i,plan.joined root bs,n))
  else none

theorem assembliesById_costs :
    (plan.assembliesById root slots slot required limits objective accept).map
      (List.map fun r => (r.1,r.2.2)) =
      plan.minimumById root slots slot required limits objective accept := by
  unfold assembliesById minimumById
  split
  · simp only [Option.map_some,List.map_map,← Assignment.solutionsByKey_costs]
    rfl
  · rfl

theorem assembliesById_sound {results : List (I × Assembly I S D × Nat)}
    (hit : plan.assembliesById root slots slot required limits objective accept = some results)
    {i : I} {parts : Assembly I S D} {n : Nat} (mem : (i,parts,n) ∈ results) :
    let fits := fun bs => (plan.forRoot root).Fits slots bs ∧
      (∀ r ∈ required, r.accepts bs) ∧ (∀ b ∈ limits, b.measure.score bs ≤ b.maximum) ∧
      accept (plan.joined root bs) ∧ (bs.map fun b => b.2.id)[slots.idxOf slot]? = some i
    parts.issues = [] ∧ parts.resolve root.id [] = some root ∧
      (parts.resolve root.id [slot]).map Asset.id = some i ∧ accept parts ∧
      (∃ bs, fits bs ∧ parts = plan.joined root bs ∧ n = objective.score bs ∧
        ∀ b ∈ bs, parts.resolve root.id [b.1] = some b.2) ∧
      ∀ other, fits other → n ≤ objective.score other := by
  unfold assembliesById at hit
  split at hit
  · rename_i valid
    cases hit
    obtain ⟨⟨_,bs,_⟩,chosen,eq⟩ := List.mem_map.mp mem
    cases eq
    let p := plan.forRoot root
    have proof := Assignment.solutionsByKey_sound p.compatible (fun b => b.2.id)
      (slots.map p.choices) (slots.idxOf slot) required limits objective
      (fun bs => accept (plan.joined root bs)) chosen
    obtain ⟨good,counts,bounds,ok,atId,score,best⟩ := proof
    have fit := (p.fits_iff ..).mp good
    have resolves := plan.joined_resolves valid.1 valid.2.1 fit
    refine ⟨plan.joined_valid valid.1 valid.2.1 fit,by simp [Assembly.resolve,Assembly.findPart,joined],
      ?_,ok,⟨bs,⟨fit,counts,bounds,ok,atId⟩,rfl,score,resolves⟩,
      fun ys h => best ys ((p.fits_iff ..).mpr h.1) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
    rw [List.getElem?_map] at atId
    obtain ⟨b,hb,eq⟩ := Option.map_eq_some_iff.mp atId
    have lt := List.idxOf_lt_length_iff.mpr valid.2.2
    have pos : slots[slots.idxOf slot]? = some slot := by
      rw [List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
    rw [← fit.1,List.getElem?_map,fit.1,hb] at pos
    have same : b.1 = slot := Option.some.inj pos
    have found := resolves b (List.mem_iff_getElem?.mpr ⟨_,hb⟩)
    rw [same] at found
    rw [found,Option.map_some,eq]
  · contradiction

end Alternatives

/-- Minimize a combined cost on direct attachments. -/
def minimizeWith (required : List (Assignment.CountRule (S × Asset I D)))
    (objective : Assignment.Objective (S × Asset I D))
    (accept : Assembly I S D → Bool := fun _ => true) : Option (Assembly I S D × Nat) :=
  plan.minimizeWithin root slots required [] objective accept

theorem minimizeWith_spec (required : List (Assignment.CountRule (S × Asset I D)))
    (objective : Assignment.Objective (S × Asset I D)) (accept : Assembly I S D → Bool) :
    let valid := (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup
    let fits := fun bs => (plan.forRoot root).Fits slots bs ∧
      (∀ r ∈ required, r.accepts bs) ∧ accept (plan.joined root bs)
    match plan.minimizeWith root slots required objective accept with
    | none => valid → ∀ bs, ¬ fits bs
    | some (parts,total) =>
      valid ∧ parts.issues = [] ∧ parts.resolve root.id [] = some root ∧ accept parts ∧
      (∃ bs, fits bs ∧ parts = plan.joined root bs ∧ total = objective.score bs ∧
        ∀ b ∈ bs, parts.resolve root.id [b.1] = some b.2) ∧
      ∀ other, fits other → total ≤ objective.score other := by
  have spec := plan.minimizeWithin_spec root slots required [] objective accept
  unfold minimizeWith
  cases h : plan.minimizeWithin root slots required [] objective accept <;>
    rw [h] at spec <;> simpa using spec

/-- Minimize per-unit shortage and excess penalties on direct attachments. -/
def balanceCounts (required : List (Assignment.CountRule (S × Asset I D)))
    (prefs : List (Assignment.CountCost (S × Asset I D)))
    (accept : Assembly I S D → Bool := fun _ => true) : Option (Assembly I S D × Nat) :=
  plan.minimizeWith root slots required (.counts prefs) accept

theorem balanceCounts_spec (required : List (Assignment.CountRule (S × Asset I D)))
    (prefs : List (Assignment.CountCost (S × Asset I D))) (accept : Assembly I S D → Bool) :
    let valid := (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup
    let fits := fun bs => (plan.forRoot root).Fits slots bs ∧
      (∀ r ∈ required, r.accepts bs) ∧ accept (plan.joined root bs)
    match plan.balanceCounts root slots required prefs accept with
    | none => valid → ∀ bs, ¬ fits bs
    | some (parts,total) =>
      valid ∧ parts.issues = [] ∧ parts.resolve root.id [] = some root ∧ accept parts ∧
      (∃ bs, fits bs ∧ parts = plan.joined root bs ∧ total = Assignment.countCost prefs bs ∧
        ∀ b ∈ bs, parts.resolve root.id [b.1] = some b.2) ∧
      ∀ other, fits other → total ≤ Assignment.countCost prefs other := by
  exact plan.minimizeWith_spec root slots required (.counts prefs) accept

inductive LimitDiagnosis (I S D R : Type) where
  | duplicateIds
  | duplicateSlots
  | impossible
  | assembled (parts : Assembly I S D)
  | conflict (labels : List R)
  deriving Repr

variable (counts : List (Assignment.CountRule (S × Asset I D)))
  (limit : R → Assignment.Limit (S × Asset I D))

/-- Identify conflicting limits while keeping the root, counts and final check fixed. -/
def diagnoseLimits (labels : List R) (accept : Assembly I S D → Bool := fun _ => true) :
    LimitDiagnosis I S D R :=
  if (plan.catalog.map Asset.id).Nodup then
    if slots.Nodup then
      let p := plan.forRoot root
      match Assignment.diagnoseLimits p.compatible (slots.map p.choices) counts limit labels
          (fun bs => accept (plan.joined root bs)) with
      | .assigned bs => .assembled (plan.joined root bs)
      | .impossible => .impossible
      | .conflict core => .conflict core
    else .duplicateSlots
  else .duplicateIds

theorem diagnoseLimits_spec (labels : List R) (accept : Assembly I S D → Bool) :
    let valid := (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup
    let fits := fun (rs : List R) bs => (plan.forRoot root).Fits slots bs ∧
      (∀ r ∈ counts, r.accepts bs) ∧
      (∀ x ∈ rs, (limit x).measure.score bs ≤ (limit x).maximum) ∧ accept (plan.joined root bs)
    let feasible := fun rs => ∃ bs, fits rs bs
    match plan.diagnoseLimits root slots counts limit labels accept with
    | .duplicateIds => ¬ (plan.catalog.map Asset.id).Nodup
    | .duplicateSlots => (plan.catalog.map Asset.id).Nodup ∧ ¬ slots.Nodup
    | .impossible => valid ∧ ¬ feasible []
    | .conflict core => valid ∧ core.Sublist labels ∧ core ≠ [] ∧ ¬ feasible labels ∧ ¬ feasible core ∧
        ∀ rs, rs.Sublist core → rs.length < core.length → feasible rs
    | .assembled parts =>
      valid ∧ parts.issues = [] ∧ parts.resolve root.id [] = some root ∧ accept parts ∧
      ∃ bs, fits labels bs ∧ parts = plan.joined root bs ∧
        ∀ b ∈ bs, parts.resolve root.id [b.1] = some b.2 := by
  unfold diagnoseLimits
  dsimp only
  by_cases ids : (plan.catalog.map Asset.id).Nodup
  case neg => rw [ite_eq_right ids]; exact ids
  rw [ite_eq_left ids]
  by_cases unique : slots.Nodup
  case neg => rw [ite_eq_right unique]; exact ⟨ids,unique⟩
  rw [ite_eq_left unique]
  let p := plan.forRoot root
  have spec := Assignment.diagnoseLimits_spec p.compatible (slots.map p.choices) counts limit labels
    (fun bs => accept (plan.joined root bs))
  cases h : Assignment.diagnoseLimits p.compatible (slots.map p.choices) counts limit labels
      (fun bs => accept (plan.joined root bs)) <;> rw [h] at spec
  · obtain ⟨valid,countsOk,bounds,ok⟩ := spec
    have fit := (p.fits_iff ..).mp valid
    exact ⟨⟨ids,unique⟩,plan.joined_valid ids unique fit,
      by simp [Assembly.resolve,Assembly.findPart,joined],ok,
      _,⟨fit,countsOk,bounds,ok⟩,rfl,plan.joined_resolves ids unique fit⟩
  · exact ⟨⟨ids,unique⟩,by simpa only [Assignment.FitsLimits,fits_iff,p] using spec⟩
  · exact ⟨⟨ids,unique⟩,by simpa only [Assignment.FitsLimits,fits_iff,p] using spec⟩

/-- Choose direct attachments and report the least costly increases to the
flexible limits. Counts, fixed limits and the assembly check remain mandatory. -/
def repairLimitsWith (charge : R → Charge) (fixed flexible : List R)
    (accept : Assembly I S D → Bool := fun _ => true) :
    Option (Assembly I S D × List (R × Nat) × Nat) :=
  if (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup then
    let p := plan.forRoot root
    (Assignment.repairLimitsWith p.compatible (slots.map p.choices) counts limit charge fixed flexible
      (fun bs => accept (plan.joined root bs))).map fun (bs,changes,total) =>
        (plan.joined root bs,changes,total)
  else none

theorem repairLimitsWith_spec (charge : R → Charge) (fixed flexible : List R)
    (accept : Assembly I S D → Bool) :
    let valid := (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup
    let fits := fun bs => (plan.forRoot root).Fits slots bs ∧
      (∀ r ∈ counts, r.accepts bs) ∧
      (∀ x ∈ fixed, (limit x).measure.score bs ≤ (limit x).maximum) ∧ accept (plan.joined root bs)
    match plan.repairLimitsWith root slots counts limit charge fixed flexible accept with
    | none => valid → ∀ bs, ¬ fits bs
    | some (parts,changes,total) =>
      valid ∧ parts.issues = [] ∧ parts.resolve root.id [] = some root ∧ accept parts ∧
      (∃ bs, fits bs ∧ parts = plan.joined root bs ∧ changes = Assignment.increases limit flexible bs ∧
        ∀ b ∈ bs, parts.resolve root.id [b.1] = some b.2) ∧
      total = (changes.map fun e => (charge e.1).cost e.2).sum ∧
      ∀ ys, fits ys → ∀ extra : R → Nat,
        (∀ x ∈ flexible, (limit x).measure.score ys ≤ (limit x).maximum + extra x) →
        total ≤ (flexible.map fun x => (charge x).cost (extra x)).sum := by
  unfold repairLimitsWith
  dsimp only
  by_cases good : (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup
  case neg =>
    rw [ite_eq_right good]
    exact fun h => (good h).elim
  rw [ite_eq_left good]
  let p := plan.forRoot root
  have spec := Assignment.repairLimitsWith_spec p.compatible (slots.map p.choices) counts limit charge
    fixed flexible (fun bs => accept (plan.joined root bs))
  cases h : Assignment.repairLimitsWith p.compatible (slots.map p.choices) counts limit charge
      fixed flexible (fun bs => accept (plan.joined root bs)) <;> rw [h] at spec
  · exact fun _ bs f => spec bs ⟨(p.fits_iff ..).mpr f.1,f.2⟩
  · rename_i result
    obtain ⟨bs,changes,total⟩ := result
    obtain ⟨⟨valid,countsOk,bounds,ok⟩,adjusted,eq,best⟩ := spec
    have fit := (p.fits_iff ..).mp valid
    exact ⟨good,plan.joined_valid good.1 good.2 fit,
      by simp [Assembly.resolve,Assembly.findPart,joined],ok,
      ⟨bs,⟨fit,countsOk,bounds,ok⟩,rfl,adjusted,plan.joined_resolves good.1 good.2 fit⟩,eq,
      fun other f => best other ⟨(p.fits_iff ..).mpr f.1,f.2⟩⟩

/-- Choose direct attachments and report the least costly increases to the
flexible limits. Counts, fixed limits and the assembly check remain mandatory. -/
def repairLimits (price : R → Nat) (fixed flexible : List R)
    (accept : Assembly I S D → Bool := fun _ => true) :
    Option (Assembly I S D × List (R × Nat) × Nat) :=
  plan.repairLimitsWith root slots counts limit (fun x => .linear (price x)) fixed flexible accept

theorem repairLimits_spec (price : R → Nat) (fixed flexible : List R)
    (accept : Assembly I S D → Bool) :
    let valid := (plan.catalog.map Asset.id).Nodup ∧ slots.Nodup
    let fits := fun bs => (plan.forRoot root).Fits slots bs ∧
      (∀ r ∈ counts, r.accepts bs) ∧
      (∀ x ∈ fixed, (limit x).measure.score bs ≤ (limit x).maximum) ∧ accept (plan.joined root bs)
    match plan.repairLimits root slots counts limit price fixed flexible accept with
    | none => valid → ∀ bs, ¬ fits bs
    | some (parts,changes,total) =>
      valid ∧ parts.issues = [] ∧ parts.resolve root.id [] = some root ∧ accept parts ∧
      (∃ bs, fits bs ∧ parts = plan.joined root bs ∧ changes = Assignment.increases limit flexible bs ∧
        ∀ b ∈ bs, parts.resolve root.id [b.1] = some b.2) ∧
      total = (changes.map fun e => e.2 * price e.1).sum ∧
      ∀ ys, fits ys → ∀ extra : R → Nat,
        (∀ x ∈ flexible, (limit x).measure.score ys ≤ (limit x).maximum + extra x) →
        total ≤ (flexible.map fun x => extra x * price x).sum := by
  exact plan.repairLimitsWith_spec root slots counts limit (fun x => .linear (price x))
    fixed flexible accept

end AssetPlan
end Gamelib
