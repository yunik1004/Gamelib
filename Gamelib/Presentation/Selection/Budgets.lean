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
