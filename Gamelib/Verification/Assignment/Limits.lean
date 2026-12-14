import Gamelib.Core.Charge
import Gamelib.Verification.Assignment.Optimization

namespace Gamelib.Assignment

variable {A X : Type} (compatible : A → A → Bool)

section Adjustments

/-- Smallest increase that would admit this selection. -/
def Limit.excess (b : Limit A) (xs : List A) := b.measure.score xs - b.maximum

theorem Limit.excess_le_iff (b : Limit A) (xs : List A) (extra : Nat) :
    b.excess xs ≤ extra ↔ b.measure.score xs ≤ b.maximum + extra := by
  unfold excess
  omega

variable (cap : X → Limit A) (price : X → Nat) (charge : X → Charge) (flexible : List X)

/-- Report positive increases in label order, including free increases. -/
def increases (xs : List A) : List (X × Nat) :=
  flexible.filterMap fun x =>
    let n := (cap x).excess xs
    if n = 0 then none else some (x,n)

theorem mem_increases (xs : List A) (x : X) (n : Nat) :
    (x,n) ∈ increases cap flexible xs ↔ x ∈ flexible ∧ n = (cap x).excess xs ∧ 0 < n := by
  simp only [increases,List.mem_filterMap]
  constructor
  · rintro ⟨y,mem,h⟩
    split at h
    · contradiction
    · cases h
      exact ⟨mem,rfl,by omega⟩
  · rintro ⟨mem,rfl,pos⟩
    exact ⟨x,mem,by simp [Nat.ne_of_gt pos]⟩

/-- Price increases above a flexible cap. Repeated labels contribute separately. -/
def Objective.overagesWith : Objective A where
  score xs := (flexible.map fun x => (charge x).cost ((cap x).excess xs)).sum
  bound rev rows := (flexible.map fun x =>
    (charge x).cost ((cap x).measure.bound rev rows - (cap x).maximum)).sum
  lower := by
    intro rev rows xs picks
    induction flexible with
    | nil => exact Nat.le_refl _
    | cons x rest ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add ((charge x).mono
        (Nat.sub_le_sub_right ((cap x).measure.lower rev picks) _)) ih

theorem overagesWith_eq (xs : List A) :
    (Objective.overagesWith cap charge flexible).score xs =
      ((increases cap flexible xs).map fun e => (charge e.1).cost e.2).sum := by
  induction flexible with
  | nil => rfl
  | cons x rest ih =>
    by_cases zero : (cap x).excess xs = 0 <;>
      simp [Objective.overagesWith,increases,zero,(charge x).zero] at ih ⊢ <;> exact ih

theorem overagesWith_le (xs : List A) (extra : X → Nat)
    (fits : ∀ x ∈ flexible, (cap x).measure.score xs ≤ (cap x).maximum + extra x) :
    (Objective.overagesWith cap charge flexible).score xs ≤
      (flexible.map fun x => (charge x).cost (extra x)).sum := by
  induction flexible with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    rw [List.forall_mem_cons] at fits
    exact Nat.add_le_add ((charge x).mono (((cap x).excess_le_iff xs _).mpr fits.1))
      (ih fits.2)

/-- Price each unit above a flexible cap. Repeated labels contribute separately. -/
def Objective.overages : Objective A :=
  .overagesWith cap (fun x => .linear (price x)) flexible

theorem overages_eq (xs : List A) :
    (Objective.overages cap price flexible).score xs =
      ((increases cap flexible xs).map fun e => e.2 * price e.1).sum := by
  exact overagesWith_eq cap (fun x => .linear (price x)) flexible xs

theorem overages_le (xs : List A) (extra : X → Nat)
    (fits : ∀ x ∈ flexible, (cap x).measure.score xs ≤ (cap x).maximum + extra x) :
    (Objective.overages cap price flexible).score xs ≤
      (flexible.map fun x => extra x * price x).sum := by
  exact overagesWith_le cap (fun x => .linear (price x)) flexible xs extra fits

end Adjustments

section LimitRepair

variable (rows : List (List A)) (counts : List (CountRule A))
  (cap : X → Limit A) (price : X → Nat) (charge : X → Charge) (fixed flexible : List X)

/-- Keep fixed limits and minimize the total price of raising flexible ones. -/
def repairLimitsWith (accept : List A → Bool := fun _ => true) :
    Option (List A × List (X × Nat) × Nat) :=
  (minimizeWithin compatible rows counts (fixed.map cap) (.overagesWith cap charge flexible) accept).map
    fun (xs,total) => (xs,increases cap flexible xs,total)

theorem repairLimitsWith_spec (accept : List A → Bool) :
    let fits := fun xs => Valid compatible rows xs ∧ (∀ r ∈ counts, r.accepts xs) ∧
      (∀ x ∈ fixed, (cap x).measure.score xs ≤ (cap x).maximum) ∧ accept xs
    match repairLimitsWith compatible rows counts cap charge fixed flexible accept with
    | none => ∀ xs, ¬ fits xs
    | some (xs,changes,total) =>
      fits xs ∧ changes = increases cap flexible xs ∧
      total = (changes.map fun e => (charge e.1).cost e.2).sum ∧
      ∀ ys, fits ys → ∀ extra : X → Nat,
        (∀ x ∈ flexible, (cap x).measure.score ys ≤ (cap x).maximum + extra x) →
        total ≤ (flexible.map fun x => (charge x).cost (extra x)).sum := by
  have spec := minimizeWithin_spec compatible rows counts (fixed.map cap)
    (.overagesWith cap charge flexible) accept
  unfold repairLimitsWith
  dsimp only
  cases h : minimizeWithin _ _ _ _ _ _ <;> rw [h] at spec
  · simpa using spec
  · rename_i result
    obtain ⟨xs,total⟩ := result
    obtain ⟨ok,eq,best⟩ := spec
    refine ⟨by simpa using ok,rfl,eq.trans (overagesWith_eq ..),?_⟩
    intro ys valid extra fits
    exact Nat.le_trans (best ys (by simpa using valid)) (overagesWith_le _ _ _ _ _ fits)

/-- Keep fixed limits and minimize the total price of raising flexible ones. -/
def repairLimits (accept : List A → Bool := fun _ => true) :
    Option (List A × List (X × Nat) × Nat) :=
  repairLimitsWith compatible rows counts cap (fun x => .linear (price x)) fixed flexible accept

theorem repairLimits_spec (accept : List A → Bool) :
    let fits := fun xs => Valid compatible rows xs ∧ (∀ r ∈ counts, r.accepts xs) ∧
      (∀ x ∈ fixed, (cap x).measure.score xs ≤ (cap x).maximum) ∧ accept xs
    match repairLimits compatible rows counts cap price fixed flexible accept with
    | none => ∀ xs, ¬ fits xs
    | some (xs,changes,total) =>
      fits xs ∧ changes = increases cap flexible xs ∧
      total = (changes.map fun e => e.2 * price e.1).sum ∧
      ∀ ys, fits ys → ∀ extra : X → Nat,
        (∀ x ∈ flexible, (cap x).measure.score ys ≤ (cap x).maximum + extra x) →
        total ≤ (flexible.map fun x => extra x * price x).sum := by
  exact repairLimitsWith_spec compatible rows counts cap (fun x => .linear (price x))
    fixed flexible accept

end LimitRepair

section Limits

variable (rows : List (List A)) (required : List (CountRule A))
  (limit : X → Limit A) (labels : List X) (accept : List A → Bool)

inductive LimitDiagnosis (A X : Type) where
  | assigned (choices : List A)
  | impossible
  | conflict (core : List X)
  deriving Repr

def FitsLimits (xs : List A) : Prop :=
  Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧
    (∀ x ∈ labels, (limit x).measure.score xs ≤ (limit x).maximum) ∧ accept xs

private def tryLimits :=
  (minimizeWithin compatible rows required (labels.map limit) (.ofScore fun _ => 0) accept).map
    Prod.fst

private theorem tryLimits_spec :
    match tryLimits compatible rows required limit labels accept with
    | some xs => FitsLimits compatible rows required limit labels accept xs
    | none => ¬ ∃ xs, FitsLimits compatible rows required limit labels accept xs := by
  have spec := minimizeWithin_spec compatible rows required (labels.map limit)
    (.ofScore fun _ => 0) accept
  unfold tryLimits
  cases h : minimizeWithin _ _ _ _ _ _ <;> rw [h] at spec
  · simpa [FitsLimits] using spec
  · simpa [FitsLimits] using spec.1

/-- Keep counts, compatibility and the final check fixed. Return one feasible
assignment or isolate a deletion-minimal conflict among the named limits. -/
def diagnoseLimits (accept : List A → Bool := fun _ => true) : LimitDiagnosis A X :=
  let attempt := fun rs => tryLimits compatible rows required limit rs accept
  match attempt labels with
  | some xs => .assigned xs
  | none =>
    let core := isolate (fun rs => (attempt rs).isSome) labels
    if core.isEmpty then .impossible else .conflict core

theorem diagnoseLimits_spec :
    let feasible := fun rs => ∃ xs, FitsLimits compatible rows required limit rs accept xs
    match diagnoseLimits compatible rows required limit labels accept with
    | .assigned xs => FitsLimits compatible rows required limit labels accept xs
    | .impossible => ¬ feasible []
    | .conflict core => core.Sublist labels ∧ core ≠ [] ∧ ¬ feasible labels ∧ ¬ feasible core ∧
        ∀ rs, rs.Sublist core → rs.length < core.length → feasible rs := by
  let feasible := fun rs => ∃ xs, FitsLimits compatible rows required limit rs accept xs
  let test := fun rs => (tryLimits compatible rows required limit rs accept).isSome
  have check : ∀ rs, test rs ↔ feasible rs := by
    intro rs
    have spec := tryLimits_spec compatible rows required limit rs accept
    unfold test
    cases h : tryLimits _ _ _ _ _ _ <;> rw [h] at spec
    · exact iff_of_false (by simp) spec
    · exact iff_of_true rfl ⟨_,spec⟩
  have down : ∀ {xs ys}, ys.Sublist xs → feasible xs → feasible ys := by
    rintro xs ys sub ⟨bs,valid,counts,bounds,ok⟩
    exact ⟨bs,valid,counts,fun r mem => bounds r (sub.subset mem),ok⟩
  have result := tryLimits_spec compatible rows required limit labels accept
  unfold diagnoseLimits
  dsimp only
  cases h : tryLimits compatible rows required limit labels accept <;> rw [h] at result
  · obtain ⟨sub,no,smaller⟩ := isolate_spec test feasible check down labels result
    change ¬ feasible (isolate test labels) at no
    generalize eq : isolate test labels = core at sub no smaller ⊢
    cases core with
    | nil => exact no
    | cons r rs => exact ⟨sub,List.cons_ne_nil _ _,result,no,smaller⟩
  · exact result

end Limits

end Gamelib.Assignment
