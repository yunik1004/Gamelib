import Gamelib.Verification.Assignment.Basic
import Gamelib.Verification.Assignment.Constraints
import Gamelib.Verification.Assignment.Optimization

namespace Gamelib.Assignment
variable {A : Type} (compatible : A → A → Bool)

/-- Explain the cost of imposing a set of requests on an existing problem. -/
inductive CostImpact (A R : Type) where
  | impossible
  | conflict (core : List R)
  | priced (baseline : Nat) (choices : List A) (total : Nat) (core : List R)
  deriving Repr, DecidableEq

section Impact
variable {R : Type} (run : List R → Option (List A × Nat))
  (fits : List R → List A → Prop) (score : List A → Nat)

private def compareUsing (feasible : List R → Bool) (cheaper : Nat → List R → Bool)
    (requests : List R) : CostImpact A R :=
  match run [] with
  | none => .impossible
  | some (ys,base) =>
    if requests.isEmpty then .priced base ys base [] else
    match run requests with
    | none => .conflict (isolate feasible requests)
    | some (xs,n) =>
      let core := if n ≤ base then []
        else isolate (cheaper n) requests
      .priced base xs n core

/-- A nonempty core forces the full increase or prevents every solution.
If the price stays the same there is no need to search for a core. -/
def compareCosts (requests : List R) : CostImpact A R :=
  compareUsing run (fun rs => (run rs).isSome)
    (fun n rs => (run rs).any fun pair => pair.2 < n) requests

def CostImpact.Spec (requests : List R) : CostImpact A R → Prop
  | .impossible => ∀ xs, ¬ fits [] xs
  | .conflict core =>
    (∃ xs, fits [] xs) ∧ (∀ xs, ¬ fits requests xs) ∧ core.Sublist requests ∧
    (∀ xs, ¬ fits core xs) ∧
      ∀ rs, rs.Sublist core → rs.length < core.length → ∃ xs, fits rs xs
  | .priced base xs n core =>
    (∃ ys, fits [] ys ∧ score ys = base) ∧ (∀ ys, fits [] ys → base ≤ score ys) ∧
    fits requests xs ∧ score xs = n ∧ base ≤ n ∧ (∀ ys, fits requests ys → n ≤ score ys) ∧
    core.Sublist requests ∧ (core = [] ↔ base = n) ∧ (∀ ys, fits core ys → n ≤ score ys) ∧
      ∀ rs, rs.Sublist core → rs.length < core.length → ∃ ys, fits rs ys ∧ score ys < n

theorem compareCosts_spec
    (correct : ∀ rs, match run rs with
      | none => ∀ xs, ¬ fits rs xs
      | some (xs,n) => fits rs xs ∧ n = score xs ∧ ∀ ys, fits rs ys → n ≤ score ys)
    (down : ∀ {rs ss xs}, ss.Sublist rs → fits rs xs → fits ss xs) (requests : List R) :
    CostImpact.Spec fits score requests (compareCosts run requests) := by
  unfold compareCosts compareUsing
  have initial := correct []
  cases b : run [] with
  | none => rw [b] at initial; exact initial
  | some pair =>
    obtain ⟨ys,base⟩ := pair
    rw [b] at initial
    obtain ⟨start,eq,least⟩ := initial
    simp only [List.isEmpty_iff]
    by_cases empty : requests = []
    · rw [ite_eq_left empty,empty,CostImpact.Spec]
      exact ⟨⟨ys,start,eq.symm⟩,least,start,eq.symm,Nat.le_refl _,least,
        List.nil_sublist _,by simp,least,by simp⟩
    rw [ite_eq_right empty]
    have final := correct requests
    cases h : run requests with
    | none =>
      rw [h] at final
      have check (rs : List R) : (run rs).isSome ↔ ∃ xs, fits rs xs := by
        have spec := correct rs
        cases hit : run rs with
        | none => rw [hit] at spec; simp [spec]
        | some p =>
          obtain ⟨xs,n⟩ := p
          rw [hit] at spec
          exact iff_of_true rfl ⟨xs,spec.1⟩
      have isolated := isolate_spec _ _ check
        (fun sub ⟨xs,ok⟩ => ⟨xs,down sub ok⟩) requests (by simp [final])
      exact ⟨⟨ys,start⟩,final,isolated.1,fun xs ok => isolated.2.1 ⟨xs,ok⟩,isolated.2.2⟩
    | some result =>
      obtain ⟨xs,n⟩ := result
      rw [h] at final
      obtain ⟨ok,cost,best⟩ := final
      have le : base ≤ n := cost ▸ least xs (down (List.nil_sublist _) ok)
      rw [CostImpact.Spec]
      refine ⟨⟨ys,start,eq.symm⟩,least,ok,cost.symm,le,best,?_⟩
      split
      · rename_i same
        have e := Nat.le_antisymm le same
        exact ⟨List.nil_sublist _,by simp [e],e ▸ least,by simp⟩
      · rename_i raised
        have check (rs : List R) : (run rs).any (fun pair => pair.2 < n) ↔
            ∃ zs, fits rs zs ∧ score zs < n := by
          have spec := correct rs
          cases hit : run rs with
          | none => rw [hit] at spec; simp [spec]
          | some p =>
            obtain ⟨zs,m⟩ := p
            rw [hit] at spec
            simp only [Option.any_some,decide_eq_true_eq]
            exact ⟨fun lt => ⟨zs,spec.1,spec.2.1 ▸ lt⟩,
              fun ⟨ws,v,lt⟩ => Nat.lt_of_le_of_lt (spec.2.2 ws v) lt⟩
        have isolated := isolate_spec _ _ check
          (fun sub ⟨zs,v,lt⟩ => ⟨zs,down sub v,lt⟩) requests
          (fun ⟨zs,v,lt⟩ => Nat.not_lt_of_ge (best zs v) lt)
        refine ⟨isolated.1,?_,fun zs v => Nat.le_of_not_lt fun lt => isolated.2.1 ⟨zs,v,lt⟩,
          isolated.2.2⟩
        constructor
        · intro empty
          have bad := isolated.2.1
          rw [empty] at bad
          exact (bad ⟨ys,start,by omega⟩).elim
        · omega

end Impact

section Bounded
variable {R : Type}
    (optimize : List (Limit A) → Objective A → List R → Option (List A × Nat))
    (limits : List (Limit A)) (objective : Objective A)

/-- Use feasibility checks to isolate conflicts and price increases. The
optimizer must enforce all supplied limits and minimize the supplied score. -/
def compareWithin (requests : List R) : CostImpact A R :=
  let feasible := fun caps rs => (optimize caps (.ofScore fun _ => 0) rs).isSome
  compareUsing (optimize limits objective) (feasible limits)
    (fun n rs => n != 0 && feasible (⟨objective,n-1⟩ :: limits) rs) requests

variable (fits : List (Limit A) → List R → List A → Prop)

def Optimizes : Prop :=
  ∀ caps price rs, match optimize caps price rs with
    | none => ∀ xs, ¬ fits caps rs xs
    | some (xs,n) => fits caps rs xs ∧ n = price.score xs ∧
        ∀ ys, fits caps rs ys → n ≤ price.score ys

private theorem possible_iff (correct : Optimizes optimize fits)
    (caps : List (Limit A)) (price : Objective A) (rs : List R) :
    (optimize caps price rs).isSome ↔ ∃ xs, fits caps rs xs := by
  have spec := correct caps price rs
  cases h : optimize caps price rs with
  | none => rw [h] at spec; simp [spec]
  | some pair =>
    obtain ⟨xs,n⟩ := pair
    rw [h] at spec
    exact iff_of_true rfl ⟨xs,spec.1⟩

theorem compareWithin_eq (correct : Optimizes optimize fits)
    (cap : ∀ n rs xs, fits (⟨objective,n⟩ :: limits) rs xs ↔
      fits limits rs xs ∧ objective.score xs ≤ n) (requests : List R) :
    compareWithin optimize limits objective requests =
      compareCosts (optimize limits objective) requests := by
  let zero : Objective A := .ofScore fun _ => 0
  have possible (rs : List R) : (optimize limits zero rs).isSome =
      (optimize limits objective rs).isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [possible_iff optimize fits correct,possible_iff optimize fits correct]
  have cheaper (n : Nat) (rs : List R) :
      (n != 0 && (optimize (⟨objective,n-1⟩ :: limits) zero rs).isSome) =
        (optimize limits objective rs).any (fun p => p.2 < n) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,possible_iff optimize fits correct]
    have spec := correct limits objective rs
    cases h : optimize limits objective rs with
    | none =>
      rw [h] at spec
      simp [cap,spec]
    | some pair =>
      obtain ⟨xs,m⟩ := pair
      rw [h] at spec
      simp only [cap,bne_iff_ne,Option.any_some,decide_eq_true_eq]
      constructor
      · rintro ⟨_,ys,ok,le⟩
        have := spec.2.2 ys ok
        omega
      · intro lt
        exact ⟨by omega,xs,spec.1,by rw [← spec.2.1]; omega⟩
  unfold compareWithin compareCosts
  dsimp only
  rw [funext possible,funext fun n => funext (cheaper n)]

theorem compareWithin_spec (correct : Optimizes optimize fits)
    (cap : ∀ n rs xs, fits (⟨objective,n⟩ :: limits) rs xs ↔
      fits limits rs xs ∧ objective.score xs ≤ n)
    (down : ∀ {rs ss xs}, ss.Sublist rs → fits limits rs xs → fits limits ss xs)
    (requests : List R) :
    CostImpact.Spec (fits limits) objective.score requests
      (compareWithin optimize limits objective requests) := by
  rw [compareWithin_eq optimize limits objective fits correct cap]
  exact compareCosts_spec _ _ _ (correct limits objective) down requests

end Bounded

section Requests
variable {R : Type} (rule : R → Restriction A) (required : List (CountRule A))
    (limits : List (Limit A)) (objective : Objective A) (accept : List A → Bool)

private def restrictedMinimum (rows : List (List A)) : List R → Option (List A × Nat)
  | [] => minimizeWithin compatible rows required limits objective accept
  | r :: rs =>
    if (rule r).row < rows.length then
      restrictedMinimum (rows.modify (rule r).row (List.filter (rule r).accepts)) rs
    else none

/-- Price simultaneous row restrictions. An invalid row gives none. -/
def requestCost (rows : List (List A)) (requests : List R)
    (accept : List A → Bool := fun _ => true) : Option (CostImpact A R) :=
  if requests.all (fun r => (rule r).row < rows.length) then
    some (compareWithin (fun caps price =>
      restrictedMinimum compatible rule required caps price accept rows) limits objective requests)
  else none

theorem requestCost_spec (rows : List (List A)) (requests : List R) :
    let valid := ∀ r ∈ requests, (rule r).row < rows.length
    let fits := fun rs xs => ValidWith compatible rule rows rs xs ∧
      (∀ r ∈ required, r.accepts xs) ∧ (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) ∧ accept xs
    match requestCost compatible rule required limits objective rows requests accept with
    | none => ¬ valid
    | some result => valid ∧ CostImpact.Spec fits objective.score requests result := by
  unfold requestCost
  simp only [List.all_eq_true,decide_eq_true_eq]
  by_cases valid : ∀ r ∈ requests, (rule r).row < rows.length
  case neg => rw [ite_eq_right valid]; exact valid
  rw [ite_eq_left valid]
  let fits := fun (caps : List (Limit A)) rs xs => ValidWith compatible rule rows rs xs ∧
    (∀ r ∈ required, r.accepts xs) ∧ (∀ b ∈ caps, b.measure.score xs ≤ b.maximum) ∧ accept xs
  refine ⟨valid,compareWithin_spec _ limits objective fits ?_ ?_ ?_ _⟩
  · intro limits objective rs
    dsimp only [fits]
    clear fits
    clear valid
    induction rs generalizing rows with
    | nil =>
      have spec := minimizeWithin_spec compatible rows required limits objective accept
      rw [restrictedMinimum]
      cases h : minimizeWithin compatible rows required limits objective accept with
      | none => rw [h] at spec; simpa [ValidWith] using spec
      | some pair =>
        obtain ⟨xs,n⟩ := pair
        rw [h] at spec
        simpa [ValidWith] using spec
    | cons r rs ih =>
      rw [restrictedMinimum]
      by_cases lt : (rule r).row < rows.length
      · rw [ite_eq_left lt]
        simp only [validWith_cons compatible rule rows r rs _ lt]
        exact ih _
      · rw [ite_eq_right lt]
        intro xs ok
        obtain ⟨x,hit,_⟩ := ok.1.2 r (by simp)
        exact lt (by rw [← ok.1.1.1.length_eq]; exact (List.getElem?_eq_some_iff.mp hit).choose)
  · intros; simp only [fits,List.forall_mem_cons]; grind
  · exact fun sub h => ⟨⟨h.1.1,fun r mem => h.1.2 r (sub.subset mem)⟩,h.2⟩

end Requests

end Gamelib.Assignment
