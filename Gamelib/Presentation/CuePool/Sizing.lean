import Gamelib.Core.Threshold.Pairs
import Gamelib.Presentation.CuePool.Choice

/-! Minimize one pool limit or enumerate tradeoffs between two limits. -/

namespace Gamelib.CuePlan

variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I) (through : Nat)

section Sizing

variable (target : CuePool E C I) (others : List (CuePool E C I))
  (base offers : Timeline Nat (Cue E C I))

private def fitsAt (n : Nat) :=
  plan.canChooseCuesWithPools through id (target.withLimit n :: others) base offers

private theorem fitsAt_iff (n : Nat) :
    plan.fitsAt through target others base offers n ↔
      ∃ xs, plan.FitsPools through id others base offers xs ∧ target.peak (base ++ xs) ≤ n := by
  rw [fitsAt,canChooseCuesWithPools_iff]
  simp only [FitsPools,List.forall_mem_cons,id_eq,CuePool.fits_withLimit]
  grind

/-- Minimize peak demand on one pool while enforcing all other limits, then
minimize the number of additions at that peak. Return the total capacity needed. -/
def minimumPool? : Option (Nat × Timeline Nat (Cue E C I)) := do
  let low := target.peak base
  let high := target.peak (base ++ offers)
  let extra ← Threshold.find? (fun k => plan.fitsAt through target others base offers (low+k))
    (high-low)
  let n := low + extra
  let xs ← plan.chooseCues? through (target.withLimit n :: others) base offers
  return (n,xs)

theorem minimumPool_spec :
    let valid := plan.FitsPools through id others base offers
    match plan.minimumPool? through target others base offers with
    | none => ¬ ∃ xs, valid xs
    | some (n,xs) => valid xs ∧ target.peak (base ++ xs) = n ∧
        (∀ ys, valid ys → n ≤ target.peak (base ++ ys)) ∧
        (∀ ys, valid ys → target.peak (base ++ ys) ≤ n → xs.length ≤ ys.length) := by
  let valid := plan.FitsPools through id others base offers
  let low := target.peak base
  let high := target.peak (base ++ offers)
  let test := fun k => plan.fitsAt through target others base offers (low+k)
  let feasible := fun k => ∃ xs, valid xs ∧ target.peak (base ++ xs) ≤ low+k
  have check (k) : test k ↔ feasible k := plan.fitsAt_iff through target others base offers _
  have mono {a b : Nat} (ok : feasible a) (le : a ≤ b) : feasible b := by
    obtain ⟨xs,m,cap⟩ := ok
    exact ⟨xs,m,Nat.le_trans cap (Nat.add_le_add_left le _)⟩
  have lower (ys) : low ≤ target.peak (base ++ ys) :=
    target.peak_sublist (List.prefix_append base ys).sublist
  have h := Threshold.find_spec test feasible check mono (high-low)
  unfold minimumPool?
  dsimp only
  cases hit : Threshold.find? test (high-low) with
  | none =>
    rw [hit] at h
    rintro ⟨ys,m⟩
    have upper : target.peak (base ++ ys) ≤ high := target.peak_sublist (m.1.append_left base)
    exact h _ (Nat.le_refl _) ⟨ys,m,by omega⟩
  | some k =>
    rw [hit] at h
    obtain ⟨⟨zs,mz,cap⟩,_,least⟩ := h
    have best (ys) (m : valid ys) : low+k ≤ target.peak (base ++ ys) := by
      have := lower ys
      have := least (target.peak (base ++ ys)-low) ⟨ys,m,by omega⟩
      omega
    have spec := plan.chooseCues_spec through (target.withLimit (low+k) :: others) base offers
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases eq : plan.chooseCues? through (target.withLimit (low+k) :: others) base offers with
    | none =>
      rw [eq] at spec
      exact False.elim (spec zs mz.1 mz.2.1
        (List.forall_mem_cons.mpr ⟨(target.fits_withLimit _ _).mpr cap,mz.2.2⟩))
    | some xs =>
      rw [eq] at spec
      obtain ⟨sub,pass,fits,shortest⟩ := spec
      obtain ⟨bound,rest⟩ := List.forall_mem_cons.mp fits
      have ok : valid xs := ⟨sub,pass,rest⟩
      exact ⟨ok,Nat.le_antisymm ((target.fits_withLimit _ _).mp bound) (best xs ok),best,
        fun ys m le => shortest ys m.1 m.2.1 (List.forall_mem_cons.mpr
          ⟨(target.fits_withLimit _ _).mpr le,m.2.2⟩)⟩

/-- Minimize additional capacity above the current limit. Among ties, prefer
fewer new outputs even if a longer schedule has a lower peak. -/
def poolIncrease? : Option (Nat × Timeline Nat (Cue E C I)) :=
  match plan.chooseCues? through (target :: others) base offers with
  | some xs => some (0,xs)
  | none => (plan.minimumPool? through target others base offers).map
      fun (n,xs) => (n - target.capacity.limit,xs)

theorem poolIncrease_spec :
    let valid := plan.FitsPools through id others base offers
    let need := fun xs => target.peak (base ++ xs) - target.capacity.limit
    match plan.poolIncrease? through target others base offers with
    | none => ¬ ∃ xs, valid xs
    | some (n,xs) => valid xs ∧ need xs = n ∧
        (∀ ys, valid ys → n ≤ need ys) ∧
        (∀ ys, valid ys → need ys ≤ n → xs.length ≤ ys.length) := by
  let valid := plan.FitsPools through id others base offers
  have spec := plan.chooseCues_spec through (target :: others) base offers
  unfold poolIncrease?
  cases hit : plan.chooseCues? through (target :: others) base offers with
  | some xs =>
    rw [hit] at spec
    obtain ⟨sub,pass,fits,shortest⟩ := spec
    obtain ⟨bound,rest⟩ := List.forall_mem_cons.mp fits
    have le : target.peak (base ++ xs) ≤ target.capacity.limit := of_decide_eq_true bound
    refine ⟨⟨sub,pass,rest⟩,Nat.sub_eq_zero_of_le le,fun _ _ => Nat.zero_le _,?_⟩
    intro ys ok cost
    exact shortest ys ok.1 ok.2.1 (List.forall_mem_cons.mpr
      ⟨decide_eq_true (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero cost)),ok.2.2⟩)
  | none =>
    rw [hit] at spec
    have high (xs) (ok : valid xs) : target.capacity.limit < target.peak (base ++ xs) :=
      Nat.lt_of_not_ge fun le => spec xs ok.1 ok.2.1
        (List.forall_mem_cons.mpr ⟨decide_eq_true le,ok.2.2⟩)
    have h := plan.minimumPool_spec through target others base offers
    dsimp only at h ⊢
    cases eq : plan.minimumPool? through target others base offers with
    | none => rw [eq] at h; exact h
    | some pair =>
      obtain ⟨n,xs⟩ := pair
      rw [eq] at h
      obtain ⟨ok,peak,best,shortest⟩ := h
      refine ⟨ok,congrArg (· - target.capacity.limit) peak,
        fun ys m => Nat.sub_le_sub_right (best ys m) _,?_⟩
      intro ys m cost
      have := high xs ok
      exact shortest ys m (by omega)

end Sizing

section Tradeoffs

variable (left right : CuePool E C I) (others : List (CuePool E C I))
  (base offers : Timeline Nat (Cue E C I))

private def pairPass (x y : Nat) :=
  plan.canChooseCuesWithPools through id (left.expand x :: right.expand y :: others) base offers

private theorem pairPass_iff (x y : Nat) :
    plan.pairPass through left right others base offers x y ↔
      ∃ xs, plan.FitsPools through id others base offers xs ∧
        left.increase (base ++ xs) ≤ x ∧ right.increase (base ++ xs) ≤ y := by
  rw [pairPass,canChooseCuesWithPools_iff]
  simp only [FitsPools,List.forall_mem_cons,id_eq,CuePool.fits_expand]
  grind

/-- All Pareto-minimal increases to two pool limits, in ascending order of the
first increase. The limits of other pools remain fixed. -/
def poolFrontier :=
  Threshold.minimalPairsFrom (plan.pairPass through left right others base offers)
    (right.increase base) (left.increase (base ++ offers)) (right.increase (base ++ offers))

theorem poolFrontier_spec :
    let pairs := plan.poolFrontier through left right others base offers
    let valid := plan.FitsPools through id others base offers
    pairs.Pairwise (fun p q => p.1 < q.1) ∧
    ∀ x y, (x,y) ∈ pairs ↔
      (∃ xs, valid xs ∧ left.increase (base ++ xs) = x ∧ right.increase (base ++ xs) = y) ∧
      ∀ ys, valid ys → left.increase (base ++ ys) ≤ x → right.increase (base ++ ys) ≤ y →
        left.increase (base ++ ys) = x ∧ right.increase (base ++ ys) = y := by
  let pass := plan.pairPass through left right others base offers
  let valid := plan.FitsPools through id others base offers
  have check := plan.pairPass_iff through left right others base offers
  have mono {x y a b : Nat} (hx : x ≤ a) (hy : y ≤ b) (hit : pass x y) : pass a b := by
    obtain ⟨xs,v,l,r⟩ := (check _ _).mp hit
    exact (check _ _).mpr ⟨xs,v,Nat.le_trans l hx,Nat.le_trans r hy⟩
  obtain ⟨sorted,mem⟩ := Threshold.minimalPairsFrom_spec pass mono (right.increase base)
    (left.increase (base ++ offers)) (right.increase (base ++ offers))
  refine ⟨sorted,?_⟩
  intro x y
  rw [poolFrontier,mem]
  constructor
  · rintro ⟨_,_,_,ok,best⟩
    have optimal (ys) (v : valid ys) (l : left.increase (base ++ ys) ≤ x)
        (r : right.increase (base ++ ys) ≤ y) :=
      best _ _ l (right.increase_sublist (List.prefix_append base ys).sublist) r
        ((check _ _).mpr ⟨ys,v,Nat.le_refl _,Nat.le_refl _⟩)
    obtain ⟨xs,v,l,r⟩ := (check _ _).mp ok
    exact ⟨⟨xs,v,optimal xs v l r⟩,optimal⟩
  · rintro ⟨⟨xs,v,rfl,rfl⟩,best⟩
    have sub := v.1.append_left base
    refine ⟨left.increase_sublist sub,right.increase_sublist (List.prefix_append base xs).sublist,
      right.increase_sublist sub,(check _ _).mpr ⟨xs,v,Nat.le_refl _,Nat.le_refl _⟩,?_⟩
    intro a b ha _ hb ok
    obtain ⟨ys,m,l,r⟩ := (check _ _).mp ok
    obtain ⟨ll,rr⟩ := best ys m (Nat.le_trans l ha) (Nat.le_trans r hb)
    omega

/-- Every valid choice has a frontier point that costs no more in either pool. -/
theorem poolFrontier_covers (xs : Timeline Nat (Cue E C I))
    (valid : plan.FitsPools through id others base offers xs) :
    ∃ p ∈ plan.poolFrontier through left right others base offers,
      p.1 ≤ left.increase (base ++ xs) ∧ p.2 ≤ right.increase (base ++ xs) := by
  let a := fun ys => left.increase (base ++ ys)
  let b := fun ys => right.increase (base ++ ys)
  by_cases better : ∃ ys, plan.FitsPools through id others base offers ys ∧
      a ys ≤ a xs ∧ b ys ≤ b xs ∧ a ys + b ys < a xs + b xs
  · obtain ⟨ys,ok,l,r,lt⟩ := better
    obtain ⟨p,m,hl,hr⟩ := poolFrontier_covers ys ok
    exact ⟨p,m,Nat.le_trans hl l,Nat.le_trans hr r⟩
  refine ⟨(a xs,b xs),((plan.poolFrontier_spec through left right others base offers).2 _ _).mpr
    ⟨⟨xs,valid,rfl,rfl⟩,?_⟩,Nat.le_refl _,Nat.le_refl _⟩
  intro ys ok l r
  have no : ¬ a ys + b ys < a xs + b xs := fun lt => better ⟨ys,ok,l,r,lt⟩
  change a ys ≤ a xs at l
  change b ys ≤ b xs at r
  change a ys = a xs ∧ b ys = b xs
  omega
termination_by left.increase (base ++ xs) + right.increase (base ++ xs)
decreasing_by exact lt

theorem poolFrontier_empty :
    plan.poolFrontier through left right others base offers = [] ↔
      ¬ ∃ xs, plan.FitsPools through id others base offers xs := by
  constructor
  · rintro empty ⟨xs,ok⟩
    obtain ⟨p,m,_⟩ := plan.poolFrontier_covers through left right others base offers xs ok
    simp [empty] at m
  · intro no
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨x,y⟩ mem
    obtain ⟨xs,valid,_⟩ :=
      (((plan.poolFrontier_spec through left right others base offers).2 x y).mp mem).1
    exact no ⟨xs,valid⟩

/-- Choose a shortest schedule under the two specified increases. -/
def poolChoice? (pair : Nat × Nat) :=
  plan.chooseCues? through (left.expand pair.1 :: right.expand pair.2 :: others) base offers

/-- Once the frontier is available, compare the two budgets with its rows
without running another schedule search. -/
theorem poolChoice_iff (x y : Nat) :
    (plan.poolChoice? through left right others base offers (x,y)).isSome ↔
      (plan.poolFrontier through left right others base offers).any
        (fun p => p.1 ≤ x && p.2 ≤ y) := by
  have h := plan.chooseCues_spec through (left.expand x :: right.expand y :: others) base offers
  rw [List.any_eq_true]
  unfold poolChoice?
  dsimp only
  cases hit : plan.chooseCues? through (left.expand x :: right.expand y :: others) base offers with
  | none =>
    rw [hit] at h
    refine iff_of_false (by simp) ?_
    rintro ⟨⟨a,b⟩,mem,le⟩
    obtain ⟨ys,ok,l,r⟩ :=
      (((plan.poolFrontier_spec through left right others base offers).2 a b).mp mem).1
    apply h ys ok.1 ok.2.1
    simp only [List.forall_mem_cons,CuePool.fits_expand,l,r]
    simp only [Bool.and_eq_true,decide_eq_true_eq] at le
    exact ⟨le.1,le.2,ok.2.2⟩
  | some xs =>
    rw [hit] at h
    obtain ⟨m,pass,fits,_⟩ := h
    simp only [List.forall_mem_cons,CuePool.fits_expand] at fits
    obtain ⟨p,mem,l,r⟩ := plan.poolFrontier_covers through left right others base offers xs
      ⟨m,pass,fits.2.2⟩
    exact iff_of_true rfl ⟨p,mem,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (Nat.le_trans l fits.1),decide_eq_true (Nat.le_trans r fits.2.1)⟩⟩

theorem poolChoice_spec {x y : Nat}
    (mem : (x,y) ∈ plan.poolFrontier through left right others base offers) :
    let valid := plan.FitsPools through id others base offers
    match plan.poolChoice? through left right others base offers (x,y) with
    | none => False
    | some xs => valid xs ∧ left.increase (base ++ xs) = x ∧ right.increase (base ++ xs) = y ∧
        ∀ ys, valid ys → left.increase (base ++ ys) ≤ x → right.increase (base ++ ys) ≤ y →
          xs.length ≤ ys.length := by
  obtain ⟨⟨ys,v,hl,hr⟩,best⟩ :=
    ((plan.poolFrontier_spec through left right others base offers).2 x y).mp mem
  have h := plan.chooseCues_spec through (left.expand x :: right.expand y :: others) base offers
  unfold poolChoice?
  dsimp only
  cases hit : plan.chooseCues? through (left.expand x :: right.expand y :: others) base offers with
  | none =>
    rw [hit] at h
    exact h ys v.1 v.2.1 (by simp only [List.forall_mem_cons,CuePool.fits_expand,hl,hr]
                             exact ⟨Nat.le_refl _,Nat.le_refl _,v.2.2⟩)
  | some xs =>
    rw [hit] at h
    obtain ⟨m,pass,fits,shortest⟩ := h
    simp only [List.forall_mem_cons,CuePool.fits_expand] at fits
    have valid : plan.FitsPools through id others base offers xs := ⟨m,pass,fits.2.2⟩
    obtain ⟨l,r⟩ := best xs valid fits.1 fits.2.1
    refine ⟨valid,l,r,?_⟩
    intro zs ok a b
    apply shortest zs ok.1 ok.2.1
    simp only [List.forall_mem_cons,CuePool.fits_expand]
    exact ⟨a,b,ok.2.2⟩

end Tradeoffs

end Gamelib.CuePlan
