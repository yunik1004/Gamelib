import Gamelib.Presentation.CueCompletion
import Gamelib.Time.Capacity
import Gamelib.Verification.Assignment.Basic

namespace Gamelib

/-- One pool of concurrent resources. Duration zero skips a cue in this pool. -/
structure CuePool (E C I : Type) where
  capacity : Capacity (Cue E C I)
  duration : Cue E C I → Nat

variable {E C I : Type}

namespace CuePool

variable (pool : CuePool E C I) (trace : Timeline Nat (Cue E C I))

/-- Reserve the half-open interval starting at each cue. Keep repeated occurrences. -/
def bookings : List (Booking Unit (Cue E C I)) :=
  trace.filterMap fun x =>
    match pool.duration x.event with
    | 0 => none
    | n+1 => some ⟨(),x.event,⟨x.atTime,x.atTime+(n+1),by omega⟩⟩

def loadAt (t : Nat) := pool.capacity.loadAt () (pool.bookings trace) t

/-- Each occurrence contributes its cost from its start until its exclusive end. -/
theorem loadAt_eq (t : Nat) :
    pool.loadAt trace t = (trace.map fun x =>
      if x.atTime ≤ t ∧ t < x.atTime + pool.duration x.event
      then pool.capacity.cost x.event else 0).sum := by
  unfold loadAt Capacity.loadAt Capacity.load Capacity.activeAt bookings
  induction trace with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons,List.map_cons,List.sum_cons]
    cases h : pool.duration x.event with
    | zero => simpa [show ¬ (x.atTime ≤ t ∧ t < x.atTime) by omega] using ih
    | succ n =>
      by_cases active : x.atTime ≤ t ∧ t < x.atTime + (n+1)
      · simp [Window.active,active.1,active.2] at ih ⊢; exact ih
      · simp [Window.active,active] at ih ⊢; exact ih

def fits := decide (pool.capacity.peak () (pool.bookings trace) ≤ pool.capacity.limit)

theorem fits_iff : pool.fits trace ↔ ∀ t, pool.loadAt trace t ≤ pool.capacity.limit := by
  rw [fits,decide_eq_true_eq,Capacity.peak_le_iff,Capacity.overloads_iff]
  rfl

theorem fits_sublist {xs ys : Timeline Nat (Cue E C I)} (sub : xs.Sublist ys)
    (ok : pool.fits ys) : pool.fits xs := by
  apply (pool.fits_iff _).mpr
  intro t
  refine Nat.le_trans ?_ ((pool.fits_iff _).mp ok t)
  have live : (Capacity.activeAt () (pool.bookings xs) t).Sublist
      (Capacity.activeAt () (pool.bookings ys) t) :=
    ((sub.filterMap _).filter _).map _
  unfold loadAt Capacity.loadAt Capacity.load
  generalize Capacity.activeAt () (pool.bookings xs) t = a at *
  generalize Capacity.activeAt () (pool.bookings ys) t = b at *
  induction live with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons,List.sum_cons]; omega

/-- Maximum concurrent cost, independent of the configured limit. -/
def peak := pool.capacity.peak () (pool.bookings trace)

def withLimit (n : Nat) : CuePool E C I :=
  { pool with capacity := { pool.capacity with limit := n } }

theorem peak_le_iff (n : Nat) :
    pool.peak trace ≤ n ↔ ∀ t, pool.loadAt trace t ≤ n :=
  ⟨fun le t => Nat.le_trans (pool.capacity.peak_spec () (pool.bookings trace) t).1 le,
    fun bound => bound (pool.capacity.peakTime () (pool.bookings trace))⟩

theorem fits_withLimit (n : Nat) :
    (pool.withLimit n).fits trace ↔ pool.peak trace ≤ n := by
  rw [fits_iff,peak_le_iff]
  rfl

theorem peak_sublist {xs ys : Timeline Nat (Cue E C I)} (sub : xs.Sublist ys) :
    pool.peak xs ≤ pool.peak ys :=
  (pool.fits_withLimit xs _).mp ((pool.withLimit _).fits_sublist sub
    ((pool.fits_withLimit ys _).mpr (Nat.le_refl _)))

/-- Additional capacity needed to play all occurrences in the recording. -/
def increase := pool.peak trace - pool.capacity.limit

def expand (n : Nat) := pool.withLimit (pool.capacity.limit + n)

theorem fits_expand (n : Nat) :
    (pool.expand n).fits trace ↔ pool.increase trace ≤ n := by
  rw [expand,fits_withLimit,increase]
  omega

theorem increase_sublist {xs ys : Timeline Nat (Cue E C I)} (sub : xs.Sublist ys) :
    pool.increase xs ≤ pool.increase ys :=
  Nat.sub_le_sub_right (pool.peak_sublist sub) _

/-- Earliest overload across the entire playback, including tails past the last trigger. -/
def firstOverload? :=
  Capacity.firstFailure? () (pool.bookings trace) fun xs =>
    pool.capacity.load xs ≤ pool.capacity.limit

theorem firstOverload_spec :
    match pool.firstOverload? trace with
    | none => pool.fits trace
    | some t => pool.capacity.limit < pool.loadAt trace t ∧
        ∀ u < t, pool.loadAt trace u ≤ pool.capacity.limit := by
  have h := Capacity.firstFailure_spec () (pool.bookings trace)
    (fun xs => decide (pool.capacity.load xs ≤ pool.capacity.limit))
  unfold firstOverload?
  cases eq : Capacity.firstFailure? () (pool.bookings trace)
      (fun xs => decide (pool.capacity.load xs ≤ pool.capacity.limit)) <;> rw [eq] at h
  · exact (pool.fits_iff trace).mpr fun t => of_decide_eq_true (h t)
  · exact ⟨Nat.lt_of_not_ge (of_decide_eq_false h.1),fun u le => of_decide_eq_true (h.2 u le)⟩

end CuePool

/-- A recording check that remains true after removing any occurrences. -/
structure CueConstraint (E C I : Type) where
  test : Timeline Nat (Cue E C I) → Bool
  down : ∀ {xs ys}, xs.Sublist ys → test ys → test xs

def CueConstraint.pools (limits : List (CuePool E C I)) : CueConstraint E C I where
  test xs := limits.all (·.fits xs)
  down sub ok := List.all_eq_true.mpr fun p m =>
    p.fits_sublist sub (List.all_eq_true.mp ok p m)

namespace CuePlan

variable [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I) (through : Nat) (constraint : CueConstraint E C I)

private abbrev Recording (E C I : Type) := Timeline Nat (Cue E C I)

private def ValidChoice (fixed options : Recording E C I) (budget : Nat)
    (ys : Recording E C I) :=
  ys.Sublist options ∧ ys.length ≤ budget ∧ plan.accepts through (fixed ++ ys) ∧
    constraint.test (fixed ++ ys)

-- Extra cues cannot repair invalid bindings, missed deadlines or exceeded maxima.
-- Even taking every remaining offer must suffice for each individual minimum.
private def enoughOffers (fixed options : Recording E C I) (budget : Nat) :=
  plan.rules.all (fun r =>
    let n := fixed.countP r.accepts
    r.count.first ≤ n + budget &&
      (r.count.first ≤ n || r.count.first ≤ n + options.countP r.accepts)) &&
  plan.allowed through fixed &&
  plan.completionLowerBound 0 fixed ≤ min budget options.length

private theorem enoughOffers_of_valid {fixed options ys : Recording E C I} {budget : Nat}
    (valid : plan.ValidChoice through constraint fixed options budget ys) :
    plan.enoughOffers through fixed options budget := by
  obtain ⟨sub,len,pass,_⟩ := valid
  have lower := plan.completionLowerBound_le 0 through fixed ys pass (fun _ _ => Nat.zero_le _)
  have safe := plan.allowed_of_accepts through (List.prefix_append fixed ys).sublist pass
  obtain ⟨rules,_⟩ := (plan.accepts_iff _ _).mp pass
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,safe⟩,
    decide_eq_true (Nat.le_trans lower (Nat.le_min.mpr ⟨len,sub.length_le⟩))⟩
  intro r hr
  have bounds := (r.satisfied_iff _).mp (rules r hr).2.2
  rw [List.countP_append] at bounds
  have supply := sub.countP_le (p := r.accepts)
  have used : ys.countP r.accepts ≤ budget := Nat.le_trans List.countP_le_length len
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  omega

-- A shortest extension never adds a cue that serves only fulfilled rules.
private def useful (fixed : Recording E C I) :=
  let unmet := plan.rules.filter fun r => fixed.countP r.accepts < r.count.first
  fun x => unmet.any fun r => r.accepts x

private theorem filter_valid {fixed options ys : Recording E C I} {budget : Nat}
    (valid : plan.ValidChoice through constraint fixed options budget ys) :
    plan.ValidChoice through constraint fixed (options.filter (plan.useful fixed)) budget
      (ys.filter (plan.useful fixed)) := by
  obtain ⟨sub,len,pass,fits⟩ := valid
  have smaller := (List.filter_sublist (p := plan.useful fixed) (l := ys)).append_left fixed
  obtain ⟨rules,events⟩ := (plan.accepts_iff _ _).mp pass
  refine ⟨sub.filter _,Nat.le_trans List.filter_sublist.length_le len,(plan.accepts_iff _ _).mpr
    ⟨?_,fun y hy => events y (smaller.subset hy)⟩,
    constraint.down smaller fits⟩
  intro r hr
  obtain ⟨d,assets,sat⟩ := rules r hr
  have bounds := (r.satisfied_iff _).mp sat
  refine ⟨d,assets,(r.satisfied_iff _).mpr ⟨?_,Nat.le_trans smaller.countP_le bounds.2⟩⟩
  rw [List.countP_append] at bounds ⊢
  by_cases full : r.count.first ≤ fixed.countP r.accepts
  · exact Nat.le_trans full (Nat.le_add_right ..)
  rw [List.countP_filter]
  have same (x : Timed Nat (Cue E C I)) (_ : x ∈ ys) :
      (r.accepts x && plan.useful fixed x) ↔ r.accepts x := by
    rw [Bool.and_eq_true]
    exact ⟨And.left,fun hit => ⟨hit,List.any_eq_true.mpr
      ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true (Nat.lt_of_not_ge full)⟩,hit⟩⟩⟩
  exact (List.countP_congr (p := fun x => r.accepts x && plan.useful fixed x)
    (q := r.accepts) same).symm ▸ bounds.1

private def chooseFrom (fixed : Recording E C I) (budget : Nat) (options : Recording E C I) :
    Option (Recording E C I) :=
  if constraint.test fixed then
    if plan.accepts through fixed then some []
    else if !plan.enoughOffers through fixed options budget then none
    else match options,budget with
      | x::xs,n+1 =>
        match (if plan.useful fixed x then chooseFrom (fixed ++ [x]) n xs else none) with
        | some ys => some (x::ys)
        | none => chooseFrom fixed (n+1) xs
      | [],_ => none
      | _::_,0 => none
  else none

private theorem chooseFrom_spec (fixed : Recording E C I) (budget : Nat) (options : Recording E C I) :
    match plan.chooseFrom through constraint fixed budget options with
    | none => ∀ ys, ¬ plan.ValidChoice through constraint fixed options budget ys
    | some ys => plan.ValidChoice through constraint fixed options budget ys := by
  induction options generalizing fixed budget <;> (
    rw [chooseFrom.eq_def]
    by_cases fits : constraint.test fixed
    case neg =>
      rw [ite_eq_right fits]
      intro ys valid
      exact fits (constraint.down (List.prefix_append fixed ys).sublist valid.2.2.2)
    rw [ite_eq_left fits]
    by_cases miss : plan.accepts through fixed
    case pos =>
      rw [ite_eq_left miss]
      exact ⟨List.nil_sublist _,Nat.zero_le _,by simpa using miss,
        by simpa using fits⟩
    rw [ite_eq_right miss]
    generalize eq : plan.enoughOffers through fixed _ budget = possible
    by_cases ok : possible = true
    case neg =>
      rw [ite_eq_left (by simp [ok])]
      intro ys valid
      exact ok (eq.symm.trans (plan.enoughOffers_of_valid through constraint valid))
    rw [ite_eq_right (by simp [ok])])
  · intro ys valid
    have emp := List.sublist_nil.mp valid.1
    exact miss (by simpa [emp] using valid.2.2.1)
  · rename_i x xs ih
    cases budget with
    | zero =>
      intro ys valid
      have emp := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero valid.2.1)
      exact miss (by simpa [emp] using valid.2.2.1)
    | succ n =>
      simp only
      have take := ih (fixed ++ [x]) n
      cases hit : (if plan.useful fixed x then
          plan.chooseFrom through constraint (fixed ++ [x]) n xs else none) with
      | some ys =>
        split at hit
        · rw [hit] at take
          obtain ⟨sub,len,pass,ok⟩ := take
          exact ⟨sub.cons_cons x,Nat.succ_le_succ len,by simpa using pass,by simpa using ok⟩
        · contradiction
      | none =>
        have drop := ih fixed (n+1)
        simp only
        cases eq : plan.chooseFrom through constraint fixed (n+1) xs with
        | some ys =>
          rw [eq] at drop
          exact ⟨drop.1.cons x,drop.2⟩
        | none =>
          rw [eq] at drop
          rintro ys ⟨sub,len,pass,ok⟩
          have valid : plan.ValidChoice through constraint fixed (x::xs) (n+1) ys := ⟨sub,len,pass,ok⟩
          rcases List.sublist_cons_iff.mp sub with tail | ⟨zs,rfl,tail⟩
          · exact drop ys ⟨tail,len,pass,ok⟩
          · split at hit
            · rw [hit] at take
              exact take zs ⟨tail,Nat.le_of_succ_le_succ len,by simpa using pass,by simpa using ok⟩
            · rename_i skip
              have kept := plan.filter_valid through constraint valid
              simp only [List.filter_cons,ite_eq_right skip] at kept
              exact drop _ ⟨kept.1.trans List.filter_sublist,kept.2⟩

/-- Choose a shortest subsequence of the offered outputs that completes the fixed
recording and passes the supplied check. The result retains the supplied order. -/
def chooseCuesWhere? (fixed options : Timeline Nat (Cue E C I)) :=
  let options := options.filter (plan.useful fixed)
  (Threshold.findWith? (fun n => plan.chooseFrom through constraint fixed n options)
    options.length).map Prod.snd

theorem chooseCuesWhere_spec (fixed options : Timeline Nat (Cue E C I)) :
    match plan.chooseCuesWhere? through constraint fixed options with
    | none => ∀ ys, ys.Sublist options → plan.accepts through (fixed ++ ys) →
        ¬ (constraint.test (fixed ++ ys))
    | some ys => ys.Sublist options ∧ plan.accepts through (fixed ++ ys) ∧
        (constraint.test (fixed ++ ys)) ∧
        ∀ zs, zs.Sublist options → plan.accepts through (fixed ++ zs) →
          (constraint.test (fixed ++ zs)) → ys.length ≤ zs.length := by
  let kept := options.filter (plan.useful fixed)
  let run := fun n => plan.chooseFrom through constraint fixed n kept
  let feasible := fun n => ∃ ys, plan.ValidChoice through constraint fixed kept n ys
  have check (n : Nat) : (run n).isSome ↔ feasible n := by
    have h := plan.chooseFrom_spec through constraint fixed n kept
    unfold run
    cases hit : plan.chooseFrom through constraint fixed n kept <;> rw [hit] at h
    · exact ⟨by simp,fun ⟨ys,ok⟩ => False.elim (h ys ok)⟩
    · exact ⟨fun _ => ⟨_,h⟩,fun _ => rfl⟩
  have mono {a b : Nat} (ok : feasible a) (le : a ≤ b) : feasible b := by
    obtain ⟨ys,sub,len,pass,fits⟩ := ok
    exact ⟨ys,sub,Nat.le_trans len le,pass,fits⟩
  have spec := Threshold.findWith_spec feasible run check mono kept.length
  unfold chooseCuesWhere?
  dsimp only
  cases hit : Threshold.findWith? run kept.length with
  | none =>
    rw [hit] at spec
    intro ys sub pass fits
    have ok := plan.filter_valid through constraint (options := options) (ys := ys)
      (budget := ys.length) ⟨sub,Nat.le_refl _,pass,fits⟩
    exact spec kept.length (Nat.le_refl _) ⟨_,ok.1,ok.1.length_le,ok.2.2⟩
  | some result =>
    obtain ⟨n,ys⟩ := result
    rw [hit] at spec
    obtain ⟨found,_,_,best⟩ := spec
    have h := plan.chooseFrom_spec through constraint fixed n kept
    unfold run at found
    rw [found] at h
    obtain ⟨sub,len,pass,fits⟩ := h
    refine ⟨sub.trans List.filter_sublist,pass,fits,?_⟩
    intro zs m ok safe
    exact Nat.le_trans len (best zs.length ⟨_,plan.filter_valid through constraint
      (ys := zs) (options := options) ⟨m,Nat.le_refl _,ok,safe⟩⟩)

/-- Check feasibility with an inclusive limit on the number of new outputs. -/
def canChooseCuesWithin (cap : Nat) (fixed options : Timeline Nat (Cue E C I)) :=
  let kept := options.filter (plan.useful fixed)
  (plan.chooseFrom through constraint fixed cap kept).isSome

theorem canChooseCuesWithin_iff (cap : Nat) (fixed options : Timeline Nat (Cue E C I)) :
    plan.canChooseCuesWithin through constraint cap fixed options ↔
      ∃ xs, xs.Sublist options ∧ plan.accepts through (fixed ++ xs) ∧
        constraint.test (fixed ++ xs) ∧ xs.length ≤ cap := by
  let kept := options.filter (plan.useful fixed)
  have h := plan.chooseFrom_spec through constraint fixed cap kept
  unfold canChooseCuesWithin
  dsimp only
  cases hit : plan.chooseFrom through constraint fixed cap kept <;> rw [hit] at h
  · refine iff_of_false (by simp) ?_
    rintro ⟨xs,sub,pass,safe,len⟩
    have v := plan.filter_valid through constraint (options := options) (ys := xs)
      (budget := cap) ⟨sub,len,pass,safe⟩
    exact h _ v
  · obtain ⟨sub,len,pass,safe⟩ := h
    exact iff_of_true rfl ⟨_,sub.trans List.filter_sublist,pass,safe,len⟩

/-- Test feasibility without minimizing the number of additions. -/
def canChooseCuesWhere (fixed options : Timeline Nat (Cue E C I)) :=
  plan.canChooseCuesWithin through constraint options.length fixed options

theorem canChooseCuesWhere_iff (fixed options : Timeline Nat (Cue E C I)) :
    plan.canChooseCuesWhere through constraint fixed options ↔
      ∃ xs, xs.Sublist options ∧ plan.accepts through (fixed ++ xs) ∧
        constraint.test (fixed ++ xs) := by
  rw [canChooseCuesWhere,canChooseCuesWithin_iff]
  exact ⟨fun ⟨xs,m,ok,safe,_⟩ => ⟨xs,m,ok,safe⟩,
    fun ⟨xs,m,ok,safe⟩ => ⟨xs,m,ok,safe,m.length_le⟩⟩

variable (pools : List (CuePool E C I))

/-- Choose a shortest subsequence of the offered outputs that completes the fixed
recording and respects every pool. The result retains the supplied order. -/
def chooseCues? (fixed options : Timeline Nat (Cue E C I)) :=
  plan.chooseCuesWhere? through (.pools pools) fixed options

theorem chooseCues_spec (fixed options : Timeline Nat (Cue E C I)) :
    match plan.chooseCues? through pools fixed options with
    | none => ∀ ys, ys.Sublist options → plan.accepts through (fixed ++ ys) →
        ¬ (∀ p ∈ pools, p.fits (fixed ++ ys))
    | some ys => ys.Sublist options ∧ plan.accepts through (fixed ++ ys) ∧
        (∀ p ∈ pools, p.fits (fixed ++ ys)) ∧
        ∀ zs, zs.Sublist options → plan.accepts through (fixed ++ zs) →
          (∀ p ∈ pools, p.fits (fixed ++ zs)) → ys.length ≤ zs.length := by
  have h := plan.chooseCuesWhere_spec through (.pools pools) fixed options
  unfold chooseCues?
  cases eq : plan.chooseCuesWhere? through (.pools pools) fixed options <;>
    rw [eq] at h <;> simpa [CueConstraint.pools] using h

variable {L : Type} (pool : L → CuePool E C I) (labels : List L)
  (fixed options : Timeline Nat (Cue E C I))

/-- A choice uses only offered occurrences and meets every named pool limit. -/
def FitsPools (xs : Timeline Nat (Cue E C I)) :=
  xs.Sublist options ∧ plan.accepts through (fixed ++ xs) ∧
    ∀ label ∈ labels, (pool label).fits (fixed ++ xs)

private theorem choice_spec :
    match plan.chooseCues? through (labels.map pool) fixed options with
    | none => ¬ ∃ xs, plan.FitsPools through pool labels fixed options xs
    | some xs => plan.FitsPools through pool labels fixed options xs ∧
        ∀ ys, plan.FitsPools through pool labels fixed options ys → xs.length ≤ ys.length := by
  have h := plan.chooseCues_spec through (labels.map pool) fixed options
  have eq (xs : Recording E C I) :
      (∀ p ∈ labels.map pool, p.fits (fixed ++ xs)) ↔
        ∀ l ∈ labels, (pool l).fits (fixed ++ xs) := by simp
  cases hit : plan.chooseCues? through (labels.map pool) fixed options <;> rw [hit] at h
  · exact fun ⟨xs,m,pass,safe⟩ => h xs m pass ((eq xs).mpr safe)
  · obtain ⟨m,pass,safe,best⟩ := h
    exact ⟨⟨m,pass,(eq _).mp safe⟩,fun ys ⟨sub,ok,fits⟩ => best ys sub ok ((eq ys).mpr fits)⟩

private def poolsPass :=
  plan.canChooseCuesWhere through (.pools (labels.map pool)) fixed options

private theorem poolsPass_iff :
    plan.poolsPass through pool labels fixed options ↔
      ∃ xs, plan.FitsPools through pool labels fixed options xs := by
  simp [poolsPass,canChooseCuesWhere_iff,CueConstraint.pools,FitsPools]

section Sizing

variable (target : CuePool E C I) (others : List (CuePool E C I))
  (base offers : Timeline Nat (Cue E C I))

private def fitsAt (n : Nat) :=
  plan.poolsPass through id (target.withLimit n :: others) base offers

private theorem fitsAt_iff (n : Nat) :
    plan.fitsAt through target others base offers n ↔
      ∃ xs, plan.FitsPools through id others base offers xs ∧ target.peak (base ++ xs) ≤ n := by
  rw [fitsAt,poolsPass_iff]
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
  plan.poolsPass through id (left.expand x :: right.expand y :: others) base offers

private theorem pairPass_iff (x y : Nat) :
    plan.pairPass through left right others base offers x y ↔
      ∃ xs, plan.FitsPools through id others base offers xs ∧
        left.increase (base ++ xs) ≤ x ∧ right.increase (base ++ xs) ≤ y := by
  rw [pairPass,poolsPass_iff]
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

inductive PoolDiagnosis (E C I L : Type) where
  | chosen (additions : Timeline Nat (Cue E C I))
  | unavailable
  | conflict (core : List L)
  deriving DecidableEq, Repr

/-- Keep rules, fixed cues and offers unchanged while isolating conflicting pool labels. -/
def diagnosePools : PoolDiagnosis E C I L :=
  match plan.chooseCues? through (labels.map pool) fixed options with
  | some xs => .chosen xs
  | none =>
    let test := fun ls => plan.poolsPass through pool ls fixed options
    if test [] then .conflict (Assignment.isolate test labels) else .unavailable

theorem diagnosePools_spec :
    let feasible := fun ls => ∃ xs, plan.FitsPools through pool ls fixed options xs
    match plan.diagnosePools through pool labels fixed options with
    | .chosen xs => plan.FitsPools through pool labels fixed options xs ∧
        ∀ ys, plan.FitsPools through pool labels fixed options ys → xs.length ≤ ys.length
    | .unavailable => ¬ feasible []
    | .conflict core => core.Sublist labels ∧ core ≠ [] ∧ ¬ feasible labels ∧ ¬ feasible core ∧
        ∀ ls, ls.Sublist core → ls.length < core.length → feasible ls := by
  let test := fun ls => plan.poolsPass through pool ls fixed options
  let feasible := fun ls => ∃ xs, plan.FitsPools through pool ls fixed options xs
  have check (ls) : test ls ↔ feasible ls := plan.poolsPass_iff through pool ls fixed options
  have down : ∀ {a b}, b.Sublist a → feasible a → feasible b := by
    rintro a b sub ⟨xs,m,pass,safe⟩
    exact ⟨xs,m,pass,fun l hl => safe l (sub.subset hl)⟩
  have h := plan.choice_spec through pool labels fixed options
  unfold diagnosePools
  dsimp only
  cases hit : plan.chooseCues? through (labels.map pool) fixed options <;> rw [hit] at h
  · by_cases base : test []
    · rw [ite_eq_left base]
      obtain ⟨sub,no,smaller⟩ := Assignment.isolate_spec test feasible check down labels h
      exact ⟨sub,fun empty => no (empty.symm ▸ (check []).mp base),h,no,smaller⟩
    · rw [ite_eq_right base]
      exact fun ok => base ((check []).mpr ok)
  · exact h

variable [DecidableEq L]

/-- Drop one label from the reported core and locate its first overload on a
shortest choice that meets every remaining limit in the core. Return none for an absent label. -/
def poolWitness? (label : L) :=
  if label ∈ labels then do
    let xs ← plan.chooseCues? through ((labels.erase label).map pool) fixed options
    let tick ← (pool label).firstOverload? (fixed ++ xs)
    return (xs,tick)
  else none

theorem poolWitness_spec (core : List L)
    (result : plan.diagnosePools through pool labels fixed options = .conflict core)
    (label : L) (mem : label ∈ core) :
    match plan.poolWitness? through pool core fixed options label with
    | none => False
    | some (xs,t) =>
        plan.FitsPools through pool (core.erase label) fixed options xs ∧
        (∀ ys, plan.FitsPools through pool (core.erase label) fixed options ys →
          xs.length ≤ ys.length) ∧
        (pool label).capacity.limit < (pool label).loadAt (fixed ++ xs) t ∧
        ∀ u < t, (pool label).loadAt (fixed ++ xs) u ≤ (pool label).capacity.limit := by
  have spec := plan.diagnosePools_spec through pool labels fixed options
  dsimp only at spec
  rw [result] at spec
  obtain ⟨_,_,_,bad,smaller⟩ := spec
  have lt : (core.erase label).length < core.length := by
    rw [List.length_erase_of_mem mem]
    have := List.length_pos_of_mem mem
    omega
  have choice := plan.choice_spec through pool (core.erase label) fixed options
  rw [poolWitness?,ite_eq_left mem]
  cases hit : plan.chooseCues? through ((core.erase label).map pool) fixed options with
  | none =>
    rw [hit] at choice
    exact False.elim (choice (smaller _ List.erase_sublist lt))
  | some xs =>
    rw [hit] at choice
    obtain ⟨valid,best⟩ := choice
    have over := (pool label).firstOverload_spec (fixed ++ xs)
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases eq : (pool label).firstOverload? (fixed ++ xs) with
    | none =>
      rw [eq] at over
      apply False.elim
      apply bad
      refine ⟨xs,valid.1,valid.2.1,?_⟩
      intro l hl
      by_cases same : l = label
      · exact same.symm ▸ over
      · exact valid.2.2 l ((List.mem_erase_of_ne same).mpr hl)
    | some t =>
      rw [eq] at over
      exact ⟨valid,best,over⟩

end CuePlan
end Gamelib
