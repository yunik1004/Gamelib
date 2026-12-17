import Gamelib.Presentation.Particles
import Gamelib.Time.LoadIndex.Peak

namespace Gamelib.Particle

/-- A burst may shrink to its minimum. Continuous emission stays fixed. -/
structure Request (I : Type) where
  effect : Emitter I
  minimum : Nat := 0
  valid : minimum ≤ effect.burst := by first | exact Nat.zero_le _ | (try dsimp); decide

variable {I : Type}
namespace Request
variable (r : Request I)

def choose (extra : Nat) := {r.effect with burst := r.minimum + extra}

theorem choose_bounds {n : Nat} (bound : n ≤ r.effect.burst - r.minimum) :
    r.minimum ≤ (r.choose n).burst ∧ (r.choose n).burst ≤ r.effect.burst := by
  have := r.valid
  simp only [choose]
  omega

def window : Window :=
  ⟨r.effect.start,r.effect.start+r.effect.lifetime,by have := r.effect.positive; omega⟩

/-- Extra burst particles all expire together, even if the stream continues. -/
theorem live_choose (n t : Nat) :
    (r.choose n).live t = (r.choose 0).live t + if r.window.active t then n else 0 := by
  have active : r.window.active t ↔ r.effect.start ≤ t ∧ t < r.effect.start+r.effect.lifetime := by
    exact Bool.and_eq_true_iff.trans (and_congr decide_eq_true_iff decide_eq_true_iff)
  simp only [active]
  by_cases a : r.effect.start < t+1 <;>
    by_cases b : r.effect.start < t+1-r.effect.lifetime <;>
    simp [Emitter.live,Emitter.birthsBefore,choose,a,b] <;> (try split) <;> omega

end Request

/-- The least demanding scene permitted by the requests. -/
def baseline (rs : List (Request I)) := rs.map fun r => r.choose 0

/-- Keep every emitter in order and change only its burst within its bounds. -/
inductive Allowed : List (Request I) → List (Emitter I) → Prop where
  | nil : Allowed [] []
  | cons {r : Request I} {n : Nat} {rs es} (bound : n ≤ r.effect.burst - r.minimum)
      (tail : Allowed rs es) : Allowed (r::rs) (r.choose n::es)

variable (cost : I → Nat) (limit : Nat)
private abbrev Calendar (I : Type) := List (Booking Unit (Batch I))

private def charge (r : Request I) (n t : Nat) :=
  if r.window.active t then n * cost r.effect.id else 0

private theorem load_cons (r : Request I) (n : Nat) (es : List (Emitter I)) (t : Nat) :
    loadAt (r.choose n :: es) cost t =
      cost r.effect.id * (r.choose 0).live t + charge cost r n t + loadAt es cost t := by
  simp only [loadAt,List.map_cons,List.sum_cons,charge,Request.live_choose r n]
  change cost r.effect.id * _ + _ = _
  split <;> simp [Nat.mul_add,Nat.mul_comm]

theorem Allowed.baseline_le {rs : List (Request I)} {es : List (Emitter I)}
    (valid : Allowed rs es) (t : Nat) : loadAt (baseline rs) cost t ≤ loadAt es cost t := by
  induction valid with
  | nil => exact Nat.le_refl _
  | @cons r n rs es _ _ ih =>
    rw [load_cons]
    change cost r.effect.id * (r.choose 0).live t + loadAt (baseline rs) cost t ≤ _
    omega

private def reserve (bs : Calendar I) (r : Request I) (n : Nat) : Calendar I :=
  if n = 0 then bs else ⟨(),⟨r.effect.id,n⟩,r.window⟩ :: bs

private theorem reserve_load (bs : Calendar I) (r : Request I) (n t : Nat) :
    (budget limit cost).loadAt () (reserve bs r n) t =
      (budget limit cost).loadAt () bs t + charge cost r n t := by
  by_cases zero : n = 0
  · simp [reserve,zero,charge]
  cases h : r.window.active t <;>
    simp [Capacity.loadAt,Capacity.activeAt,Capacity.load,budget,reserve,zero,charge,h,
      Nat.mul_comm,Nat.add_comm]

private def Fits (bs : Calendar I) := ∀ t, (budget limit cost).loadAt () bs t ≤ limit

private def grant (peakDuring : Window → Nat) (r : Request I) :=
  let extra := r.effect.burst - r.minimum
  let price := cost r.effect.id
  if extra = 0 ∨ price = 0 then extra else
    let peak := peakDuring r.window
    min extra ((limit-peak)/price)

private def allowance (bs : Calendar I) :=
  grant cost limit ((budget limit cost).peakDuring () bs)

private theorem allowance_iff (bs : Calendar I) (r : Request I) (base : Fits cost limit bs) (n : Nat) :
    n ≤ allowance cost limit bs r ↔
      n ≤ r.effect.burst - r.minimum ∧ Fits cost limit (reserve bs r n) := by
  by_cases fixed : r.effect.burst - r.minimum = 0
  · by_cases zero : n = 0
    · simp [allowance,grant,fixed,zero,reserve,base]
    · simp [allowance,grant,fixed,zero]
  by_cases free : cost r.effect.id = 0
  · simpa [allowance,grant,free,Fits,reserve_load,charge] using
      (show n ≤ r.effect.burst - r.minimum ↔ n ≤ r.effect.burst - r.minimum ∧ Fits cost limit bs
        from ⟨fun h => ⟨h,base⟩,And.left⟩)
  let c := budget limit cost
  have safe := (c.peakDuring_le_iff () bs r.window limit).mpr (fun t _ => base t)
  simp only [allowance,grant,fixed,free,or_self,↓reduceIte,Nat.le_min,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero free)]
  apply and_congr_right
  intro _
  constructor
  · intro bound t
    rw [reserve_load,charge]
    split
    · rename_i active
      have peak := (c.peakDuring_le_iff () bs r.window _).mp (Nat.le_refl _) t active
      unfold c at *
      omega
    · simpa using base t
  · intro ok
    have bound : c.peakDuring () bs r.window ≤ limit - n * cost r.effect.id := by
      apply (c.peakDuring_le_iff () bs r.window _).mpr
      intro t active
      have h := ok t
      rw [reserve_load,charge,ite_eq_left active] at h
      unfold c
      omega
    have h := ok r.window.start
    rw [reserve_load,charge,ite_eq_left (by simp [Window.active,r.window.ordered])] at h
    unfold c at *
    omega

private def fill (bs : Calendar I) : List (Request I) → List (Emitter I)
  | [] => []
  | r::rs =>
    let n := allowance cost limit bs r
    r.choose n :: fill (reserve bs r n) rs

-- Reserve each accepted burst in the same index. The reversed accumulator
-- keeps long priority lists off the call stack.
private def indexed (idx : LoadIndex) (acc : List (Emitter I)) :
    List (Request I) → List (Emitter I)
  | [] => acc.reverse
  | r::rs =>
    let n := grant cost limit idx.peakDuring r
    indexed (idx.add r.window (n * cost r.effect.id)) (r.choose n :: acc) rs

private theorem indexed_eq (rs : List (Request I)) (bs : Calendar I) (idx : LoadIndex)
    (rep : idx.Represents ((budget limit cost).loadAt () bs))
    (inside : ∀ r ∈ rs, r.window.stop ≤ idx.stop) (acc : List (Emitter I)) :
    indexed cost limit idx acc rs = acc.reverse ++ fill cost limit bs rs := by
  induction rs generalizing bs idx acc with
  | nil => simp [indexed,fill]
  | cons r rs ih =>
    have peak := rep.peakDuring_eq _ _ _ r.window (inside r (by simp))
    have same : grant cost limit idx.peakDuring r = allowance cost limit bs r := by
      simp [allowance,grant,peak]
    let n := allowance cost limit bs r
    have next : (idx.add r.window (n * cost r.effect.id)).Represents
        ((budget limit cost).loadAt () (reserve bs r n)) := by
      apply (rep.add _ _).congr
      intro t _
      rw [reserve_load]
      rfl
    rw [indexed,same,ih _ _ next (fun x m => by
      rw [LoadIndex.add_stop]; exact inside x (List.mem_cons_of_mem _ m))]
    simp [fill,n]

private theorem fill_spec (rs : List (Request I)) (bs : Calendar I) (prior : Nat → Nat)
    (account : ∀ t, (budget limit cost).loadAt () bs t = prior t + loadAt (baseline rs) cost t)
    (safe : Fits cost limit bs) :
    let chosen := fill cost limit bs rs
    Allowed rs chosen ∧ (∀ t, prior t + loadAt chosen cost t ≤ limit) ∧
      ∀ other, Allowed rs other → (∀ t, prior t + loadAt other cost t ≤ limit) →
        other.map Emitter.burst ≤ chosen.map Emitter.burst := by
  induction rs generalizing bs prior with
  | nil =>
    refine ⟨.nil,fun t => ?_,fun other allowed _ => ?_⟩
    · rw [← show baseline ([] : List (Request I)) = fill cost limit bs [] from rfl,← account]
      exact safe t
    · cases allowed; exact List.le_refl _
  | cons r rs ih =>
    let n := allowance cost limit bs r
    let next := fun t => prior t + cost r.effect.id * (r.choose n).live t
    have extend (m t : Nat) :
        (budget limit cost).loadAt () (reserve bs r m) t =
          prior t + loadAt (r.choose m :: baseline rs) cost t := by
      rw [reserve_load,account,load_cons]
      change prior t + (cost r.effect.id * (r.choose 0).live t + loadAt (baseline rs) cost t) +
        charge cost r m t = _
      omega
    obtain ⟨bound,fit⟩ := (allowance_iff cost limit bs r safe n).mp (Nat.le_refl _)
    have combine (es : List (Emitter I)) (t : Nat) :
        prior t + loadAt (r.choose n :: es) cost t = next t + loadAt es cost t := by
      exact (Nat.add_assoc ..).symm
    obtain ⟨allowed,passes,best⟩ := ih (reserve bs r n) next
      (fun t => (extend n t).trans (combine _ t)) fit
    refine ⟨.cons bound allowed,fun t => ?_,fun other valid good => ?_⟩
    · rw [fill,combine]
      exact passes t
    cases valid with
    | @cons _ m _ es within tail =>
      have le : m ≤ n := by
        apply (allowance_iff cost limit bs r safe m).mpr
        refine ⟨within,fun t => ?_⟩
        rw [extend,load_cons]
        have less := tail.baseline_le cost t
        specialize good t
        rw [load_cons] at good
        omega
      rw [fill,List.map_cons,List.map_cons,List.cons_le_cons_iff]
      rcases Nat.lt_or_eq_of_le le with lt | eq
      · exact .inl (Nat.add_lt_add_left lt r.minimum)
      · subst m
        exact .inr ⟨rfl,best es tail (fun t => by rw [← combine]; exact good t)⟩

/-- Reserve every stream and minimum burst first. Give each request the
largest remaining burst in input order. An error reports the first tick
where even the mandatory particles exceed the budget. -/
def fitBursts (rs : List (Request I)) : Except Nat (List (Emitter I)) :=
  match firstOverload (baseline rs) cost limit with
  | some t => .error t
  | none => .ok (fill cost limit (schedule (baseline rs)) rs)

-- Index the full lifetime of both mandatory particles and optional bursts.
-- A stream can keep emitting long after its initial burst has expired.
private def horizon (bs : Calendar I) (rs : List (Request I)) :=
  (0 :: (bs.map (fun b => b.slot.stop) ++ rs.map (fun r => r.window.stop))).max (by simp)

private def whole (stop : Nat) : Window := ⟨0,stop+1,by omega⟩

private def fitIndexed (rs : List (Request I)) : Except Nat (List (Emitter I)) :=
  let bs := schedule (baseline rs)
  let idx := LoadIndex.build (budget limit cost) () bs (horizon bs rs)
  match idx.firstExcess (whole idx.stop) limit with
  | some (t,_) => .error t
  | none => .ok (indexed cost limit idx [] rs)

private theorem indexed_first (es : List (Emitter I)) (idx : LoadIndex)
    (rep : idx.Represents ((budget limit cost).loadAt () (schedule es)))
    (covers : ∀ b ∈ schedule es, b.slot.stop ≤ idx.stop) :
    (idx.firstExcess (whole idx.stop) limit).map Prod.fst = firstOverload es cost limit := by
  have after (t : Nat) (late : idx.stop ≤ t) : loadAt es cost t = 0 := by
    have empty : Capacity.activeAt () (schedule es) t = [] := by
      unfold Capacity.activeAt
      rw [List.map_eq_nil_iff,List.filter_eq_nil_iff]
      intro b mem
      have := covers b mem
      simp [Window.active,Nat.not_lt_of_ge (show b.slot.stop ≤ t by omega)]
    rw [← schedule_load es cost limit,Capacity.loadAt,empty]
    rfl
  have live (t : Nat) (lt : t < idx.stop) : (whole idx.stop).active t := by
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.zero_le t),decide_eq_true (Nat.lt_succ_of_lt lt)⟩
  have a := rep.firstExcess_spec (whole idx.stop) limit
  simp only [schedule_load] at a
  have b := firstOverload_spec es cost limit
  cases h : idx.firstExcess (whole idx.stop) limit with
  | none =>
    rw [h] at a
    cases k : firstOverload es cost limit with
    | none => rfl
    | some t =>
      rw [k] at b
      have over := b.1
      by_cases lt : t < idx.stop
      · exact False.elim (Nat.not_le.mpr over (a t lt (live t lt)))
      rw [after t (by omega)] at over
      omega
  | some pair =>
    obtain ⟨t,v⟩ := pair
    rw [h] at a
    obtain ⟨lt,_,rfl,over,safe⟩ := a
    cases k : firstOverload es cost limit with
    | none =>
      rw [k] at b
      exact False.elim (Nat.not_le.mpr over (b t))
    | some u =>
      rw [k] at b
      have le : u ≤ t := Nat.le_of_not_gt fun early => Nat.not_le.mpr over (b.2 t early)
      have ge : t ≤ u := Nat.le_of_not_gt fun early =>
        Nat.not_le.mpr b.1 (safe u early (live u (by omega)))
      rw [Nat.le_antisymm le ge]
      rfl

@[csimp] private theorem fit_fast : @fitBursts = @fitIndexed := by
  funext I cost limit rs
  let bs := schedule (baseline rs)
  let idx := LoadIndex.build (budget limit cost) () bs (horizon bs rs)
  have rep := LoadIndex.build_represents (budget limit cost) () bs (horizon bs rs)
  have inside (r : Request I) (mem : r ∈ rs) : r.window.stop ≤ idx.stop := by
    rw [show idx.stop = horizon bs rs from LoadIndex.build_stop ..]
    apply List.le_max_of_mem
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨r,mem,rfl⟩))
  have covers (b : Booking Unit (Batch I)) (mem : b ∈ bs) : b.slot.stop ≤ idx.stop := by
    rw [show idx.stop = horizon bs rs from LoadIndex.build_stop ..]
    apply List.le_max_of_mem
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨b,mem,rfl⟩))
  have eq := indexed_first cost limit (baseline rs) idx rep covers
  unfold fitBursts fitIndexed
  dsimp only
  rw [← eq,show LoadIndex.build (budget limit cost) () (schedule (baseline rs))
      (horizon (schedule (baseline rs)) rs) = idx from rfl]
  cases idx.firstExcess (whole idx.stop) limit with
  | none => exact congrArg Except.ok (indexed_eq cost limit rs bs idx rep inside []).symm
  | some pair => cases pair; rfl

/-- The output is lexicographically greatest in requested order. On failure
every allowed scene exceeds the budget at the reported tick. -/
theorem fitBursts_spec (rs : List (Request I)) :
    match fitBursts cost limit rs with
    | .error t => (∀ u < t, loadAt (baseline rs) cost u ≤ limit) ∧
        ∀ es, Allowed rs es → limit < loadAt es cost t
    | .ok chosen => Allowed rs chosen ∧ (∀ t, loadAt chosen cost t ≤ limit) ∧
        ∀ es, Allowed rs es → (∀ t, loadAt es cost t ≤ limit) →
          es.map Emitter.burst ≤ chosen.map Emitter.burst := by
  have check := firstOverload_spec (baseline rs) cost limit
  unfold fitBursts
  cases h : firstOverload (baseline rs) cost limit <;> rw [h] at check
  · simpa using fill_spec cost limit rs (schedule (baseline rs)) (fun _ => 0)
      (fun t => by simp [schedule_load]) (fun t => by rw [schedule_load]; exact check t)
  · exact ⟨check.2,fun es ok => Nat.lt_of_lt_of_le check.1 (ok.baseline_le cost _)⟩

end Gamelib.Particle
