import Gamelib.Time.Order.Distinct
import Gamelib.Time.Settings.Index

/-! Sample, combine and compare setting timelines. -/

namespace Gamelib.Timed

variable {S T : Type}

private def sweep {C R : Type} (step : C → Nat → C) (emit : Nat → C → R)
    (state : C) (acc : List R) : List Nat → List R
  | [] => acc.reverse
  | t :: ts =>
    let next := step state t
    sweep step emit next (emit t next :: acc) ts

private theorem sweep_eq {C R : Type} (step : C → Nat → C) (emit : Nat → C → R)
    (forward : ∀ c a b, a ≤ b → step (step c a) b = step c b)
    (state : C) (acc : List R) (ts : List Nat) (ord : ts.Pairwise (· ≤ ·)) :
    sweep step emit state acc ts =
      acc.reverse ++ ts.map (fun t => emit t (step state t)) := by
  induction ts generalizing state acc with
  | nil => simp [sweep]
  | cons t ts ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    have eq : ts.map (fun u => emit u (step (step state t) u)) =
        ts.map (fun u => emit u (step state u)) := by
      apply List.map_congr_left
      intro u m
      rw [forward state t u (first u m)]
    rw [sweep,ih _ _ tail,eq]
    simp

/-- Read the effective value at each requested tick, preserving order and duplicates. -/
def sampleValues (initial : S) (xs : Timeline Nat S) (ticks : List Nat) :=
  ticks.map (valueAt initial xs)

theorem sampleValues_append (initial : S) (xs : Timeline Nat S) (as bs : List Nat) :
    sampleValues initial xs (as ++ bs) = sampleValues initial xs as ++ sampleValues initial xs bs :=
  List.map_append

private def sampleFast (initial : S) (xs : Timeline Nat S) (ticks : List Nat) :=
  if ticks.isEmpty then []
  else if TimeOrder.check id ticks then
    sweep Cursor.through (fun _ c => c.value) (Cursor.start initial xs) [] ticks
  else
    let index := prepare initial xs
    ticks.map fun t => (index.lookup t).value

@[csimp] private theorem sampleValues_fast : @sampleValues = @sampleFast := by
  funext S initial xs ticks
  unfold sampleFast
  split
  · rename_i h
    simp [sampleValues,List.isEmpty_iff.mp h]
  split
  · rename_i h
    rw [sweep_eq _ _ Cursor.through_of_le _ _ _ ((TimeOrder.check_iff id ticks).mp h)]
    simp [sampleValues,start_through,prepare_eq]
  · simp [sampleValues,prepare_eq]

private def stepPair {A B : Type} (c : Cursor A × Cursor B) (t : Nat) :=
  (c.1.through t,c.2.through t)

private theorem stepPair_forward {A B : Type} (c : Cursor A × Cursor B) (a b : Nat) (le : a ≤ b) :
    stepPair (stepPair c a) b = stepPair c b := by
  simp [stepPair,Cursor.through_of_le _ _ _ le]

section
variable {A B C : Type} (a : A) (xs : Timeline Nat A) (b : B) (ys : Timeline Nat B)
  (f : A → B → C)

private def unionTicks :=
  TimeOrder.distinctTicks (xs.map Timed.atTime ++ ys.map Timed.atTime)

private theorem mem_unionTicks (t : Nat) :
    t ∈ unionTicks xs ys ↔ t ∈ xs.map Timed.atTime ∨ t ∈ ys.map Timed.atTime := by
  rw [unionTicks,TimeOrder.mem_distinctTicks,List.mem_append]

/-- Combine two independent settings after all assignments at each tick.
Keep one update at every input timestamp, even if the output is unchanged. -/
def combine : Timeline Nat C :=
  let left := prepare a xs
  let right := prepare b ys
  (unionTicks xs ys).map fun t => ⟨t,f (left.lookup t).value (right.lookup t).value⟩

private def combineFast : Timeline Nat C :=
  sweep stepPair (fun t cur => Timed.mk t (f cur.1.value cur.2.value))
    (Cursor.start a xs,Cursor.start b ys) [] (unionTicks xs ys)

@[csimp] private theorem combine_fast : @combine = @combineFast := by
  funext A B C a xs b ys f
  have ord : (unionTicks xs ys).Pairwise (· ≤ ·) :=
    (TimeOrder.distinctTicks_ordered _).imp (fun h => Nat.le_of_lt h)
  unfold combineFast
  rw [sweep_eq _ _ stepPair_forward _ _ _ ord]
  simp [combine,stepPair,start_through]

theorem combine_times (t : Nat) :
    t ∈ (combine a xs b ys f).map Timed.atTime ↔
      t ∈ xs.map Timed.atTime ∨ t ∈ ys.map Timed.atTime := by
  have eq : (combine a xs b ys f).map Timed.atTime = unionTicks xs ys := by simp [combine,Function.comp_def]
  rw [eq,mem_unionTicks]

theorem combine_ordered :
    ((combine a xs b ys f).map Timed.atTime).Pairwise (· < ·) := by
  simp [combine,Function.comp_def]
  exact TimeOrder.distinctTicks_ordered _

theorem combine_replay (t : Nat) :
    valueAt (f a b) (combine a xs b ys f) t = f (valueAt a xs t) (valueAt b ys t) := by
  simp only [combine,prepare_eq]
  apply replaySamples (f a b) (unionTicks xs ys) (fun u => f (valueAt a xs u) (valueAt b ys u))
  · intro miss
    rw [mem_unionTicks,not_or] at miss
    rw [valueAt_zero_of_not_mem a xs miss.1,valueAt_zero_of_not_mem b ys miss.2]
  · intro u miss
    rw [mem_unionTicks,not_or] at miss
    rw [valueAt_succ_of_not_mem a xs u miss.1,valueAt_succ_of_not_mem b ys u miss.2]

end

section
variable (tracks : List (S × Timeline Nat S)) (render : List S → T)

private def allTimes :=
  TimeOrder.distinctTicks (tracks.flatMap fun track => track.2.map Timed.atTime)

private theorem mem_allTimes (t : Nat) :
    t ∈ allTimes tracks ↔ ∃ track ∈ tracks, t ∈ track.2.map Timed.atTime := by
  rw [allTimes,TimeOrder.mem_distinctTicks,List.mem_flatMap]

/-- Render once per distinct assignment tick using the latest value of each
track in input order. Repeated tracks occupy separate positions. -/
def combineMany : Timeline Nat T :=
  let indices := tracks.map fun track => prepare track.1 track.2
  (allTimes tracks).map fun t => ⟨t,render (indices.map fun i => (i.lookup t).value)⟩

private def stepMany (cs : List (Cursor S)) (t : Nat) := cs.map (·.through t)

private theorem stepMany_forward (cs : List (Cursor S)) (a b : Nat) (le : a ≤ b) :
    stepMany (stepMany cs a) b = stepMany cs b := by
  simp [stepMany,Function.comp_def,Cursor.through_of_le _ _ _ le]

private def combineManyFast : Timeline Nat T :=
  sweep (stepMany (S := S)) (fun t cs => Timed.mk t (render (cs.map Cursor.value)))
    (tracks.map fun track => Cursor.start track.1 track.2) [] (allTimes tracks)

@[csimp] private theorem combineMany_fast : @combineMany = @combineManyFast := by
  funext S T tracks render
  have ord : (allTimes tracks).Pairwise (· ≤ ·) :=
    (TimeOrder.distinctTicks_ordered _).imp (fun h => Nat.le_of_lt h)
  unfold combineManyFast
  rw [sweep_eq _ _ stepMany_forward _ _ _ ord]
  simp [combineMany,Function.comp_def,stepMany,start_through]

private theorem many_times :
    (combineMany tracks render).map Timed.atTime = allTimes tracks := by
  simp [combineMany,Function.comp_def]

theorem combineMany_times (t : Nat) :
    t ∈ (combineMany tracks render).map Timed.atTime ↔
      ∃ track ∈ tracks, t ∈ track.2.map Timed.atTime := by
  rw [many_times,mem_allTimes]

theorem combineMany_ordered :
    ((combineMany tracks render).map Timed.atTime).Pairwise (· < ·) := by
  rw [many_times]
  exact TimeOrder.distinctTicks_ordered _

theorem combineMany_replay (t : Nat) :
    valueAt (render (tracks.map Prod.fst)) (combineMany tracks render) t =
      render (tracks.map fun track => valueAt track.1 track.2 t) := by
  simp only [combineMany,List.map_map,Function.comp_def,prepare_eq]
  apply replaySamples _ (allTimes tracks)
    (fun u => render (tracks.map fun track => valueAt track.1 track.2 u))
  · intro miss
    congr 1
    apply List.map_congr_left
    intro track m
    exact (valueAt_zero_of_not_mem _ _ fun h => miss ((mem_allTimes ..).mpr ⟨track,m,h⟩)).symm
  · intro u miss
    congr 1
    apply List.map_congr_left
    intro track m
    exact (valueAt_succ_of_not_mem _ _ _ fun h => miss ((mem_allTimes ..).mpr ⟨track,m,h⟩)).symm

end

section
variable {A B : Type} (a : A) (xs : Timeline Nat A) (b : B) (ys : Timeline Nat B)
  (p : A → B → Bool)

private def sampleTicks :=
  TimeOrder.distinctTicks (0 :: (xs.map Timed.atTime ++ ys.map Timed.atTime))

private theorem mem_sampleTicks (t : Nat) :
    t ∈ sampleTicks xs ys ↔ t = 0 ∨ t ∈ xs.map Timed.atTime ∨ t ∈ ys.map Timed.atTime := by
  rw [sampleTicks,TimeOrder.mem_distinctTicks,
    List.mem_cons,List.mem_append]

/-- First tick where the two effective settings satisfy a predicate, including tick zero. -/
def firstMatch? : Option Nat :=
  let left := prepare a xs
  let right := prepare b ys
  (sampleTicks xs ys).find? fun t => p (left.lookup t).value (right.lookup t).value

private def matchScan (cur : Cursor A × Cursor B) : List Nat → Option Nat
  | [] => none
  | t :: ts =>
    let next := stepPair cur t
    if p next.1.value next.2.value then some t else matchScan next ts

private theorem matchScan_eq (cur : Cursor A × Cursor B) (sample : Nat → Cursor A × Cursor B)
    (ts : List Nat) (ord : ts.Pairwise (· ≤ ·)) (ok : ∀ t ∈ ts, stepPair cur t = sample t) :
    matchScan p cur ts = ts.find? (fun t => p (sample t).1.value (sample t).2.value) := by
  induction ts generalizing cur with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp ok
    have eq := ih (stepPair cur t) tail fun u m =>
      (stepPair_forward cur t u (first u m)).trans (rest u m)
    rw [matchScan,List.find?_cons]
    simp only [eq]
    rw [head]
    cases p (sample t).1.value (sample t).2.value <;> rfl

private def firstMatchFast :=
  matchScan p (Cursor.start a xs,Cursor.start b ys) (sampleTicks xs ys)

@[csimp] private theorem firstMatch_fast : @firstMatch? = @firstMatchFast := by
  funext A B a xs b ys p
  have ord : (sampleTicks xs ys).Pairwise (· ≤ ·) :=
    (TimeOrder.distinctTicks_ordered _).imp (fun h => Nat.le_of_lt h)
  unfold firstMatchFast
  rw [matchScan_eq _ _ (stepPair (Cursor.start a xs,Cursor.start b ys)) _ ord (fun _ _ => rfl)]
  simp [firstMatch?,stepPair,start_through]

private theorem sampledMatch (t : Nat) (hit : p (valueAt a xs t) (valueAt b ys t)) :
    ∃ u ∈ sampleTicks xs ys, u ≤ t ∧ p (valueAt a xs u) (valueAt b ys u) := by
  induction t with
  | zero => exact ⟨0,(mem_sampleTicks ..).mpr (.inl rfl),Nat.le_refl _,hit⟩
  | succ t ih =>
    by_cases h : t+1 ∈ sampleTicks xs ys
    · exact ⟨_,h,Nat.le_refl _,hit⟩
    rw [mem_sampleTicks,not_or,not_or] at h
    rw [valueAt_succ_of_not_mem a xs t h.2.1,valueAt_succ_of_not_mem b ys t h.2.2] at hit
    obtain ⟨u,m,le,ok⟩ := ih hit
    exact ⟨u,m,Nat.le_succ_of_le le,ok⟩

theorem firstMatch?_eq_none :
    firstMatch? a xs b ys p = none ↔ ∀ t, p (valueAt a xs t) (valueAt b ys t) = false := by
  simp only [firstMatch?,prepare_eq,List.find?_eq_none,Bool.not_eq_true]
  constructor
  · intro miss t
    rw [← Bool.not_eq_true]
    intro h
    obtain ⟨u,m,_,hit⟩ := sampledMatch a xs b ys p t h
    simp [miss u m] at hit
  · exact fun miss t _ => miss t

theorem firstMatch?_spec {t : Nat} (found : firstMatch? a xs b ys p = some t) :
    p (valueAt a xs t) (valueAt b ys t) ∧
    ∀ u < t, p (valueAt a xs u) (valueAt b ys u) = false := by
  simp only [firstMatch?,prepare_eq,List.find?_eq_some_iff_append,Bool.not_eq_true'] at found
  obtain ⟨hit,pre,post,eq,prior⟩ := found
  refine ⟨hit,?_⟩
  intro u lt
  rw [← Bool.not_eq_true]
  intro h
  obtain ⟨v,m,le,ok⟩ := sampledMatch a xs b ys p u h
  have sorted : (sampleTicks xs ys).Pairwise (· < ·) := TimeOrder.distinctTicks_ordered _
  rw [eq,List.mem_append,List.mem_cons] at m
  rw [eq,List.pairwise_append,List.pairwise_cons] at sorted
  rcases m with before | rfl | after
  · simp [prior v before] at ok
  · omega
  · have := sorted.2.1.1 v after
    omega

end

section
variable [DecidableEq S] (a : S) (xs : Timeline Nat S) (b : S) (ys : Timeline Nat S)

/-- Compare two replays from possibly different initial values. -/
def firstDifference? := firstMatch? a xs b ys fun x y => decide (x ≠ y)

theorem firstDifference?_eq_none :
    firstDifference? a xs b ys = none ↔ ∀ t, valueAt a xs t = valueAt b ys t := by
  simp [firstDifference?,firstMatch?_eq_none]

theorem firstDifference?_spec {t : Nat} (found : firstDifference? a xs b ys = some t) :
    valueAt a xs t ≠ valueAt b ys t ∧ ∀ u < t, valueAt a xs u = valueAt b ys u := by
  simpa using firstMatch?_spec a xs b ys (fun x y => decide (x ≠ y)) found

end

end Gamelib.Timed
