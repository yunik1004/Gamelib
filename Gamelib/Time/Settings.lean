import Gamelib.Core.Grouping
import Gamelib.Time.Runs
import Gamelib.Core.BudgetIndex
import Gamelib.Time.Partition
import Gamelib.Time.Capacity

namespace Gamelib

variable {S I T : Type}

namespace Timed

/-- Read the latest assignment through this tick. The last input wins ties. -/
def valueAt (initial : S) (changes : Timeline Nat S) (t : Nat) : S :=
  let sorted := changes.mergeSort noLater
  (((sorted.filter (·.atTime ≤ t)).getLast?).map (·.event)).getD initial

theorem valueAt_stable (initial : S) (changes : Timeline Nat S) {t u : Nat}
    (same : ∀ c ∈ changes, c.atTime ≤ t ↔ c.atTime ≤ u) :
    valueAt initial changes t = valueAt initial changes u := by
  unfold valueAt
  have eq : (changes.mergeSort noLater).filter (·.atTime ≤ t) =
      (changes.mergeSort noLater).filter (·.atTime ≤ u) := by
    rw [filter_sort,filter_sort]
    congr 1
    apply List.filter_congr
    intro c m
    simp [same c m]
  simp only [eq]

theorem valueAt_assignment (initial : S) (changes : Timeline Nat S) (t : Nat)
    {x : Timed Nat S} (last : (changes.filter (·.atTime == t)).getLast? = some x) :
    valueAt initial changes t = x.event := by
  rw [← sort_at_tick] at last
  simp only [valueAt]
  cases t with
  | zero =>
    have eq : (fun p : Timed Nat S => decide (p.atTime ≤ 0)) = (fun p => p.atTime == 0) := by
      funext p
      apply Bool.eq_iff_iff.mpr; simp
    rw [eq,last]; rfl
  | succ t =>
    have split := sort_split t changes
    rw [← filter_sort,← filter_sort] at split
    rw [split,List.filter_append,List.filter_filter,List.filter_filter] at last ⊢
    have a : (fun p : Timed Nat S => (p.atTime == t+1) && decide (p.atTime ≤ t)) =
        fun _ => false := by funext p; simp; omega
    have b : (fun p : Timed Nat S => decide (p.atTime ≤ t+1) && decide (t < p.atTime)) =
        fun p => (p.atTime == t+1) && decide (t < p.atTime) := by
      funext p
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [a,List.filter_eq_nil_iff.mpr (by simp),List.nil_append] at last
    rw [b,List.getLast?_append,last]
    rfl

private theorem atZero (initial : S) (xs : Timeline Nat S)
    (miss : 0 ∉ xs.map Timed.atTime) : valueAt initial xs 0 = initial := by
  have empty : (xs.mergeSort noLater).filter (·.atTime ≤ 0) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x m le
    have zero : x.atTime = 0 := by simpa using le
    exact miss (List.mem_map.mpr ⟨x,List.mem_mergeSort.mp m,zero⟩)
  simp only [valueAt,empty]
  rfl

private theorem unchanged (initial : S) (xs : Timeline Nat S) (t : Nat)
    (miss : t+1 ∉ xs.map Timed.atTime) :
    valueAt initial xs (t+1) = valueAt initial xs t := by
  apply valueAt_stable
  intro x hx
  have ne : x.atTime ≠ t+1 := fun eq => miss (List.mem_map.mpr ⟨x,hx,eq⟩)
  omega

/-- Replay samples at any set of ticks covering all changes, including an
initial assignment at zero when the initial value differs from the sample. -/
theorem replaySamples (initial : S) (ticks : List Nat) (sample : Nat → S)
    (start : 0 ∉ ticks → initial = sample 0)
    (stable : ∀ t, t+1 ∉ ticks → sample t = sample (t+1)) (t : Nat) :
    valueAt initial (ticks.map fun k => Timed.mk k (sample k)) t = sample t := by
  let xs := ticks.map fun k => Timed.mk k (sample k)
  have times : xs.map Timed.atTime = ticks := by simp [xs,Function.comp_def]
  have hit (k : Nat) (m : k ∈ ticks) : valueAt initial xs k = sample k := by
    let hits := xs.filter (·.atTime == k)
    have nonempty : hits ≠ [] := by
      have h : Timed.mk k (sample k) ∈ hits :=
        List.mem_filter.mpr ⟨List.mem_map_of_mem m,by simp⟩
      exact List.ne_nil_of_mem h
    have last := List.getLast?_eq_some_getLast nonempty
    obtain ⟨mem,eq⟩ := List.mem_filter.mp (List.mem_of_getLast? last)
    rw [valueAt_assignment _ _ _ last]
    have event (x) (hx : x ∈ xs) : x.event = sample x.atTime := by
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      rfl
    rw [event _ mem,beq_iff_eq.mp eq]
  change valueAt initial xs t = sample t
  induction t with
  | zero =>
    by_cases m : 0 ∈ ticks
    · exact hit _ m
    rw [atZero _ _ (by rwa [times]),start m]
  | succ t ih =>
    by_cases m : t+1 ∈ ticks
    · exact hit _ m
    rw [unchanged _ _ _ (by rwa [times]),ih,stable t m]

/-- Current value and the chronological assignments strictly after a tick. -/
structure Cursor (S : Type) where
  value : S
  remaining : Timeline Nat S
  deriving Repr, DecidableEq

-- Each cursor shares the tail of the sorted input. Later writes take priority.
private def snapshots : Timeline Nat S → List (Nat × Cursor S) → List (Nat × Cursor S)
  | [], acc => acc
  | x :: xs, acc => snapshots xs ((x.atTime,⟨x.event,xs⟩) :: acc)

structure SettingIndex (S : Type) where
  lookup : Nat → Cursor S

/-- Sort and index once for repeated queries, including seeks in reverse time. -/
@[noinline] def prepare (initial : S) (changes : Timeline Nat S) : SettingIndex S :=
  let xs := changes.mergeSort noLater
  let index := BudgetIndex.inOrder Prod.fst (snapshots xs [])
  ⟨fun t => ((index.lookup t).map Prod.snd).getD ⟨initial,xs⟩⟩

private theorem skip (xs : Timeline Nat S) (t : Nat) (acc : List (Nat × Cursor S))
    (late : ∀ x ∈ xs, t < x.atTime) :
    (snapshots xs acc).find? (fun a => a.1 ≤ t) = acc.find? (fun a => a.1 ≤ t) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp late
    rw [snapshots,ih _ rest,List.find?_cons]
    simp [Nat.not_le.mpr h]

private theorem seek (xs : Timeline Nat S) (t : Nat) (acc : List (Nat × Cursor S))
    (fallback : Cursor S) (initial : S)
    (ordered : xs.Pairwise fun a b => a.atTime ≤ b.atTime)
    (prev : ((acc.find? fun a => a.1 ≤ t).map Prod.snd).getD fallback = ⟨initial,xs⟩) :
    (((snapshots xs acc).find? fun a => a.1 ≤ t).map Prod.snd).getD fallback =
      ⟨(((xs.filter (·.atTime ≤ t)).getLast?).map (·.event)).getD initial,
        xs.filter (t < ·.atTime)⟩ := by
  induction xs generalizing initial acc with
  | nil => exact prev
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    by_cases due : x.atTime ≤ t
    · rw [snapshots,ih _ x.event rest (by simp [due])]
      simp only [List.filter_cons,decide_eq_true due,ite_true,List.getLast?_cons,
        decide_eq_false (Nat.not_lt.mpr due),Bool.false_eq_true,ite_false]
      cases (xs.filter (·.atTime ≤ t)).getLast? <;> rfl
    · have late : ∀ y ∈ x :: xs, t < y.atTime :=
        List.forall_mem_cons.mpr ⟨by omega,fun y m => by have := first y m; omega⟩
      rw [skip _ _ _ late,prev,List.filter_eq_nil_iff.mpr (by simpa using late),
        List.filter_eq_self.mpr (by simpa using late)]
      rfl

theorem prepare_eq (initial : S) (changes : Timeline Nat S) (t : Nat) :
    (prepare initial changes).lookup t =
      ⟨valueAt initial changes t,(changes.mergeSort noLater).filter (t < ·.atTime)⟩ := by
  simp only [prepare,BudgetIndex.lookup_inOrder]
  exact seek _ _ [] _ initial (sort_ordered changes) rfl

private def sortedTimes (times : List Nat) := (distinctFirst times).mergeSort (· ≤ ·)

private theorem sortedTimes_ordered (times : List Nat) :
    (sortedTimes times).Pairwise (· < ·) := by
  let ts := distinctFirst times
  have sorted : (sortedTimes times).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun x y : Nat => x ≤ y)
      (by simp; intros; omega) (by simp; intros; omega) ts).imp (by simp)
  have nd : ts.Nodup := by unfold ts; rw [distinctFirst_eq]; exact eraseDups_nodup _
  have unique : (sortedTimes times).Nodup := (List.mergeSort_perm ts _).nodup_iff.mpr nd
  exact (sorted.and unique).imp (by simp; intros; omega)

section
variable {A B C : Type} (a : A) (xs : Timeline Nat A) (b : B) (ys : Timeline Nat B)
  (f : A → B → C)

private def unionTicks :=
  sortedTimes (xs.map Timed.atTime ++ ys.map Timed.atTime)

private theorem mem_unionTicks (t : Nat) :
    t ∈ unionTicks xs ys ↔ t ∈ xs.map Timed.atTime ∨ t ∈ ys.map Timed.atTime := by
  rw [unionTicks,sortedTimes,List.mem_mergeSort,distinctFirst_eq,List.mem_eraseDups,List.mem_append]

/-- Combine two independent settings after all assignments at each tick.
Keep one update at every input timestamp, even if the output is unchanged. -/
def combine : Timeline Nat C :=
  let left := prepare a xs
  let right := prepare b ys
  (unionTicks xs ys).map fun t => ⟨t,f (left.lookup t).value (right.lookup t).value⟩

theorem combine_times (t : Nat) :
    t ∈ (combine a xs b ys f).map Timed.atTime ↔
      t ∈ xs.map Timed.atTime ∨ t ∈ ys.map Timed.atTime := by
  have eq : (combine a xs b ys f).map Timed.atTime = unionTicks xs ys := by simp [combine,Function.comp_def]
  rw [eq,mem_unionTicks]

theorem combine_ordered :
    ((combine a xs b ys f).map Timed.atTime).Pairwise (· < ·) := by
  simp [combine,Function.comp_def]
  exact sortedTimes_ordered _

theorem combine_replay (t : Nat) :
    valueAt (f a b) (combine a xs b ys f) t = f (valueAt a xs t) (valueAt b ys t) := by
  simp only [combine,prepare_eq]
  apply replaySamples (f a b) (unionTicks xs ys) (fun u => f (valueAt a xs u) (valueAt b ys u))
  · intro miss
    rw [mem_unionTicks,not_or] at miss
    rw [atZero a xs miss.1,atZero b ys miss.2]
  · intro u miss
    rw [mem_unionTicks,not_or] at miss
    rw [unchanged a xs u miss.1,unchanged b ys u miss.2]

end

section
variable (tracks : List (S × Timeline Nat S)) (render : List S → T)

private def allTimes :=
  sortedTimes (tracks.flatMap fun track => track.2.map Timed.atTime)

private theorem mem_allTimes (t : Nat) :
    t ∈ allTimes tracks ↔ ∃ track ∈ tracks, t ∈ track.2.map Timed.atTime := by
  rw [allTimes,sortedTimes,List.mem_mergeSort,distinctFirst_eq,List.mem_eraseDups,List.mem_flatMap]

/-- Render once per distinct assignment tick using the latest value of each
track in input order. Repeated tracks occupy separate positions. -/
def combineMany : Timeline Nat T :=
  let indices := tracks.map fun track => prepare track.1 track.2
  (allTimes tracks).map fun t => ⟨t,render (indices.map fun i => (i.lookup t).value)⟩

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
  exact sortedTimes_ordered _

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
    exact (atZero _ _ fun h => miss ((mem_allTimes ..).mpr ⟨track,m,h⟩)).symm
  · intro u miss
    congr 1
    apply List.map_congr_left
    intro track m
    exact (unchanged _ _ _ fun h => miss ((mem_allTimes ..).mpr ⟨track,m,h⟩)).symm

end

section
variable [DecidableEq S] (initial : S) (xs : Timeline Nat S)

private def changed (initial : S) (sample : Nat → S) (t : Nat) :=
  decide (sample t ≠ if t = 0 then initial else sample (t-1))

/-- Keep the last assignment at each tick only if it changes the effective value. -/
def compact : Timeline Nat S :=
  let index := prepare initial xs
  let sample := fun t => (index.lookup t).value
  ((sortedTimes (xs.map Timed.atTime)).filter (changed initial sample)).map
    fun t => ⟨t,sample t⟩

private def changeTimes :=
  (sortedTimes (xs.map Timed.atTime)).filter (changed initial (valueAt initial xs))

private theorem compact_eq :
    compact initial xs = (changeTimes initial xs).map (fun t => ⟨t,valueAt initial xs t⟩) := by
  simp only [compact,changeTimes,prepare_eq]

omit [DecidableEq S] in
private theorem change_requires (t : Nat)
    (h : valueAt initial xs t ≠ if t = 0 then initial else valueAt initial xs (t-1)) :
    t ∈ xs.map Timed.atTime := by
  apply Classical.byContradiction
  intro miss
  apply h
  cases t with
  | zero => exact atZero initial xs miss
  | succ t => simpa using unchanged initial xs t miss

private theorem mem_changeTimes (t : Nat) :
    t ∈ changeTimes initial xs ↔
      valueAt initial xs t ≠ if t = 0 then initial else valueAt initial xs (t-1) := by
  simp only [changeTimes,sortedTimes,List.mem_filter,List.mem_mergeSort,distinctFirst_eq,
    List.mem_eraseDups,changed,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨change_requires initial xs t h,h⟩⟩

theorem compact_times (t : Nat) :
    t ∈ (compact initial xs).map Timed.atTime ↔
      valueAt initial xs t ≠ if t = 0 then initial else valueAt initial xs (t-1) := by
  simpa [compact_eq,Function.comp_def] using mem_changeTimes initial xs t

private theorem changeTimes_ordered : (changeTimes initial xs).Pairwise (· < ·) :=
  (sortedTimes_ordered _).filter _

theorem compact_ordered : ((compact initial xs).map Timed.atTime).Pairwise (· < ·) := by
  simpa [compact_eq,Function.comp_def] using changeTimes_ordered initial xs

theorem compact_replay (t : Nat) : valueAt initial (compact initial xs) t = valueAt initial xs t := by
  rw [compact_eq]
  apply replaySamples
  · intro miss
    simp [mem_changeTimes] at miss
    exact miss.symm
  · intro u miss
    simp [mem_changeTimes] at miss
    exact miss.symm

private theorem changeTimes_nodup : (changeTimes initial xs).Nodup :=
  (changeTimes_ordered initial xs).imp fun h => Nat.ne_of_lt h

/-- No timeline with the same initial value and replay can use fewer assignments. -/
theorem compact_minimal (ys : Timeline Nat S)
    (same : ∀ t, valueAt initial xs t = valueAt initial ys t) :
    (compact initial xs).length ≤ ys.length := by
  have sub : changeTimes initial xs ⊆ ys.map Timed.atTime := by
    intro t m
    rw [mem_changeTimes,same,same] at m
    exact change_requires initial ys t m
  rw [compact_eq,List.length_map]
  simpa using (changeTimes_nodup initial xs).length_le_of_subset sub

/-- Equality of compact timelines decides equality of replay at every tick. -/
theorem compact_eq_iff (ys : Timeline Nat S) :
    compact initial xs = compact initial ys ↔ ∀ t, valueAt initial xs t = valueAt initial ys t := by
  constructor
  · intro eq t
    rw [← compact_replay initial xs,eq,compact_replay]
  · intro same
    have eq : changeTimes initial xs = changeTimes initial ys := by
      apply List.Perm.eq_of_pairwise (le := (· < ·)) (by intros; omega)
        (changeTimes_ordered ..) (changeTimes_ordered ..)
      apply (List.perm_ext_iff_of_nodup (changeTimes_nodup ..) (changeTimes_nodup ..)).mpr
      intro t
      simp only [mem_changeTimes,same]
    simp only [compact_eq,eq,same]

theorem compact_idem : compact initial (compact initial xs) = compact initial xs :=
  (compact_eq_iff ..).mpr (compact_replay initial xs)

end

section
variable {A B : Type} (a : A) (xs : Timeline Nat A) (b : B) (ys : Timeline Nat B)
  (p : A → B → Bool)

private def sampleTicks :=
  sortedTimes (0 :: (xs.map Timed.atTime ++ ys.map Timed.atTime))

private theorem mem_sampleTicks (t : Nat) :
    t ∈ sampleTicks xs ys ↔ t = 0 ∨ t ∈ xs.map Timed.atTime ∨ t ∈ ys.map Timed.atTime := by
  rw [sampleTicks,sortedTimes,List.mem_mergeSort,distinctFirst_eq,List.mem_eraseDups,
    List.mem_cons,List.mem_append]

/-- First tick where the two effective settings satisfy a predicate, including tick zero. -/
def firstMatch? : Option Nat :=
  let left := prepare a xs
  let right := prepare b ys
  (sampleTicks xs ys).find? fun t => p (left.lookup t).value (right.lookup t).value

private theorem sampledMatch (t : Nat) (hit : p (valueAt a xs t) (valueAt b ys t)) :
    ∃ u ∈ sampleTicks xs ys, u ≤ t ∧ p (valueAt a xs u) (valueAt b ys u) := by
  induction t with
  | zero => exact ⟨0,(mem_sampleTicks ..).mpr (.inl rfl),Nat.le_refl _,hit⟩
  | succ t ih =>
    by_cases h : t+1 ∈ sampleTicks xs ys
    · exact ⟨_,h,Nat.le_refl _,hit⟩
    rw [mem_sampleTicks,not_or,not_or] at h
    rw [unchanged a xs t h.2.1,unchanged b ys t h.2.2] at hit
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
  have sorted : (sampleTicks xs ys).Pairwise (· < ·) := sortedTimes_ordered _
  rw [eq,List.mem_append,List.mem_cons] at m
  rw [eq,List.pairwise_append,List.pairwise_cons] at sorted
  rcases m with before | rfl | after
  · simp [prior v before] at ok
  · omega
  · have := sorted.2.1.1 v after
    omega

/-- Maximal intervals inside the query where the two settings satisfy the predicate. -/
def matchRuns (w : Window) : List Window :=
  let left := prepare a xs
  let right := prepare b ys
  Window.runs ((w.partition (xs.map Timed.atTime ++ ys.map Timed.atTime)).filter fun s =>
    p (left.lookup s.start).value (right.lookup s.start).value)

theorem matchRuns_spec (w : Window) :
    let ws := matchRuns a xs b ys p w
    ws.Pairwise (fun u v => u.stop < v.start) ∧
      ∀ t, (∃ s ∈ ws, s.active t) ↔ w.active t ∧ p (valueAt a xs t) (valueAt b ys t) := by
  simp only [matchRuns,prepare_eq]
  refine ⟨(Window.runs_spec _).1,fun t => ?_⟩
  let cuts := xs.map Timed.atTime ++ ys.map Timed.atTime
  rw [(Window.runs_spec _).2,w.active_partition cuts t]
  have same (s : Window) (m : s ∈ w.partition cuts) (on : s.active t) :
      p (valueAt a xs t) (valueAt b ys t) = p (valueAt a xs s.start) (valueAt b ys s.start) := by
    congr 1
    · exact valueAt_stable a xs fun c hc =>
        Window.partition_stable m on _ (List.mem_append_left _ (List.mem_map_of_mem hc))
    · exact valueAt_stable b ys fun c hc =>
        Window.partition_stable m on _ (List.mem_append_right _ (List.mem_map_of_mem hc))
  simp only [List.mem_filter]
  constructor
  · rintro ⟨s,⟨m,hit⟩,on⟩
    exact ⟨⟨s,m,on⟩,(same s m on).trans hit⟩
  · rintro ⟨⟨s,m,on⟩,hit⟩
    exact ⟨s,⟨m,(same s m on).symm.trans hit⟩,on⟩

theorem matchTicks_eq (w : Window) :
    Window.totalTicks (matchRuns a xs b ys p w) =
      ((List.range' w.start (w.stop-w.start)).filter fun t =>
        p (valueAt a xs t) (valueAt b ys t)).length :=
  Window.totalTicks_eq _ (matchRuns_spec ..).1 _ _ (matchRuns_spec ..).2

theorem matchContinuous_iff (w : Window) (need : Nat) :
    Window.continuous (matchRuns a xs b ys p w) need ↔
      ∃ start, ∀ t, start ≤ t → t < start+need →
        w.active t ∧ p (valueAt a xs t) (valueAt b ys t) := by
  have h := matchRuns_spec a xs b ys p w
  simp only [Window.continuous_iff _ h.1,h.2]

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

/-- Run a fixed-setting check on each part of the query. Times stay absolute. -/
def firstFailure? (initial : S) (changes : Timeline Nat S)
    (check : S → Window → Option Nat) (w : Window) :=
  let index := prepare initial changes
  ((w.partition (changes.map (·.atTime))).filterMap fun s =>
    check (index.lookup s.start).value s).min?

theorem firstFailure_spec (initial : S) (changes : Timeline Nat S)
    (check : S → Window → Option Nat) (ok : S → Nat → Prop)
    (spec : ∀ state s, match check state s with
      | none => ∀ t, s.active t → ok state t
      | some t => s.active t ∧ ¬ok state t ∧ ∀ u, s.active u → u < t → ok state u)
    (w : Window) :
    match firstFailure? initial changes check w with
    | none => ∀ t, w.active t → ok (valueAt initial changes t) t
    | some t => w.active t ∧ ¬ok (valueAt initial changes t) t ∧
        ∀ u, w.active u → u < t → ok (valueAt initial changes u) u := by
  let cuts := changes.map (·.atTime)
  let state := valueAt initial changes
  let hits := (w.partition cuts).filterMap fun s => check (state s.start) s
  have same (s : Window) (m : s ∈ w.partition cuts) (t : Nat) (on : s.active t) :
      state t = state s.start :=
    valueAt_stable initial changes fun c hc =>
      Window.partition_stable m on c.atTime (List.mem_map_of_mem hc)
  have before (t : Nat) (on : w.active t) (early : ∀ n ∈ hits, t < n) : ok (state t) t := by
    obtain ⟨s,m,active⟩ := (w.active_partition cuts t).mp on
    rw [same s m t active]
    have h := spec (state s.start) s
    cases eq : check (state s.start) s with
    | none => rw [eq] at h; exact h t active
    | some n =>
      rw [eq] at h
      exact h.2.2 t active (early n (List.mem_filterMap.mpr ⟨s,m,eq⟩))
  simp only [firstFailure?,prepare_eq]
  change match hits.min? with
    | none => ∀ t, w.active t → ok (state t) t
    | some t => w.active t ∧ ¬ok (state t) t ∧ ∀ u, w.active u → u < t → ok (state u) u
  cases eq : hits.min? with
  | none =>
    intro t on
    exact before t on (by simp [List.min?_eq_none_iff.mp eq])
  | some t =>
    obtain ⟨mem,least⟩ := List.min?_eq_some_iff.mp eq
    obtain ⟨s,m,found⟩ := List.mem_filterMap.mp mem
    have h := spec (state s.start) s
    rw [found] at h
    exact ⟨(w.active_partition cuts t).mpr ⟨s,m,h.1⟩,by rw [same s m t h.1]; exact h.2.1,
      fun u on lt => before u on fun n hn => Nat.lt_of_lt_of_le lt (least n hn)⟩

/-- Select absolute-time windows from the active setting. Clip at assignment
boundaries, then merge touching runs even across a change of setting. -/
def selectRuns (initial : S) (changes : Timeline Nat S) (spans : S → List Window) (w : Window) :=
  let index := prepare initial changes
  Window.runs ((w.partition (changes.map (·.atTime))).flatMap fun part =>
    Window.commonRuns [part] (spans (index.lookup part.start).value))

theorem selectRuns_spec (initial : S) (changes : Timeline Nat S) (spans : S → List Window)
    (w : Window) :
    let ws := selectRuns initial changes spans w
    ws.Pairwise (fun u v => u.stop < v.start) ∧
      ∀ t, (∃ v ∈ ws, v.active t) ↔
        w.active t ∧ ∃ v ∈ spans (valueAt initial changes t), v.active t := by
  simp only [selectRuns,prepare_eq]
  refine ⟨(Window.runs_spec _).1,fun t => ?_⟩
  rw [(Window.runs_spec _).2]
  let cuts := changes.map (·.atTime)
  have same (s : Window) (m : s ∈ w.partition cuts) (on : s.active t) :
      valueAt initial changes t = valueAt initial changes s.start :=
    valueAt_stable initial changes fun c hc =>
      Window.partition_stable m on c.atTime (List.mem_map_of_mem hc)
  constructor
  · rintro ⟨v,m,on⟩
    obtain ⟨s,ms,mv⟩ := List.mem_flatMap.mp m
    obtain ⟨⟨u,mu,hit⟩,rest⟩ := (Window.commonRuns_iff ..).mp ⟨v,mv,on⟩
    have eq := List.mem_singleton.mp mu; subst u
    rw [same s ms hit]
    exact ⟨(w.active_partition cuts t).mpr ⟨s,ms,hit⟩,rest⟩
  · rintro ⟨on,rest⟩
    obtain ⟨s,m,hit⟩ := (w.active_partition cuts t).mp on
    rw [same s m hit] at rest
    obtain ⟨v,mv,h⟩ := (Window.commonRuns_iff [s] _ t).mpr ⟨⟨s,by simp,hit⟩,rest⟩
    exact ⟨v,List.mem_flatMap.mpr ⟨s,m,mv⟩,h⟩

end Timed

namespace Booking

variable (initial : S) (changes : Timeline Nat S) (keep : S → I → T → Bool)

/-- Split active holds at setting changes. Time keeps advancing while a hold is hidden. -/
def selectBy (plan : List (Booking I T)) : List (Booking I T) :=
  let cuts := changes.map (·.atTime)
  let state := Timed.valueAt initial changes
  plan.flatMap fun b =>
    ((b.slot.partition cuts).filter fun s => keep (state s.start) b.owner b.task).map
      fun s => { b with slot := s }

private theorem one [DecidableEq I] (owner : I) (b : Booking I T) (t : Nat) :
    Capacity.activeAt owner (selectBy initial changes keep [b]) t =
      (Capacity.activeAt owner [b] t).filter (keep (Timed.valueAt initial changes t) owner) := by
  let parts := b.slot.partition (changes.map (·.atTime))
  have eq : (parts.filter fun s =>
        (b.owner == owner && s.active t) &&
        keep (Timed.valueAt initial changes s.start) b.owner b.task) =
      (parts.filter fun s => (b.owner == owner && keep (Timed.valueAt initial changes t) b.owner b.task) && s.active t) := by
    apply List.filter_congr
    intro s m
    cases on : s.active t with
    | false => simp
    | true =>
      have stable := Timed.valueAt_stable initial changes (t := t) (u := s.start)
        (fun c hc => Window.partition_stable m on c.atTime (List.mem_map_of_mem hc))
      simp [stable,Bool.and_comm]
  simp only [Capacity.activeAt,selectBy,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.filter_map,List.filter_filter,Function.comp_def,List.map_map]
  rw [eq,← List.filter_filter]
  have count : (parts.filter (·.active t)).length = if b.slot.active t then 1 else 0 :=
    Window.partition_count ..
  cases h : b.slot.active t <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] at count
  · rw [List.length_eq_zero_iff.mp count]; simp [h]
  · obtain ⟨s,hs⟩ := List.length_eq_one_iff.mp count
    rw [hs]
    by_cases same : b.owner = owner <;> simp [same,List.filter_cons,h] <;> split <;> rfl

theorem activeAt_selectBy [DecidableEq I] (owner : I) (plan : List (Booking I T)) (t : Nat) :
    Capacity.activeAt owner (selectBy initial changes keep plan) t =
      (Capacity.activeAt owner plan t).filter (keep (Timed.valueAt initial changes t) owner) := by
  induction plan with
  | nil => simp [selectBy,Capacity.activeAt]
  | cons b bs ih =>
    have add (xs ys : List (Booking I T)) :
        Capacity.activeAt owner (xs ++ ys) t =
          Capacity.activeAt owner xs t ++ Capacity.activeAt owner ys t := by
      simp [Capacity.activeAt]
    rw [show b :: bs = [b] ++ bs from rfl,show selectBy initial changes keep ([b] ++ bs) =
      selectBy initial changes keep [b] ++ selectBy initial changes keep bs by simp [selectBy],
      add,add,List.filter_append,one,ih]

private def readThrough (state : S) (xs : Timeline Nat S) (t : Nat) :=
  (((xs.filter (·.atTime ≤ t)).getLast?).map (·.event)).getD state

private theorem read_head (x : Timed Nat S) (xs : Timeline Nat S) (t : Nat)
    (due : x.atTime ≤ t) :
    readThrough initial (x :: xs) t = readThrough x.event xs t := by
  simp only [readThrough,List.filter_cons,decide_eq_true due,ite_true,List.getLast?_cons]
  cases (xs.filter (·.atTime ≤ t)).getLast? <;> rfl

private theorem read_before (t : Nat) (future : ∀ x ∈ changes, t < x.atTime) :
    readThrough initial changes t = initial := by
  unfold readThrough
  rw [List.filter_eq_nil_iff.mpr (by simpa using future)]
  rfl

private def selectParts (b : Booking I T) :=
  ((b.slot.partition (changes.map (·.atTime))).filter fun s =>
    keep (readThrough initial changes s.start) b.owner b.task).map fun s => { b with slot := s }

private theorem advance (x : Timed Nat S) (b : Booking I T) (due : x.atTime ≤ b.slot.start) :
    (((b.slot.partition (changes.map (·.atTime))).filter fun s =>
      keep (readThrough initial (x :: changes) s.start) b.owner b.task).map
        fun s => { b with slot := s }) = selectParts x.event changes keep b := by
  unfold selectParts
  congr 1
  apply List.filter_congr
  intro s m
  rw [read_head initial x changes _ (Nat.le_trans due (Window.partition_start m))]

/-- Process equal-time assignments before emitting the next nonempty hold. -/
private def scan (state : S) (b : Booking I T) : Timeline Nat S → List (Booking I T)
  | [] => if keep state b.owner b.task then [b] else []
  | x :: xs =>
    if h : b.slot.start < x.atTime then
      if e : x.atTime < b.slot.stop then
        let rest := scan x.event { b with slot := ⟨x.atTime,b.slot.stop,e⟩ } xs
        if keep state b.owner b.task then
          { b with slot := ⟨b.slot.start,x.atTime,h⟩ } :: rest
        else rest
      else if keep state b.owner b.task then [b] else []
    else scan x.event b xs

private theorem scan_eq (b : Booking I T)
    (ordered : changes.Pairwise fun x y => x.atTime ≤ y.atTime) :
    scan keep initial b changes = selectParts initial changes keep b := by
  induction changes generalizing initial b with
  | nil =>
    have eq : b.slot.partition [] = [b.slot] := Window.partition_after _ _ (by simp)
    simp [scan,selectParts,eq,readThrough,List.filter_cons]
    split <;> rfl
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    have sorted : (x.atTime :: xs.map (·.atTime)).Pairwise (· ≤ ·) := by
      rw [← List.map_cons (f := Timed.atTime),List.pairwise_map]
      exact ordered
    rw [scan]
    unfold selectParts
    rw [List.map_cons]
    by_cases start : b.slot.start < x.atTime
    · have early := read_before initial (x :: xs) b.slot.start
        (List.forall_mem_cons.mpr ⟨start,fun y m => Nat.lt_of_lt_of_le start (first y m)⟩)
      rw [dite_eq_left start]
      by_cases stop : x.atTime < b.slot.stop
      · let next := { b with slot := ⟨x.atTime,b.slot.stop,stop⟩ }
        rw [dite_eq_left stop,Window.partition_cons _ _ _ sorted,dite_eq_left ⟨start,stop⟩,
          List.filter_cons]
        simp only [early,ih _ _ rest]
        have tail := advance initial xs keep x next (Nat.le_refl _)
        split <;> try rw [List.map_cons]
        all_goals exact (by rw [← tail])
      · have late : ∀ n ∈ x.atTime :: xs.map (·.atTime), b.slot.stop ≤ n := by
          simp only [List.forall_mem_cons,List.forall_mem_map]
          exact ⟨by omega,fun y m => Nat.le_trans (by omega) (first y m)⟩
        rw [dite_eq_right stop,Window.partition_after _ _ late,List.filter_cons,early]
        split <;> rfl
    · rw [dite_eq_right start,Window.partition_cons _ _ _ sorted,
        dite_eq_right (by omega),advance initial xs keep x b (by omega)]
      exact ih x.event b rest

private def sortedSelection (plan : List (Booking I T)) :=
  let sorted := changes.mergeSort Timed.noLater
  plan.flatMap fun b => scan keep initial b sorted

private theorem scan_suffix (b : Booking I T)
    (ordered : changes.Pairwise fun x y => x.atTime ≤ y.atTime) :
    scan keep (readThrough initial changes b.slot.start) b
      (changes.filter (b.slot.start < ·.atTime)) = scan keep initial b changes := by
  induction changes generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    by_cases due : x.atTime ≤ b.slot.start
    · rw [read_head initial x xs _ due,List.filter_cons,ite_eq_right (by simp [Nat.not_lt.mpr due]),
        ih x.event rest,scan,dite_eq_right (Nat.not_lt.mpr due)]
    · have late : ∀ y ∈ x :: xs, b.slot.start < y.atTime :=
        List.forall_mem_cons.mpr ⟨by omega,fun y m => by have := first y m; omega⟩
      rw [read_before _ _ _ late,List.filter_eq_self.mpr (by simpa using late)]

private def indexedSelection (plan : List (Booking I T)) :=
  let seek := Timed.prepare initial changes
  plan.flatMap fun b =>
    let cursor := seek.lookup b.slot.start
    scan keep cursor.value b cursor.remaining

private theorem indexed_eq (plan : List (Booking I T)) :
    indexedSelection initial changes keep plan = sortedSelection initial changes keep plan := by
  simp only [indexedSelection,sortedSelection]
  congr 1
  funext b
  simp only [Timed.prepare_eq]
  exact scan_suffix initial _ keep b (Timed.sort_ordered changes)

@[csimp] private theorem selectBy_fast : @selectBy = @indexedSelection := by
  funext S I T initial changes keep plan
  rw [indexed_eq]
  unfold sortedSelection selectBy
  simp only [scan_eq _ _ _ _ (Timed.sort_ordered changes),selectParts,Timed.valueAt,readThrough]
  have eq (w : Window) :
      w.partition ((changes.mergeSort Timed.noLater).map (·.atTime)) =
      w.partition (changes.map (·.atTime)) := by
    unfold Window.partition
    rw [List.map_mergeSort (s := fun a b : Nat => decide (a ≤ b)) (by intros; rfl)]
    rw [List.mergeSort_of_pairwise (List.pairwise_mergeSort (le := fun a b : Nat => a ≤ b)
      (by simp; intros; omega) (by simp; intros; omega) _)]
  simp only [eq]

end Booking
end Gamelib
