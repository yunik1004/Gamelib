import Gamelib.Time.Partition
import Gamelib.Time.Runs.Duration
import Gamelib.Time.Runs.Intersection
import Gamelib.Time.Settings.Index

/-! Check and select intervals under changing settings. -/

namespace Gamelib.Timed

variable {S : Type}

-- Read the settings at the start of each part. The accumulator holds results
-- in reverse order, including the order within each emitted batch.
private def walkParts {C R : Type} (step : C → Nat → C) (emit : C → Window → List R)
    (cur : C) (acc : List R) : List Window → List R
  | [] => acc.reverse
  | s :: ss =>
    let next := step cur s.start
    walkParts step emit next ((emit next s).reverseAux acc) ss

private theorem walkParts_eq {C R : Type} (step : C → Nat → C) (emit : C → Window → List R)
    (forward : ∀ c a b, a ≤ b → step (step c a) b = step c b)
    (cur : C) (acc : List R) (parts : List Window)
    (ord : parts.Pairwise (fun a b => a.stop ≤ b.start)) :
    walkParts step emit cur acc parts =
      acc.reverse ++ parts.flatMap (fun s => emit (step cur s.start) s) := by
  induction parts generalizing cur acc with
  | nil => simp [walkParts]
  | cons s ss ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    have eq : ss.flatMap (fun u => emit (step (step cur s.start) u.start) u) =
        ss.flatMap (fun u => emit (step cur u.start) u) := by
      simp only [List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro u m
      rw [forward cur _ _ (Nat.le_trans (Nat.le_of_lt s.ordered) (first u m))]
    rw [walkParts,ih _ _ tail,eq]
    simp [List.reverseAux_eq]

section
variable {A B : Type} (a : A) (xs : Timeline Nat A) (b : B) (ys : Timeline Nat B)
  (p : A → B → Bool)

/-- Maximal intervals inside the query where the two settings satisfy the predicate. -/
def matchRuns (w : Window) : List Window :=
  let left := prepare a xs
  let right := prepare b ys
  Window.runs ((w.partition (xs.map Timed.atTime ++ ys.map Timed.atTime)).filter fun s =>
    p (left.lookup s.start).value (right.lookup s.start).value)

private def matchRunsFast (w : Window) : List Window :=
  Window.runs (walkParts
    (fun (c : Cursor A × Cursor B) t => (c.1.through t,c.2.through t))
    (fun c s => if p c.1.value c.2.value then [s] else [])
    (Cursor.start a xs,Cursor.start b ys) []
    (w.partition (xs.map Timed.atTime ++ ys.map Timed.atTime)))

private theorem flatMap_keep (parts : List Window) (keep : Window → Bool) :
    parts.flatMap (fun s => if keep s then [s] else []) = parts.filter keep := by
  induction parts with
  | nil => rfl
  | cons s ss ih => cases h : keep s <;> simp [h,ih]

@[csimp] private theorem matchRuns_fast : @matchRuns = @matchRunsFast := by
  funext A B a xs b ys p w
  unfold matchRunsFast
  rw [walkParts_eq _ _ _ _ _ _ (w.partition_ordered _)]
  · simp only [start_through,List.reverse_nil,List.nil_append]
    exact congrArg Window.runs (flatMap_keep _ _).symm
  · intro c x y le
    simp [Cursor.through_of_le _ _ _ le]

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

/-- Run a fixed-setting check on each part of the query. Times stay absolute. -/
def firstFailure? (initial : S) (changes : Timeline Nat S)
    (check : S → Window → Option Nat) (w : Window) :=
  let index := prepare initial changes
  ((w.partition (changes.map (·.atTime))).filterMap fun s =>
    check (index.lookup s.start).value s).min?

private def firstFailureFast (initial : S) (changes : Timeline Nat S)
    (check : S → Window → Option Nat) (w : Window) :=
  (walkParts Cursor.through (fun c s => (check c.value s).toList)
    (Cursor.start initial changes) [] (w.partition (changes.map Timed.atTime))).min?

private theorem flatMap_hits (parts : List Window) (f : Window → Option Nat) :
    parts.flatMap (fun s => (f s).toList) = parts.filterMap f := by
  induction parts with
  | nil => rfl
  | cons s ss ih => cases h : f s <;> simp [h,ih]

@[csimp] private theorem firstFailure_fast : @firstFailure? = @firstFailureFast := by
  funext S initial changes check w
  unfold firstFailureFast
  rw [walkParts_eq _ _ Cursor.through_of_le _ _ _ (w.partition_ordered _)]
  simp only [start_through,List.reverse_nil,List.nil_append]
  exact congrArg List.min? (flatMap_hits _ _).symm

/-- Stop at the first reported tick. Each check must return an absolute tick
inside its own half-open window or `none`. -/
def firstFailureWithin? (initial : S) (changes : Timeline Nat S)
    (check : S → Window → Option Nat) (w : Window)
    (_inside : ∀ s part t, check s part = some t → part.active t) :=
  firstFailure? initial changes check w

theorem firstFailureWithin?_eq (initial : S) (changes : Timeline Nat S)
    (check : S → Window → Option Nat) (w : Window)
    (inside : ∀ s part t, check s part = some t → part.active t) :
    firstFailureWithin? initial changes check w inside = firstFailure? initial changes check w :=
  rfl

private def findFailure (check : S → Window → Option Nat) (cur : Cursor S) :
    List Window → Option Nat
  | [] => none
  | s :: ss =>
    let next := cur.through s.start
    match check next.value s with
    | some t => some t
    | none => findFailure check next ss

private theorem findFailure_eq (check : S → Window → Option Nat) (cur : Cursor S)
    (read : Nat → Cursor S) (parts : List Window)
    (ord : parts.Pairwise (fun a b => a.stop ≤ b.start))
    (ok : ∀ s ∈ parts, cur.through s.start = read s.start) :
    findFailure check cur parts = parts.findSome? (fun s => check (read s.start).value s) := by
  induction parts generalizing cur with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp ok
    have eq := ih (cur.through s.start) tail fun u m =>
      (cur.through_of_le _ _ (Nat.le_trans (Nat.le_of_lt s.ordered) (first u m))).trans (rest u m)
    rw [findFailure,List.findSome?_cons]
    simp only [eq]
    rw [head]
    cases check (read s.start).value s <;> rfl

private def scanFailures (initial : S) (changes : Timeline Nat S)
    (check : S → Window → Option Nat) (w : Window)
    (_inside : ∀ s part t, check s part = some t → part.active t) :=
  findFailure check (Cursor.start initial changes) (w.partition (changes.map Timed.atTime))

@[csimp] private theorem firstFailureWithin_fast : @firstFailureWithin? = @scanFailures := by
  funext S initial changes check w inside
  unfold firstFailureWithin? firstFailure? scanFailures
  dsimp only
  rw [findFailure_eq _ _ (prepare initial changes).lookup _ (w.partition_ordered _)
    (fun s _ => start_through initial changes s.start),← List.head?_filterMap]
  apply List.min?_eq_head?
  apply List.pairwise_filterMap.mpr
  apply (w.partition_ordered _).imp
  intro a b order x left y right
  have hx := inside _ _ _ left
  have hy := inside _ _ _ right
  simp [Window.active] at hx hy
  exact Nat.min_eq_left (by omega)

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
    part.clipRuns (spans (index.lookup part.start).value))

private def selectRunsFast (initial : S) (changes : Timeline Nat S)
    (spans : S → List Window) (w : Window) :=
  Window.runs (walkParts Cursor.through (fun c s => s.clipRuns (spans c.value))
    (Cursor.start initial changes) [] (w.partition (changes.map Timed.atTime)))

@[csimp] private theorem selectRuns_fast : @selectRuns = @selectRunsFast := by
  funext S initial changes spans w
  unfold selectRunsFast
  rw [walkParts_eq _ _ Cursor.through_of_le _ _ _ (w.partition_ordered _)]
  simp [selectRuns,start_through]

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
    obtain ⟨hit,rest⟩ := ((s.clipRuns_spec _).2 t).mp ⟨v,mv,on⟩
    rw [same s ms hit]
    exact ⟨(w.active_partition cuts t).mpr ⟨s,ms,hit⟩,rest⟩
  · rintro ⟨on,rest⟩
    obtain ⟨s,m,hit⟩ := (w.active_partition cuts t).mp on
    rw [same s m hit] at rest
    obtain ⟨v,mv,h⟩ := ((s.clipRuns_spec _).2 t).mpr ⟨hit,rest⟩
    exact ⟨v,List.mem_flatMap.mpr ⟨s,m,mv⟩,h⟩

end Gamelib.Timed
