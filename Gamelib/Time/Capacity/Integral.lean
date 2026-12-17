import Gamelib.Time.Capacity.Calendar

/-! Fold constant spans and sum signed or nonnegative rates over time. -/

namespace Gamelib.Capacity

variable {T : Type} (c : Capacity T)
variable {I : Type} [DecidableEq I] (owner : I) (bookings : List (Booking I T))

section SpanFold
variable {S : Type} (step : S → List T → Nat → S)

private def runSpans (idx : BookingIndex T) (stop start : Nat) (s : S) : List Nat → S
  | [] => step s (idx.lookup start) (stop-start)
  | n :: ns =>
    runSpans idx stop n (step s (idx.lookup start) (n-start)) ns

/-- Update state once per interval with an unchanged active list. -/
def foldSpans (start duration : Nat) (s : S) :=
  let cuts := (boundaries owner bookings).filter fun n => start < n && n < start + duration
  runSpans step (index owner bookings) (start+duration) start s (cuts.mergeSort (· ≤ ·))

variable (zero : ∀ s xs, step s xs 0 = s)
  (succ : ∀ s xs d, step s xs (d+1) = step (step s xs d) xs 1)
include zero succ

private theorem constant_span (start duration : Nat) (s : S)
    (stable : ∀ n ∈ boundaries owner bookings, start < n → start + duration ≤ n) :
    step s (activeAt owner bookings start) duration =
      (List.range' start duration).foldl (fun x t => step x (activeAt owner bookings t) 1) s := by
  induction duration with
  | zero => simp [zero]
  | succ d ih =>
    have same : activeAt owner bookings (start+d) = activeAt owner bookings start := by
      apply activeAt_stable
      intro n m
      have := stable n m
      omega
    rw [List.range'_concat,List.foldl_append,Nat.one_mul,List.foldl_cons,List.foldl_nil,
      same,succ,ih (fun n m h => by have := stable n m h; omega)]

theorem foldSpans_eq (start duration : Nat) (s : S) :
    foldSpans owner bookings step start duration s =
      (List.range' start duration).foldl (fun x t => step x (activeAt owner bookings t) 1) s := by
  suffices aux : ∀ (ns : List Nat) (a d : Nat) (x : S), ns.Pairwise (· ≤ ·) →
      (∀ n ∈ ns, a ≤ n ∧ n ≤ a+d) →
      (∀ n ∈ boundaries owner bookings, a < n → n < a+d → n ∈ ns) →
      runSpans step (index owner bookings) (a+d) a x ns =
        (List.range' a d).foldl (fun y t => step y (activeAt owner bookings t) 1) x by
    apply aux
    · exact (List.pairwise_mergeSort (le := fun x y : Nat => x ≤ y)
        (by simp; intros; omega) (by simp; intros; omega) _).imp (by simp)
    · intro n m
      simp at m
      omega
    · intro n m lo hi
      simp [m,lo,hi]
  intro ns
  induction ns with
  | nil =>
    intro a d x _ _ covers
    rw [runSpans,Nat.add_sub_cancel_left]
    apply constant_span owner bookings step zero succ
    intro n m lo
    have := covers n m lo
    simp at this
    omega
  | cons n ns ih =>
    intro a d x sorted inside covers
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨lo,hi⟩ := inside n (by simp)
    have line : ∀ k ∈ boundaries owner bookings, a < k → a + (n-a) ≤ k := by
      intro k m lt
      by_cases hk : k < a+d
      · rcases List.mem_cons.mp (covers k m lt hk) with rfl | mem
        · omega
        · have := first k mem
          omega
      · omega
    have rest := ih n (a+d-n) (step x (activeAt owner bookings a) (n-a)) tail
      (fun k m => by have := inside k (List.mem_cons_of_mem _ m); have := first k m; omega)
      (fun k m l h => (List.mem_cons.mp (covers k m (by omega) (by omega))).resolve_left (by omega))
    rw [show n+(a+d-n) = a+d by omega] at rest
    have parts : List.range' a d = List.range' a (n-a) ++ List.range' n (a+d-n) := by
      have eq := List.range'_append (s := a) (step := 1) (m := n-a) (n := a+d-n)
      rw [Nat.one_mul,show a+(n-a) = n by omega,show n-a+(a+d-n) = d by omega] at eq
      exact eq.symm
    rw [runSpans,lookup_index,rest,parts,List.foldl_append,← constant_span owner bookings step zero succ a _ x line]

theorem foldSpans_add (start a b : Nat) (s : S) :
    foldSpans owner bookings step start (a+b) s =
      foldSpans owner bookings step (start+a) b (foldSpans owner bookings step start a s) := by
  simp only [foldSpans_eq owner bookings step zero succ,← List.range'_append,Nat.one_mul,
    List.foldl_append]

omit zero succ in
theorem foldSpans_constant (start d : Nat) (s : S)
    (no : ∀ n ∈ boundaries owner bookings, start < n → start + d ≤ n) :
    foldSpans owner bookings step start d s = step s (activeAt owner bookings start) d := by
  have empty : ((boundaries owner bookings).filter fun n =>
      start < n && n < start + d) = [] := by
    simp only [List.filter_eq_nil_iff,Bool.and_eq_true,decide_eq_true_eq]
    intro n m
    have := no n m
    grind
  simp only [foldSpans,empty,List.mergeSort_nil,runSpans,lookup_index,Nat.add_sub_cancel_left]

end SpanFold

private def accumulate (score : Nat → Nat) (stop : Nat) (start : Nat) : List Nat → Nat
  | [] => (stop - start) * score start
  | n :: ns =>
    if stop ≤ n then (stop - start) * score start
    else (n - start) * score start + accumulate score stop n ns

private theorem constant_sum (score : Nat → Nat) (start stop : Nat) (le : start ≤ stop)
    (same : ∀ t, start ≤ t → t < stop → score t = score start) :
    ((List.range start).map score).sum + (stop - start) * score start =
      ((List.range stop).map score).sum := by
  induction stop with
  | zero => simp [show start = 0 by omega]
  | succ n ih =>
    by_cases h : start = n+1
    · simp [h]
    rw [List.range_succ,List.map_append,List.sum_append,
      show n+1-start = (n-start)+1 by omega,Nat.succ_mul,← Nat.add_assoc,
      ih (by omega) (fun t lo hi => same t lo (by omega))]
    simp [same n (by omega) (by omega)]

private theorem accumulate_eq (score : Nat → Nat) (stop start : Nat) (ns : List Nat)
    (le : start ≤ stop) (sorted : ns.Pairwise (· ≤ ·)) (first : ∀ n ∈ ns, start ≤ n)
    (stable : ∀ u t, start ≤ u → u ≤ t → t < stop →
      (∀ n ∈ ns, n ≤ t → n ≤ u) → score t = score u) :
    ((List.range start).map score).sum + accumulate score stop start ns =
      ((List.range stop).map score).sum := by
  induction ns generalizing start with
  | nil =>
    exact constant_sum score start stop le fun t lo hi => stable _ _ (Nat.le_refl _) lo hi (by simp)
  | cons n ns ih =>
    obtain ⟨after,tail⟩ := List.pairwise_cons.mp sorted
    have lo := first n (by simp)
    have eq : ∀ t, start ≤ t → t < stop → t < n → score t = score start := by
      intro t h ht hn
      apply stable _ _ (Nat.le_refl _) h ht
      intro k mem hk
      rcases List.mem_cons.mp mem with rfl | rest
      · omega
      · have := after k rest; omega
    rw [accumulate]
    split
    · exact constant_sum score start stop le fun t h ht => eq t h ht (by omega)
    · rw [← Nat.add_assoc,constant_sum score start n lo (fun t h ht => eq t h (by omega) ht)]
      apply ih n (by omega) tail after
      intro u t hu ht bound cuts
      apply stable u t (by omega) ht bound
      intro k mem hk
      rcases List.mem_cons.mp mem with rfl | rest
      · exact hu
      · exact cuts k rest hk

/-- Sum a tick score on [0,stop), sampling at zero and at the supplied changes. -/
def sumAtCuts (cuts : List Nat) (stop : Nat) (score : Nat → Nat) :=
  accumulate score stop 0 (cuts.mergeSort (· ≤ ·))

theorem sumAtCuts_mono (cuts : List Nat) (stop : Nat) {f g : Nat → Nat}
    (le : ∀ t, f t ≤ g t) : sumAtCuts cuts stop f ≤ sumAtCuts cuts stop g := by
  suffices ∀ ns start, accumulate f stop start ns ≤ accumulate g stop start ns from this _ _
  intro ns
  induction ns with
  | nil => exact fun start => Nat.mul_le_mul_left _ (le start)
  | cons n ns ih =>
    intro start
    rw [accumulate,accumulate]
    split
    · exact Nat.mul_le_mul_left _ (le start)
    · exact Nat.add_le_add (Nat.mul_le_mul_left _ (le start)) (ih n)

theorem sumAtCuts_eq (cuts : List Nat) (stop : Nat) (score : List T → Nat)
    (covers : boundaries owner bookings ⊆ cuts) :
    sumAtCuts cuts stop (fun t => score (activeAt owner bookings t)) =
      ((List.range stop).map fun t => score (activeAt owner bookings t)).sum := by
  have sorted : (cuts.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun x y : Nat => x ≤ y)
      (by simp; intros; omega) (by simp; intros; omega) cuts).imp (by simp)
  rw [sumAtCuts,← Nat.zero_add (accumulate ..)]
  apply accumulate_eq _ _ 0 _ (Nat.zero_le _) sorted (fun _ _ => Nat.zero_le _)
  intro u t _ le _ same
  exact congrArg score (activeAt_stable owner bookings fun n mem =>
    ⟨same n (List.mem_mergeSort.mpr (covers mem)),fun h => Nat.le_trans h le⟩)

/-- Integrate a signed rate over a duration, skipping boundaries outside the interval. -/
def integralRatOn (start duration : Nat) (rate : List T → Rat) :=
  foldSpans owner bookings (fun v xs d => v + (d : Rat) * rate xs) start duration 0

theorem integralRatOn_eq (start duration : Nat) (rate : List T → Rat) :
    integralRatOn owner bookings start duration rate =
      ((List.range' start duration).map fun t => rate (activeAt owner bookings t)).sum := by
  rw [integralRatOn,foldSpans_eq owner bookings _ (by simp [Rat.add_zero]) (by simp [Rat.add_mul,Rat.add_assoc])]
  generalize List.range' start duration = ts
  suffices ∀ v : Rat, ts.foldl (fun x t => x + rate (activeAt owner bookings t)) v =
      v + (ts.map fun t => rate (activeAt owner bookings t)).sum by
    simpa [Rat.zero_add] using this 0
  induction ts with
  | nil => simp [Rat.add_zero]
  | cons t ts ih => simp [ih,Rat.add_assoc]

/-- Sum signed rational rates on [0,stop) without rounding individual ticks. -/
def integralRat (stop : Nat) (rate : List T → Rat) :=
  integralRatOn owner bookings 0 stop rate

theorem integralRat_eq (stop : Nat) (rate : List T → Rat) :
    integralRat owner bookings stop rate =
      ((List.range stop).map fun t => rate (activeAt owner bookings t)).sum := by
  rw [integralRat,integralRatOn_eq,List.range_eq_range']

-- Pass the index across a call boundary so the compiler builds it once per query.
@[noinline] private def sumIndexed (idx : BookingIndex T) (cuts : List Nat)
    (stop : Nat) (score : List T → Nat) :=
  sumAtCuts cuts stop (fun t => score (idx.lookup t))

/-- Total demand over [0,stop), including the score of empty intervals. -/
def integralBy (stop : Nat) (score : List T → Nat) :=
  sumIndexed (index owner bookings) (boundaries owner bookings) stop score

theorem integralBy_eq (stop : Nat) (score : List T → Nat) :
    integralBy owner bookings stop score =
      ((List.range stop).map fun t => score (activeAt owner bookings t)).sum :=
  sumAtCuts_eq owner bookings _ stop score (fun _ h => h)

end Gamelib.Capacity
