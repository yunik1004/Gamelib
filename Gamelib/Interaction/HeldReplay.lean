import Gamelib.Interaction.TapReplay
import Gamelib.Interaction.TimingAudit

namespace Gamelib.InputCue
variable {K : Type}

private def pair (timing : K → Timing) (x : Timed Nat K) : Timeline Nat (KeyChange K) :=
  [⟨x.atTime,x.event,true⟩,⟨x.atTime + (timing x.event).hold,x.event,false⟩]

private theorem spaced_pairs (timing : K → Timing) (xs : Timeline Nat K)
    (sep : Spaced (fun k => (timing k).spacing) xs) :
    (xs.mergeSort Timed.noLater).Pairwise fun x y => y.event = x.event →
      x.atTime + (timing x.event).spacing ≤ y.atTime := by
  have dist := (List.mergeSort_perm xs Timed.noLater).symm.pairwise sep (by
    intro a b h eq
    simpa [eq] using (h eq.symm).symm)
  apply ((Timed.sort_ordered xs).and dist).imp
  intro x y h eq
  obtain ⟨le,d⟩ := h
  specialize d eq
  dsimp only at d
  omega

variable [DecidableEq K]

private def laneStarts (xs : Timeline Nat K) (k : K) :=
  (xs.mergeSort Timed.noLater).filter (·.event == k)

private theorem lane_eq (timing : K → Timing) (xs : Timeline Nat K)
    (sep : Spaced (fun k => (timing k).spacing) xs) (k : K) :
    (heldTrace timing xs).filter (·.event.key == k) =
      (laneStarts xs k).flatMap (pair timing) := by
  have select (ys : Timeline Nat K) :
      (ys.flatMap (pair timing)).filter (·.event.key == k) =
        (ys.filter (·.event == k)).flatMap (pair timing) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.flatMap_cons,List.filter_append,ih,List.filter_cons]
      by_cases eq : y.event = k <;> simp [pair,eq]
  change (((xs.mergeSort Timed.noLater).flatMap (pair timing)).mergeSort
    Timed.noLater).filter _ = _
  rw [Timed.filter_sort,select]
  apply List.mergeSort_of_pairwise
  apply List.pairwise_flatMap.mpr
  constructor
  · simp [pair,Timed.noLater]
  apply ((spaced_pairs timing xs sep).filter (fun y => y.event == k)).imp_of_mem
  intro x y a b h
  specialize h ((beq_iff_eq.mp (List.mem_filter.mp b).2).trans
    (beq_iff_eq.mp (List.mem_filter.mp a).2).symm)
  simp [pair,Timed.noLater]
  simp only [Timing.spacing] at h
  omega

omit [DecidableEq K] in
private theorem valid_pairs (timing : K → Timing) (k : K) (ys : Timeline Nat K)
    (same : ∀ y ∈ ys, y.event = k)
    (ordered : ys.Pairwise fun x y => x.atTime + (timing k).spacing ≤ y.atTime)
    (g u : Nat) (ready : ∀ y ∈ ys, g ≤ y.atTime ∧ u ≤ y.atTime) :
    (timing k).ValidFrom (.up g u) (ys.flatMap (pair timing)) := by
  induction ys generalizing g u with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨key,keys⟩ := List.forall_mem_cons.mp same
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ordered
    obtain ⟨gap,recovery⟩ := ready x (by simp)
    rw [List.flatMap_cons]
    simp only [pair,List.cons_append,List.nil_append,Timing.ValidFrom,key,↓reduceIte,
      Bool.false_eq_true]
    refine ⟨gap,recovery,Nat.le_refl _,ih keys tail _ _ ?_⟩
    intro y m
    have h := first y m
    simp only [Timing.spacing] at h
    omega

/-- The generated recording meets the same hold, gap and recovery limits as the plan. -/
theorem heldTrace_audit (timing : K → Timing) (xs : Timeline Nat K)
    (sep : Spaced (fun k => (timing k).spacing) xs) :
    Timing.audit timing (heldTrace timing xs) = [] := by
  apply (Timing.audit_iff ..).mpr
  intro k
  have sorted := (heldTrace_ordered timing xs).imp
    (S := fun a b => Timed.noLater a b = true) (fun h => decide_eq_true h)
  rw [List.mergeSort_of_pairwise sorted,lane_eq timing xs sep k]
  have same : ∀ y ∈ laneStarts xs k, y.event = k :=
    fun _ m => beq_iff_eq.mp (List.mem_filter.mp m).2
  apply valid_pairs timing k _ same _ _ _ (fun _ _ => ⟨Nat.zero_le _,Nat.zero_le _⟩)
  apply ((spaced_pairs timing xs sep).filter (fun y => y.event == k)).imp_of_mem
  intro x y a b h
  rw [← same x a]
  exact h ((same y b).trans (same x a).symm)

private def alternate : Bool → List Bool → Prop
  | _, [] => True
  | held, b :: bs => b ≠ held ∧ alternate b bs

private def valid (held : List K) (es : Timeline Nat (KeyChange K)) :=
  ∀ k, alternate (held.contains k) (((es.filter (·.event.key == k))).map (·.event.down))

private theorem valid_trace (timing : K → Timing) (xs : Timeline Nat K)
    (sep : Spaced (fun k => (timing k).spacing) xs) : valid [] (heldTrace timing xs) := by
  intro k
  rw [lane_eq timing xs sep]
  generalize laneStarts xs k = ys
  induction ys with
  | nil => trivial
  | cons y ys ih =>
    simp only [List.flatMap_cons,pair,List.cons_append,List.nil_append,List.map_cons,
      List.contains_nil,alternate] at *
    exact ⟨by decide,by decide,ih⟩

private theorem step (d : List K) (e : Timed Nat (KeyChange K)) (es : Timeline Nat (KeyChange K))
    (nd : d.Nodup) (ok : valid d (e :: es)) :
    e.event.down ≠ d.contains e.event.key ∧
    let next := if e.event.down then e.event.key :: d else d.erase e.event.key
    next.Nodup ∧ valid next es := by
  have self := ok e.event.key
  simp only [List.filter_cons,beq_self_eq_true,↓reduceIte,List.map_cons,alternate] at self
  refine ⟨self.1,?_,?_⟩
  · split
    · rename_i h
      exact List.nodup_cons.mpr ⟨by simpa [h] using self.1,nd⟩
    exact nd.erase _
  · intro k
    by_cases eq : k = e.event.key
    · subst k
      split
      · rename_i h
        simpa [h] using self.2
      · rename_i h
        simpa [h,nd.not_mem_erase] using self.2
    specialize ok k
    simp only [List.filter_cons,beq_eq_false_iff_ne.mpr (Ne.symm eq),Bool.false_eq_true,
      ↓reduceIte] at ok
    split <;> simpa [eq,List.mem_erase_of_ne eq] using ok

private abbrev Row (K : Type) := Timed Nat (KeyChange K) × Nat

private def fresh (es : List (Row K)) : List (Press K) :=
  (es.filter (·.1.event.down)).map fun x => ⟨x.2,x.1.event.key,x.1.atTime⟩

private theorem all_fresh (es : Timeline Nat (KeyChange K))
    (sorted : es.Pairwise fun x y => x.atTime ≤ y.atTime) (ok : valid [] es) :
    Press.edges es = fresh es.zipIdx := by
  have order : es.zipIdx.Pairwise (fun a b => decide (a.1.atTime ≤ b.1.atTime) = true) := by
    have tmp : (es.zipIdx.map Prod.fst).Pairwise (fun x y => x.atTime ≤ y.atTime) := by
      rw [List.zipIdx_map_fst]; exact sorted
    simpa only [List.pairwise_map,decide_eq_true_eq] using tmp
  have good : valid ([].eraseDups : List K) (es.zipIdx.map Prod.fst) := by
    rw [List.zipIdx_map_fst]; exact ok
  have nd : ([].eraseDups : List K).Nodup := List.nodup_nil
  unfold Press.edges
  rw [List.mergeSort_of_pairwise order,← List.nil_append (fresh es.zipIdx)]
  change _ = (#[] : Array (Press K)).toList ++ fresh es.zipIdx
  generalize (#[] : Array (Press K)) = arr
  generalize ([].eraseDups : List K) = d at nd good ⊢
  generalize es.zipIdx = rows at good ⊢
  induction rows generalizing arr d with
  | nil => simp [fresh]
  | cons x rows ih =>
    obtain ⟨e,i⟩ := x
    obtain ⟨ne,next,tail⟩ := step d e (rows.map Prod.fst) nd good
    cases h : e.event.down with
    | false =>
      simp only [h,Bool.false_eq_true,↓reduceIte] at next tail
      simpa [List.forIn_cons,h,fresh] using ih arr _ next tail
    | true =>
      have up : e.event.key ∉ d := by simpa [h] using ne
      simp only [h,↓reduceIte] at next tail
      have recStep := ih (arr.push ⟨i,e.event.key,e.atTime⟩) _ next tail
      simpa [List.forIn_cons,h,up,fresh] using recStep

omit [DecidableEq K] in
private theorem downs (timing : K → Timing) (xs : Timeline Nat K) :
    ((heldTrace timing xs).filter (·.event.down)).map (fun e => Timed.mk e.atTime e.event.key) =
      xs.mergeSort Timed.noLater := by
  have pick (ys : Timeline Nat K) :
      ((ys.flatMap (pair timing)).filter (·.event.down)).map
        (fun e => Timed.mk e.atTime e.event.key) = ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.flatMap_cons,List.filter_append,List.map_append,ih]
      simp [pair]
  change ((((xs.mergeSort Timed.noLater).flatMap (pair timing)).mergeSort
    Timed.noLater).filter _).map _ = _
  rw [Timed.filter_sort,List.map_mergeSort (s := Timed.noLater) (by intros; rfl),pick]
  exact List.mergeSort_of_pairwise ((Timed.sort_ordered xs).imp (by simp [Timed.noLater]))

/-- Each planned start produces exactly one fresh press in stable chronological order. -/
theorem heldTrace_edges (timing : K → Timing) (xs : Timeline Nat K)
    (sep : Spaced (fun k => (timing k).spacing) xs) :
    (Press.edges (heldTrace timing xs)).map Press.toTap = xs.mergeSort Timed.noLater := by
  rw [all_fresh _ (heldTrace_ordered ..) (valid_trace timing xs sep)]
  have eq := downs timing xs
  generalize heldTrace timing xs = es at eq ⊢
  rw [← eq,← List.zipIdx_map_fst 0 es,List.filter_map,List.map_map]
  simp only [fresh,List.map_map,List.zipIdx_map_fst]
  rfl

omit [DecidableEq K] in
private theorem before (timing : K → Timing) (ys : Timeline Nat K) (s : Interval Nat)
    (safe : ∀ x ∈ ys, x.atTime + (timing x.event).hold < s.first ∨ s.last < x.atTime) :
    let es := (ys.flatMap (pair timing)).filter (·.atTime ≤ s.last)
    (((es.takeWhile (·.atTime < s.first)).getLast?.map (·.event.down)).getD false = false) ∧
      during s (·.down) es = false := by
  induction ys with
  | nil => exact ⟨rfl,rfl⟩
  | cons x ys ih =>
    obtain ⟨ok,tail⟩ := List.forall_mem_cons.mp safe
    obtain ⟨last,none⟩ := ih tail
    simp only [List.flatMap_cons,List.filter_append]
    rcases ok with lt | gt
    · have h := s.ordered
      have start : x.atTime < s.first := by omega
      have stop : x.atTime + (timing x.event).hold ≤ s.last := by omega
      have early : x.atTime ≤ s.last := by omega
      constructor
      · simp only [pair,List.filter_cons,stop,early,decide_true,↓reduceIte,List.filter_nil,
          List.cons_append,List.nil_append,List.takeWhile_cons,lt,start]
        cases eq : ((ys.flatMap (pair timing)).filter (·.atTime ≤ s.last)).takeWhile
            (·.atTime < s.first) with
        | nil => rfl
        | cons y zs => rw [eq] at last; simpa using last
      · simp [pair,stop,early,during,Interval.contains,Nat.not_le_of_lt start] at none ⊢
        exact none
    · have late : ¬x.atTime ≤ s.last := by omega
      have after : ¬x.atTime + (timing x.event).hold ≤ s.last := by omega
      simp only [pair,List.filter_cons,late,after,decide_false,Bool.false_eq_true,↓reduceIte,
        List.filter_nil,List.nil_append] at *
      exact ⟨last,none⟩

/-- A rest stays quiet if all holds on its key finish strictly before it
or start strictly after it. -/
theorem heldTrace_quiet (timing : K → Timing) (xs : Timeline Nat K)
    (sep : Spaced (fun k => (timing k).spacing) xs) (k : K) (s : Interval Nat)
    (safe : ∀ x ∈ xs, x.event = k →
      x.atTime + (timing k).hold < s.first ∨ s.last < x.atTime) :
    KeyChange.quiet k s (heldTrace timing xs) := by
  have safeLane : ∀ x ∈ laneStarts xs k,
      x.atTime + (timing x.event).hold < s.first ∨ s.last < x.atTime := by
    intro x m
    obtain ⟨mem,eq⟩ := List.mem_filter.mp m
    have same := beq_iff_eq.mp eq
    rw [same]
    exact safe x (List.mem_mergeSort.mp mem) same
  have ord := (heldTrace_ordered timing xs).filter
    (fun e => e.event.key == k && e.atTime ≤ s.last)
  have select : ((heldTrace timing xs).filter fun e => e.event.key == k && e.atTime ≤ s.last) =
      ((laneStarts xs k).flatMap (pair timing)).filter (·.atTime ≤ s.last) := by
    rw [← lane_eq timing xs sep k,List.filter_filter]
    simp only [Bool.and_comm]
  obtain ⟨last,none⟩ := before timing _ s safeLane
  unfold KeyChange.quiet
  rw [List.mergeSort_of_pairwise (ord.imp (fun h => decide_eq_true h)),select]
  simp [last,none]

/-- Replay a chart with per-key hold times, starting with all keys up.
The last release may occur after all targets and rests have ended. -/
theorem HeldFits.replay {timing : K → Timing} {cs : List (InputCue K)} {xs : Timeline Nat K}
    (fit : HeldFits timing cs xs) {now : Nat} (done : replayEnd cs ≤ now) :
    (∀ r ∈ (judge cs (heldTrace timing xs) now).results, r.1 = .hit) ∧
      (judge cs (heldTrace timing xs) now).unused = [] := by
  apply fit.1.replay _ done (heldTrace_edges timing xs fit.2.1)
  intro k s m
  apply heldTrace_quiet timing xs fit.2.1
  intro x mem eq
  subst k
  exact fit.2.2 x mem s m

private def cueEnd : InputCue K → Nat
  | .press p => p.stop
  | .rest _ s => s.last

/-- A complete recording includes every prompt deadline, rest endpoint and input event. -/
def reviewEnd (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K)) : Nat :=
  (0 :: (cs.map cueEnd ++ events.map (·.atTime))).max (by simp)

omit [DecidableEq K] in
theorem reviewEnd_bounds (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K)) :
    replayEnd cs ≤ reviewEnd cs events ∧
    (∀ p, press p ∈ cs → p.stop ≤ reviewEnd cs events) ∧
    (∀ e ∈ events, e.atTime ≤ reviewEnd cs events) := by
  have bound (c : InputCue K) (m : c ∈ cs) :
      cueEnd c ≤ reviewEnd cs events := by
    unfold reviewEnd
    apply List.le_max_of_mem
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem m))
  refine ⟨?_,fun p m => bound _ m,?_⟩
  · generalize reviewEnd cs events = t at bound ⊢
    induction cs with
    | nil => exact Nat.zero_le _
    | cons c cs ih =>
      have head := bound c (by simp)
      have tail := ih (fun x m => bound x (List.mem_cons_of_mem _ m))
      cases c with
      | press p => exact Nat.max_le.mpr ⟨Nat.le_trans p.ends head,tail⟩
      | rest => exact Nat.max_le.mpr ⟨head,tail⟩
  intro e m
  unfold reviewEnd
  apply List.le_max_of_mem
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem m))

structure RecordingReport (K : Type) where
  judgments : Judgments K
  issues : List (K × Timing.Issue)

def RecordingReport.passed (r : RecordingReport K) : Bool :=
  r.issues.isEmpty && r.judgments.unused.isEmpty &&
    r.judgments.results.all (·.1 == Judgment.hit)

/-- Judge the complete recording, including extra presses after the last prompt. -/
def review (timing : K → Timing) (cs : List (InputCue K))
    (events : Timeline Nat (KeyChange K)) : RecordingReport K :=
  ⟨judge cs events (reviewEnd cs events), Timing.audit timing events⟩

theorem review_passed_iff (timing : K → Timing) (cs : List (InputCue K))
    (events : Timeline Nat (KeyChange K)) :
    (review timing cs events).passed ↔
      Timing.Valid timing events ∧
      (judge cs events (reviewEnd cs events)).unused = [] ∧
      ∀ r ∈ (judge cs events (reviewEnd cs events)).results, r.1 = .hit := by
  simp [review,RecordingReport.passed,Timing.audit_iff,and_assoc]

theorem HeldFits.review_passed {timing : K → Timing} {cs : List (InputCue K)}
    {xs : Timeline Nat K} (fit : HeldFits timing cs xs) :
    (review timing cs (heldTrace timing xs)).passed := by
  apply (review_passed_iff ..).mpr
  obtain ⟨hit,unused⟩ := fit.replay (reviewEnd_bounds cs (heldTrace timing xs)).1
  exact ⟨(Timing.audit_iff ..).mp (heldTrace_audit timing xs fit.2.1),unused,hit⟩

end Gamelib.InputCue
