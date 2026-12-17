import Gamelib.Core.Grouping.Ordered
import Gamelib.Time.Admission.Fits
import Gamelib.Time.Channels

/-! Maximize signed booking scores for a fixed number of channels. -/

namespace Gamelib.Booking

variable {I T : Type} (value : Booking I T → Int) (limit : Nat)

private structure Candidate (I T : Type) where
  ends : List Nat
  entries : List (Booking I T)
  score : Int

-- Equal release times give the same choices at every later start.
private def keep (xs : List (Candidate I T)) :=
  (groupByKey Candidate.ends xs).toList.filterMap fun p => p.2.maxOn? Candidate.score

private theorem keep_subset (xs : List (Candidate I T)) : keep xs ⊆ xs := by
  intro y m
  obtain ⟨⟨k,group⟩,mem,eq⟩ := List.mem_filterMap.mp m
  have lookup := groupByKey_lookup Candidate.ends xs k
  rw [Std.TreeMap.getD_eq_getD_getElem?,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem] at lookup
  have inside : y ∈ group := List.maxOn?_mem eq
  change group = _ at lookup
  rw [lookup] at inside
  exact (List.mem_filter.mp inside).1

private theorem keep_best {xs : List (Candidate I T)} {x : Candidate I T} (m : x ∈ xs) :
    ∃ y ∈ keep xs, y.ends = x.ends ∧ x.score ≤ y.score := by
  let groups := groupByKey Candidate.ends xs
  have inside : x ∈ groups.getD x.ends [] := by simp [groups,groupByKey_lookup,m]
  rw [Std.TreeMap.getD_eq_getD_getElem?] at inside
  cases eq : groups[x.ends]? with
  | none => simp [eq] at inside
  | some group =>
    rw [eq] at inside
    change x ∈ group at inside
    have ne : group ≠ [] := List.ne_nil_of_mem inside
    let y := group.maxOn Candidate.score ne
    have look := groupByKey_lookup Candidate.ends xs x.ends
    rw [Std.TreeMap.getD_eq_getD_getElem?,eq] at look
    change group = _ at look
    have hy : y ∈ group := List.maxOn_mem
    rw [look] at hy
    exact ⟨y,List.mem_filterMap.mpr ⟨(x.ends,group),
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr eq,List.maxOn?_eq_some_maxOn ne⟩,
      beq_iff_eq.mp (List.mem_filter.mp hy).2,List.le_apply_maxOn_of_mem inside⟩

private def remaining (s : Candidate I T) (a : Booking I T) :=
  s.ends.filter fun n => a.slot.start < n

private def skip (s : Candidate I T) (a : Booking I T) :=
  {s with ends := remaining s a}

private def add (s : Candidate I T) (a : Booking I T) : Candidate I T :=
  ⟨(a.slot.stop :: remaining s a).mergeSort (· ≤ ·),a :: s.entries,value a + s.score⟩

private def options (a : Booking I T) (s : Candidate I T) :=
  skip s a :: if (remaining s a).length < limit then [add value s a] else []

private def step (a : Booking I T) (xs : List (Candidate I T)) :=
  keep (xs.flatMap (options value limit a))

private def load (xs : List (Booking I T)) (t : Nat) := xs.countP fun x => x.slot.active t

private def Past (xs : List (Booking I T)) (t : Nat) := ∀ x ∈ xs, x.slot.start ≤ t

-- A state's release times need only describe occupancy from the latest start onward.
private def Matches (xs : List (Booking I T)) (s : Candidate I T) (ys : List (Booking I T)) :=
  ∀ t, Past xs t → s.ends.countP (fun n => t < n) = load ys t

private structure Covers (xs : List (Booking I T)) (states : List (Candidate I T)) : Prop where
  valid : ∀ s ∈ states, s.entries.Sublist xs ∧ Window.Fits Booking.slot limit s.entries ∧
    s.score = total value s.entries ∧ Matches xs s s.entries
  best : ∀ ys, ys.Sublist xs → Window.Fits Booking.slot limit ys →
    ∃ s ∈ states, total value ys ≤ s.score ∧ Matches xs s ys

private theorem room {xs ys : List (Booking I T)} {s : Candidate I T} (a : Booking I T)
    (early : Past xs a.slot.start) (h : Matches xs s ys) :
    (remaining s a).length = load ys a.slot.start := by
  rw [← h _ early,List.countP_eq_length_filter]
  rfl

private theorem skip_matches {xs ys : List (Booking I T)} {s : Candidate I T}
    (a : Booking I T) (h : Matches xs s ys) : Matches (a :: xs) (skip s a) ys := by
  intro t ht
  have lo := ht a (by simp)
  rw [← h t (fun x m => ht x (List.mem_cons_of_mem _ m))]
  simp only [skip,remaining,List.countP_filter]
  apply List.countP_congr
  intro n _
  simp
  omega

private theorem add_matches {xs ys : List (Booking I T)} {s : Candidate I T}
    (a : Booking I T) (h : Matches xs s ys) : Matches (a :: xs) (add value s a) (a :: ys) := by
  intro t ht
  have lo := ht a (by simp)
  have same := skip_matches a h t ht
  unfold add
  simp only [List.Perm.countP_eq _ (List.mergeSort_perm _ _),List.countP_cons,load]
  unfold skip load at same
  rw [same]
  simp [Window.active,lo]

private theorem fits_cons {ys : List (Booking I T)} (a : Booking I T)
    (early : Past ys a.slot.start) (ok : Window.Fits Booking.slot limit ys)
    (free : load ys a.slot.start < limit) : Window.Fits Booking.slot limit (a :: ys) := by
  intro t
  rw [List.countP_cons]
  split
  · rename_i on
    have le : load ys t ≤ load ys a.slot.start := by
      apply List.countP_mono_left
      intro x m hit
      have := early x m
      simp [Window.active] at on hit ⊢
      omega
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt le free)
  · simpa using ok t

private theorem extend {xs : List (Booking I T)} {states : List (Candidate I T)}
    (a : Booking I T) (early : Past xs a.slot.start) (h : Covers value limit xs states) :
    Covers value limit (a :: xs) (step value limit a states) := by
  constructor
  · intro y m
    obtain ⟨s,mem,opt⟩ := List.mem_flatMap.mp (keep_subset _ m)
    obtain ⟨inc,ok,score,matchS⟩ := h.valid s mem
    rw [options,List.mem_cons] at opt
    rcases opt with rfl | took
    · exact ⟨inc.cons _,ok,score,skip_matches a matchS⟩
    · split at took
      · rename_i free
        obtain rfl := List.mem_singleton.mp took
        rw [room a early matchS] at free
        exact ⟨inc.cons_cons _,fits_cons limit a (fun x m => early x (inc.subset m)) ok free,
          by simp [add,total,score],add_matches value a matchS⟩
      · contradiction
  · intro ys inc ok
    suffices ∃ s ∈ states.flatMap (options value limit a),
        total value ys ≤ s.score ∧ Matches (a :: xs) s ys by
      obtain ⟨s,mem,le,matchS⟩ := this
      obtain ⟨y,my,eq,better⟩ := keep_best mem
      exact ⟨y,my,Int.le_trans le better,fun t ht => by rw [eq]; exact matchS t ht⟩
    rcases List.sublist_cons_iff.mp inc with skipIt | ⟨zs,rfl,sub⟩
    · obtain ⟨s,m,le,matchS⟩ := h.best ys skipIt ok
      exact ⟨skip s a,List.mem_flatMap.mpr ⟨s,m,by simp [options]⟩,le,skip_matches a matchS⟩
    · have tail := ok.sublist ((List.Sublist.refl zs).cons a)
      obtain ⟨s,m,le,matchS⟩ := h.best zs sub tail
      have free : (remaining s a).length < limit := by
        rw [room a early matchS]
        have atStart := ok a.slot.start
        rw [List.countP_cons_of_pos (by simp [Window.active,a.slot.ordered])] at atStart
        exact atStart
      refine ⟨add value s a,List.mem_flatMap.mpr ⟨s,m,by simp [options,free]⟩,?_,
        add_matches value a matchS⟩
      simp [total,add] at le ⊢
      omega

private def candidates (xs : List (Booking I T)) :=
  xs.foldr (step value limit) [⟨[],[],0⟩]

private theorem candidates_cover (xs : List (Booking I T))
    (sorted : xs.Pairwise fun a b => b.slot.start ≤ a.slot.start) :
    Covers value limit xs (candidates value limit xs) := by
  induction xs with
  | nil =>
    constructor
    · intro s m
      simp [candidates] at m
      subst s
      simp [Window.Fits,total,Matches,load]
    · intro ys inc ok
      simp at inc
      subst ys
      simp [candidates,total,Matches,load]
  | cons a xs ih =>
    obtain ⟨early,rest⟩ := List.pairwise_cons.mp sorted
    exact extend value limit a early (ih rest)

private def queue (pool : List (Booking I T)) :=
  (pool.mergeSort fun a b => a.slot.start ≤ b.slot.start).reverse

private def solve (pool : List (Booking I T)) : Schedule I T :=
  match (candidates value limit (queue pool)).maxOn? Candidate.score with
  | none => {}
  | some s => ⟨s.entries.reverse,s.score⟩

def OptimalWithin (pool : List (Booking I T)) (p : Schedule I T) : Prop :=
  (∃ xs : List (Booking I T), xs.Sublist pool ∧ xs.Perm p.entries) ∧
    Window.Fits Booking.slot limit p.entries ∧ p.score = total value p.entries ∧
    ∀ ys, ys.Sublist pool → Window.Fits Booking.slot limit ys → total value ys ≤ p.score

/-- Compare optimal scores across channel limits without assuming the same tie choices. -/
theorem OptimalWithin.score_le {value : Booking I T → Int}
    {pool : List (Booking I T)} {p q : Schedule I T}
    {small large : Nat} (left : OptimalWithin value small pool p)
    (right : OptimalWithin value large pool q) (le : small ≤ large) : p.score ≤ q.score := by
  obtain ⟨⟨xs,sub,perm⟩,fits,score,_⟩ := left
  rw [score,← perm_score value perm]
  exact right.2.2.2 xs sub ((fits.perm perm.symm).mono le)

private theorem solve_optimal (pool : List (Booking I T)) :
    OptimalWithin value limit pool (solve value limit pool) := by
  let xs := queue pool
  have perm : xs.Perm pool :=
    (List.reverse_perm _).trans (List.mergeSort_perm _ _)
  have sorted : xs.Pairwise (fun a b => b.slot.start ≤ a.slot.start) :=
    List.pairwise_reverse.mpr ((List.pairwise_mergeSort (le := fun a b : Booking I T =>
      decide (a.slot.start ≤ b.slot.start)) (by simp; intros; omega)
      (by simp; intros; omega) _).imp (by simp))
  have cov := candidates_cover value limit xs sorted
  obtain ⟨w,mw,_⟩ := cov.best [] (by simp) (by simp [Window.Fits])
  have ne := List.ne_nil_of_mem mw
  let winner := (candidates value limit xs).maxOn Candidate.score ne
  obtain ⟨inc,ok,score,_⟩ := cov.valid winner List.maxOn_mem
  obtain ⟨keep,p,sub⟩ := List.exists_perm_sublist inc perm
  have eq : solve value limit pool = ⟨winner.entries.reverse,winner.score⟩ := by
    unfold solve
    rw [List.maxOn?_eq_some_maxOn ne]
  rw [eq]
  refine ⟨⟨keep,sub,p.trans (List.reverse_perm _).symm⟩,
    ok.perm (List.reverse_perm _).symm,score.trans (perm_score value (List.reverse_perm _).symm),?_⟩
  intro ys subY fits
  obtain ⟨zs,pz,sz⟩ := List.exists_perm_sublist subY perm.symm
  obtain ⟨s,m,le,_⟩ := cov.best zs sz (fits.perm pz.symm)
  rw [← perm_score value pz]
  exact Int.le_trans le (List.le_apply_maxOn_of_mem (f := Candidate.score) m)

private def positive (xs : List (Booking I T)) := xs.filter fun x => 0 < value x

private theorem upper {xs ys : List (Booking I T)} (sub : ys.Sublist xs) :
    total value ys ≤ total value (positive value xs) := by
  induction sub with
  | slnil => exact Int.le_refl _
  | cons a h ih =>
    simp only [total,positive,List.filter_cons] at *
    split <;> simp_all only [decide_eq_true_eq,List.map_cons,List.sum_cons] <;> omega
  | cons_cons a h ih =>
    simp only [total,positive,List.filter_cons,List.map_cons,List.sum_cons] at *
    split <;> simp_all only [decide_eq_true_eq,List.map_cons,List.sum_cons] <;> omega

-- If every request shares a tick, feasibility reduces to a cardinality bound.
private theorem take_best {xs : List (Booking I T)}
    (ord : xs.Pairwise fun a b => value b ≤ value a)
    (pos : ∀ x ∈ xs, 0 < value x) {ys : List (Booking I T)}
    (inc : ys.Sublist xs) (bound : ys.length ≤ limit) :
    total value ys ≤ total value (xs.take limit) := by
  induction xs generalizing ys limit with
  | nil =>
    simp at inc
    simp [inc]
  | cons a xs ih =>
    obtain ⟨top,tail⟩ := List.pairwise_cons.mp ord
    cases limit with
    | zero =>
      simp at bound
      simp [bound]
    | succ n =>
      cases ys with
      | nil =>
        have nn : ∀ zs : List (Booking I T), (∀ x ∈ zs, 0 < value x) → 0 ≤ total value zs := by
          intro zs
          induction zs with
          | nil => simp [total]
          | cons z zs ind =>
            intro h
            have := h z (by simp)
            have := ind (fun x m => h x (List.mem_cons_of_mem _ m))
            simp [total] at *
            omega
        exact nn _ (fun x m => pos x ((List.take_sublist _ _).subset m))
      | cons y ys =>
        obtain ⟨head,sub⟩ : value y ≤ value a ∧ ys.Sublist xs := by
          rcases List.sublist_cons_iff.mp inc with omitA | ⟨zs,eq,sub⟩
          · exact ⟨top y (omitA.subset (by simp)),((List.Sublist.refl _).cons y).trans omitA⟩
          · cases eq; exact ⟨Int.le_refl _,sub⟩
        have le := ih n tail (fun x m => pos x (List.mem_cons_of_mem _ m)) sub (Nat.le_of_succ_le_succ bound)
        simp [total] at le ⊢
        omega

private def highest (xs : List (Booking I T)) : Schedule I T :=
  let picked := (xs.mergeSort fun a b => value b ≤ value a).take limit
  ⟨picked,total value picked⟩

private theorem highest_optimal (xs : List (Booking I T)) (pos : ∀ x ∈ xs, 0 < value x)
    (t : Nat) (common : ∀ x ∈ xs, x.slot.active t) :
    OptimalWithin value limit xs (highest value limit xs) := by
  let cmp := fun a b => decide (value b ≤ value a)
  have perm := List.mergeSort_perm xs cmp
  obtain ⟨ys,p,sub⟩ := List.exists_perm_sublist (List.take_sublist limit _) perm
  refine ⟨⟨ys,sub,p⟩,?_,rfl,?_⟩
  · intro u
    exact Nat.le_trans List.countP_le_length (by simp [highest]; omega)
  · intro zs inc ok
    have bound := ok t
    rw [List.countP_eq_length.mpr (fun x m => common x (inc.subset m))] at bound
    obtain ⟨ws,pw,sw⟩ := List.exists_perm_sublist inc perm.symm
    rw [← perm_score value pw]
    apply take_best value limit _ (fun x m => pos x (perm.subset m)) sw (by rwa [pw.length_eq])
    exact (List.pairwise_mergeSort (le := cmp) (by simp [cmp]; intros; omega)
      (by simp [cmp]; intros; omega) xs).imp (by simp [cmp])

private def combine (x y : Schedule I T) : Schedule I T :=
  ⟨x.entries ++ y.entries,x.score + y.score⟩

private theorem combine_optimal {xs ys : List (Booking I T)} {x y : Schedule I T}
    (left : OptimalWithin value limit xs x) (right : OptimalWithin value limit ys y)
    (cut : Nat) (past : ∀ b ∈ xs, b.slot.stop ≤ cut) (future : ∀ b ∈ ys, cut ≤ b.slot.start) :
    OptimalWithin value limit (xs ++ ys) (combine x y) := by
  obtain ⟨⟨as',sa,pa⟩,fa,ea,ba⟩ := left
  obtain ⟨⟨bs,sb,pb⟩,fb,eb,bb⟩ := right
  refine ⟨⟨_,sa.append sb,pa.append pb⟩,?_,?_,?_⟩
  · intro t
    simp only [combine,List.countP_append]
    by_cases lt : t < cut
    · have zero : y.entries.countP (fun b => b.slot.active t) = 0 := by
        apply List.countP_eq_zero.mpr
        intro b m
        have := future b (sb.subset (pb.symm.subset m))
        simp [Window.active]; omega
      rw [zero,Nat.add_zero]
      exact fa t
    · have zero : x.entries.countP (fun b => b.slot.active t) = 0 := by
        apply List.countP_eq_zero.mpr
        intro b m
        have := past b (sa.subset (pa.symm.subset m))
        simp [Window.active]; omega
      rw [zero,Nat.zero_add]
      exact fb t
  · simp [combine,ea,eb,total,List.sum_append]
  · intro zs sub ok
    obtain ⟨us,vs,rfl,su,sv⟩ := List.sublist_append_iff.mp sub
    have u := ba us su (fun t => Nat.le_trans (List.sublist_append_left us vs).countP_le (ok t))
    have v := bb vs sv (fun t => Nat.le_trans (List.sublist_append_right us vs).countP_le (ok t))
    simp [combine,total,List.sum_append] at u v ⊢
    omega

private theorem reorder {xs ys : List (Booking I T)} {p : Schedule I T}
    (perm : xs.Perm ys) (ok : OptimalWithin value limit xs p) :
    OptimalWithin value limit ys p := by
  obtain ⟨⟨zs,sub,eq⟩,fits,score,best⟩ := ok
  obtain ⟨ws,pw,sw⟩ := List.exists_perm_sublist sub perm
  refine ⟨⟨_,sw,pw.trans eq⟩,fits,score,?_⟩
  intro items inc valid
  obtain ⟨us,pu,su⟩ := List.exists_perm_sublist inc perm.symm
  rw [← perm_score value pu]
  exact best us su (valid.perm pu.symm)

-- The head of a reversed group has the latest start.
private def cluster (rev : List (Booking I T)) :=
  let tick := (rev.head?.map fun b => b.slot.start).getD 0
  if rev.all (fun b => b.slot.active tick) then highest value limit rev.reverse
  else solve value limit rev.reverse

private theorem cluster_optimal (rev : List (Booking I T)) (pos : ∀ b ∈ rev, 0 < value b) :
    OptimalWithin value limit rev (cluster value limit rev) := by
  apply reorder value limit (List.reverse_perm rev)
  unfold cluster
  dsimp only
  split
  · rename_i common
    apply highest_optimal value limit _ (fun b m => pos b (by simpa using m))
      ((rev.head?.map fun b => b.slot.start).getD 0)
    exact fun b m => List.all_eq_true.mp common b (by simpa using m)
  · exact solve_optimal _ _ _

private def scanGroups (stop : Nat) (rev : List (Booking I T)) :
    List (Booking I T) → Schedule I T
  | [] => cluster value limit rev
  | a :: xs =>
    if stop ≤ a.slot.start then
      combine (cluster value limit rev) (scanGroups a.slot.stop [a] xs)
    else scanGroups (max stop a.slot.stop) (a :: rev) xs

private theorem scanGroups_optimal (stop : Nat) (rev xs : List (Booking I T))
    (past : ∀ b ∈ rev, b.slot.stop ≤ stop)
    (pos : ∀ b ∈ rev, 0 < value b) (later : ∀ b ∈ xs, 0 < value b)
    (ord : xs.Pairwise fun a b => a.slot.start ≤ b.slot.start) :
    OptimalWithin value limit (rev ++ xs) (scanGroups value limit stop rev xs) := by
  induction xs generalizing stop rev with
  | nil => simpa [scanGroups] using cluster_optimal value limit rev pos
  | cons a xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    have good := later a (by simp)
    have rest := fun b m => later b (List.mem_cons_of_mem _ m)
    rw [scanGroups]
    split
    · rename_i cut
      apply combine_optimal value limit (cluster_optimal value limit rev pos)
        (ih a.slot.stop [a] (by simp) (by simpa using good) rest tail) a.slot.start
      · exact fun b m => Nat.le_trans (past b m) cut
      · intro b m
        rcases List.mem_cons.mp m with rfl | mem
        · exact Nat.le_refl _
        · exact first b mem
    · apply reorder value limit List.perm_middle.symm
      apply ih _ (a :: rev) _ _ rest tail
      · intro b m
        rcases List.mem_cons.mp m with rfl | mem
        · omega
        · have := past b mem
          omega
      · intro b m
        rcases List.mem_cons.mp m with rfl | mem
        · exact good
        · exact pos b mem

-- Keep completed groups in reverse order so each cut takes constant stack space.
private def prepend (acc x : Schedule I T) : Schedule I T :=
  ⟨x.entries.reverseAux acc.entries,acc.score + x.score⟩

private def finish (acc x : Schedule I T) : Schedule I T :=
  ⟨acc.entries.reverseAux x.entries,acc.score + x.score⟩

private def scanTR (acc : Schedule I T) (stop : Nat) (rev : List (Booking I T)) :
    List (Booking I T) → Schedule I T
  | [] => finish acc (cluster value limit rev)
  | a :: xs =>
    if stop ≤ a.slot.start then
      scanTR (prepend acc (cluster value limit rev)) a.slot.stop [a] xs
    else scanTR acc (max stop a.slot.stop) (a :: rev) xs

private theorem scanTR_eq (acc : Schedule I T) (stop : Nat) (rev xs : List (Booking I T)) :
    scanTR value limit acc stop rev xs = finish acc (scanGroups value limit stop rev xs) := by
  induction xs generalizing acc stop rev with
  | nil => rfl
  | cons a xs ih =>
    rw [scanTR,scanGroups]
    split
    · rw [ih]
      simp [finish,prepend,combine,List.reverseAux_eq,List.append_assoc,Int.add_assoc]
    · exact ih ..

private def grouped (pool : List (Booking I T)) :=
  scanTR value limit ⟨[],0⟩ 0 [] (pool.mergeSort fun a b => a.slot.start ≤ b.slot.start)

private theorem grouped_optimal (pool : List (Booking I T)) (pos : ∀ b ∈ pool, 0 < value b) :
    OptimalWithin value limit pool (grouped value limit pool) := by
  let cmp := fun a b : Booking I T => decide (a.slot.start ≤ b.slot.start)
  have empty (x : Schedule I T) : finish ⟨[],0⟩ x = x := by
    simp [finish,List.reverseAux_eq,Int.zero_add]
  unfold grouped
  rw [scanTR_eq,empty]
  have perm := List.mergeSort_perm pool cmp
  apply reorder value limit perm
  exact scanGroups_optimal value limit 0 [] _ (by simp) (by simp)
    (fun b m => pos b (perm.subset m))
    ((List.pairwise_mergeSort (le := cmp) (by simp [cmp]; intros; omega)
      (by simp [cmp]; intros; omega) _).imp (by simp [cmp]))

variable [DecidableEq I] (owner : I) (bookings : List (Booking I T))

/-- Maximize signed value across identical channels. Ignore other owners and
nonpositive scores. Every selected booking plays its complete window. -/
def scheduleWithin : Schedule I T :=
  let pool := positive value (bookings.filter (·.owner == owner))
  if ({limit} : Capacity T).peak owner pool ≤ limit then
    ⟨pool,total value pool⟩
  else grouped value limit pool

theorem scheduleWithin_optimal :
    OptimalWithin value limit (bookings.filter (·.owner == owner))
      (scheduleWithin value limit owner bookings) := by
  let pool := bookings.filter (·.owner == owner)
  have sub : (positive value pool).Sublist pool := List.filter_sublist
  have all : ∀ b ∈ positive value pool, b.owner = owner :=
    fun b m => beq_iff_eq.mp (List.mem_filter.mp (sub.subset m)).2
  unfold scheduleWithin
  dsimp only
  split
  · rename_i ok
    rw [← channels_eq_peak,channels_le_iff_fits,
      List.filter_eq_self.mpr (fun b m => beq_iff_eq.mpr (all b m))] at ok
    exact ⟨⟨_,sub,.refl _⟩,ok,rfl,fun _ inc _ => upper value inc⟩
  · obtain ⟨⟨xs,inc,perm⟩,fits,score,best⟩ := grouped_optimal value limit (positive value pool)
      (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
    refine ⟨⟨xs,inc.trans sub,perm⟩,fits,score,?_⟩
    intro ys h ok
    apply Int.le_trans (upper value (List.Sublist.refl ys))
    exact best _ (h.filter _) (ok.sublist List.filter_sublist)

theorem scheduleWithin_channels :
    let p := scheduleWithin value limit owner bookings
    let rows := channels owner p.entries
    rows.length ≤ limit ∧ rows.flatten.Perm p.entries ∧ ∀ row ∈ rows, Chronological row := by
  obtain ⟨⟨xs,sub,perm⟩,ok,_⟩ := scheduleWithin_optimal value limit owner bookings
  let p := scheduleWithin value limit owner bookings
  have all : ∀ b ∈ p.entries, b.owner = owner := fun b m =>
    beq_iff_eq.mp (List.mem_filter.mp (sub.subset (perm.symm.subset m))).2
  have same : p.entries.filter (·.owner == owner) = p.entries :=
    List.filter_eq_self.mpr fun b m => beq_iff_eq.mpr (all b m)
  have pack := (channels_packing owner p.entries).1
  rw [same] at pack
  exact ⟨by rw [channels_le_iff_fits,same]; exact ok,
    pack,channels_order owner _⟩

/-- Extra channels cannot reduce the best total, even with negative scores. -/
theorem scheduleWithin_score_mono {small large : Nat} (le : small ≤ large) :
    (scheduleWithin value small owner bookings).score ≤
      (scheduleWithin value large owner bookings).score :=
  (scheduleWithin_optimal value small owner bookings).score_le
    (scheduleWithin_optimal value large owner bookings) le

/-- Both single-channel planners achieve the same score. Their tie choices can differ. -/
theorem scheduleWithin_one_score :
    (scheduleWithin value 1 owner bookings).score = (schedule value owner bookings).score := by
  have single : OptimalWithin value 1 (bookings.filter (·.owner == owner))
      (schedule value owner bookings) := by
    obtain ⟨sub,_,score,best⟩ := schedule_optimal value owner bookings
    exact ⟨sub,(fits_one_iff _).mpr (schedule_compatible value owner bookings),score,
      fun ys h ok => best ys h ((fits_one_iff _).mp ok)⟩
  have multi := scheduleWithin_optimal value 1 owner bookings
  exact Int.le_antisymm (multi.score_le single (Nat.le_refl 1))
    (single.score_le multi (Nat.le_refl 1))

end Gamelib.Booking
