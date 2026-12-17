import Gamelib.Time.Runs.Merge

/-! Find the runs covered by both inputs. -/

namespace Gamelib.Window

/-- The shared half-open interval, or none when the inputs only touch or are disjoint. -/
def intersect? (a b : Window) : Option Window :=
  if h : max a.start b.start < min a.stop b.stop then
    some ⟨max a.start b.start,min a.stop b.stop,h⟩
  else none

theorem intersect?_iff (a b : Window) (t : Nat) :
    (∃ w, a.intersect? b = some w ∧ w.active t) ↔ a.active t ∧ b.active t := by
  unfold intersect?
  split <;> simp [active] <;> omega

theorem intersect?_eq_none (a b : Window) : a.intersect? b = none ↔ ¬a.overlap b := by
  have := a.ordered
  have := b.ordered
  unfold intersect?
  split <;> simp [overlap] <;> omega

private def prependOverlap (a b : Window) (tail : List Window) :=
  match a.intersect? b with
  | some v => v :: tail
  | none => tail

private theorem prependOverlap_iff (a b : Window) (tail : List Window) (t : Nat) :
    (∃ v ∈ prependOverlap a b tail, v.active t) ↔
      (a.active t ∧ b.active t) ∨ ∃ v ∈ tail, v.active t := by
  unfold prependOverlap intersect?
  split <;> simp [active] <;> grind

private def sweep : List Window → List Window → List Window
  | [], _ | _, [] => []
  | a::as, b::bs =>
    if a.stop ≤ b.stop then prependOverlap a b (sweep as (b::bs))
    else prependOverlap a b (sweep (a::as) bs)
termination_by xs ys => xs.length + ys.length

private def sweepRev (acc : List Window) : List Window → List Window → List Window
  | [], _ | _, [] => acc.reverse
  | a::as, b::bs =>
    let next := prependOverlap a b acc
    if a.stop ≤ b.stop then sweepRev next as (b::bs)
    else sweepRev next (a::as) bs
termination_by xs ys => xs.length + ys.length

private theorem sweepRev_eq (acc xs ys : List Window) :
    sweepRev acc xs ys = acc.reverse ++ sweep xs ys := by
  match xs,ys with
  | [], _ => simp [sweepRev,sweep]
  | _::_, [] => simp [sweepRev,sweep]
  | a::as,b::bs =>
    rw [sweepRev,sweep]
    split
    · rw [sweepRev_eq _ as (b::bs)]
      unfold prependOverlap
      split <;> simp
    · rw [sweepRev_eq _ (a::as) bs]
      unfold prependOverlap
      split <;> simp
termination_by xs.length + ys.length

private theorem later {a : Window} {xs : List Window}
    (sep : (a::xs).Pairwise (fun u v => u.stop < v.start)) {t : Nat}
    (hit : ∃ x ∈ xs, x.active t) : a.stop < t := by
  obtain ⟨x,m,on⟩ := hit
  have := (List.pairwise_cons.mp sep).1 x m
  simp [active] at on
  omega

private theorem sweep_iff (xs ys : List Window)
    (left : xs.Pairwise (fun u v => u.stop < v.start))
    (right : ys.Pairwise (fun u v => u.stop < v.start)) (t : Nat) :
    (∃ v ∈ sweep xs ys, v.active t) ↔
      (∃ v ∈ xs, v.active t) ∧ ∃ v ∈ ys, v.active t := by
  match xs,ys with
  | [], _ => simp [sweep]
  | _::_, [] => simp [sweep]
  | a::as,b::bs =>
    have l := later (t := t) left
    have r := later (t := t) right
    rw [sweep]
    split
    · rw [prependOverlap_iff,sweep_iff as (b::bs) (List.pairwise_cons.mp left).2 right]
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
      have stop : a.active t → t < a.stop := by simp [active]
      grind
    · rw [prependOverlap_iff,sweep_iff (a::as) bs left (List.pairwise_cons.mp right).2]
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
      have stop : b.active t → t < b.stop := by simp [active]
      grind
termination_by xs.length + ys.length

private theorem prepend_separated (a b : Window) (tail : List Window)
    (sep : tail.Pairwise (fun u v => u.stop < v.start))
    (after : ∀ v ∈ tail, min a.stop b.stop < v.start) :
    (prependOverlap a b tail).Pairwise (fun u v => u.stop < v.start) := by
  by_cases h : max a.start b.start < min a.stop b.stop
  · simpa only [prependOverlap,intersect?,dite_eq_left h,List.pairwise_cons] using And.intro after sep
  · simpa [prependOverlap,intersect?,h] using sep

private theorem sweep_separated (xs ys : List Window)
    (left : xs.Pairwise (fun u v => u.stop < v.start))
    (right : ys.Pairwise (fun u v => u.stop < v.start)) :
    (sweep xs ys).Pairwise (fun u v => u.stop < v.start) := by
  have start (v : Window) : v.active v.start := by simp [active,v.ordered]
  match xs,ys with
  | [], _ => simp [sweep]
  | _::_, [] => simp [sweep]
  | a::as,b::bs =>
    have l := (List.pairwise_cons.mp left).2
    have r := (List.pairwise_cons.mp right).2
    rw [sweep]
    split
    · apply prepend_separated _ _ _ (sweep_separated as (b::bs) l right)
      intro v m
      have := later left ((sweep_iff _ _ l right _).mp ⟨v,m,start v⟩).1
      omega
    · apply prepend_separated _ _ _ (sweep_separated (a::as) bs left r)
      intro v m
      have := later right ((sweep_iff _ _ left r _).mp ⟨v,m,start v⟩).2
      omega
termination_by xs.length + ys.length

/-- Maximal runs covered by both inputs. Normalize before advancing the
earlier ending interval, so duplicates and overlapping entries count once. -/
def commonRuns (xs ys : List Window) := sweep (runs xs) (runs ys)

theorem commonRuns_iff (xs ys : List Window) (t : Nat) :
    (∃ v ∈ commonRuns xs ys, v.active t) ↔
      (∃ v ∈ xs, v.active t) ∧ ∃ v ∈ ys, v.active t := by
  rw [commonRuns,sweep_iff _ _ (runs_spec xs).1 (runs_spec ys).1,
    (runs_spec xs).2,(runs_spec ys).2]

theorem commonRuns_separated (xs ys : List Window) :
    (commonRuns xs ys).Pairwise (fun a b => a.stop < b.start) :=
  sweep_separated _ _ (runs_spec xs).1 (runs_spec ys).1

@[simp] theorem commonRuns_nil (xs : List Window) : commonRuns xs [] = [] := by
  unfold commonRuns
  cases runs xs <;> simp [runs,sweep]

@[simp] theorem nil_commonRuns (ys : List Window) : commonRuns [] ys = [] := by
  simp [commonRuns,runs,sweep]

private def commonRunsFast (xs ys : List Window) :=
  if xs.isEmpty || ys.isEmpty then [] else sweepRev [] (runs xs) (runs ys)

@[csimp] private theorem commonRuns_fast : commonRuns = commonRunsFast := by
  funext xs ys
  unfold commonRunsFast
  split
  · rename_i h
    simp only [Bool.or_eq_true,List.isEmpty_iff] at h
    rcases h with rfl | rfl <;> simp
  · simp [commonRuns,sweepRev_eq]

@[simp] theorem runs_commonRuns (xs ys : List Window) :
    runs (commonRuns xs ys) = commonRuns xs ys :=
  (runs_eq_self_iff _).mpr (commonRuns_separated xs ys)

@[simp] theorem commonRuns_self (xs : List Window) : commonRuns xs xs = runs xs := by
  apply eq_of_separated (commonRuns_separated ..) (runs_spec xs).1
  intro t
  rw [commonRuns_iff,(runs_spec xs).2,and_self]

theorem commonRuns_comm (xs ys : List Window) : commonRuns xs ys = commonRuns ys xs := by
  apply eq_of_separated (commonRuns_separated ..) (commonRuns_separated ..)
  intro t
  rw [commonRuns_iff,commonRuns_iff,and_comm]

theorem commonRuns_assoc (xs ys zs : List Window) :
    commonRuns (commonRuns xs ys) zs = commonRuns xs (commonRuns ys zs) := by
  apply eq_of_separated (commonRuns_separated ..) (commonRuns_separated ..)
  intro t
  simp only [commonRuns_iff,and_assoc]

/-- Clip coverage to a review window and merge touching and overlapping pieces. -/
def clipRuns (w : Window) (xs : List Window) := commonRuns [w] xs

theorem clipRuns_spec (w : Window) (xs : List Window) :
    (w.clipRuns xs).Pairwise (fun a b => a.stop < b.start) ∧
    ∀ t, (∃ v ∈ w.clipRuns xs, v.active t) ↔ w.active t ∧ ∃ v ∈ xs, v.active t := by
  refine ⟨commonRuns_separated ..,fun t => ?_⟩
  simp [clipRuns,commonRuns_iff]

private def clipRunsFast (w : Window) (xs : List Window) := runs (xs.filterMap w.intersect?)

@[csimp] private theorem clipRuns_fast : clipRuns = clipRunsFast := by
  funext w xs
  apply eq_of_separated (w.clipRuns_spec xs).1 (runs_spec _).1
  intro t
  rw [(w.clipRuns_spec xs).2,(runs_spec _).2]
  constructor
  · rintro ⟨hit,v,m,on⟩
    obtain ⟨u,eq,h⟩ := (w.intersect?_iff v t).mpr ⟨hit,on⟩
    exact ⟨u,List.mem_filterMap.mpr ⟨v,m,eq⟩,h⟩
  · rintro ⟨u,m,on⟩
    obtain ⟨v,mem,eq⟩ := List.mem_filterMap.mp m
    obtain ⟨hit,h⟩ := (w.intersect?_iff v t).mp ⟨u,eq,on⟩
    exact ⟨hit,v,mem,h⟩

end Gamelib.Window
