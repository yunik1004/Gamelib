import Gamelib.Space.Interpolation.Timed
import Gamelib.Time.Order
import Gamelib.Time.Schedule.Booking

/-! Report collisions between half-open animation bookings in input order. -/

namespace Gamelib.CameraRig.Tween

variable {I : Type}

/-- Both animations are active and share positive area. Start ticks count. -/
def Collide (a b : Booking I Tween) (t : Rat) : Prop :=
  (a.slot.start ≤ t ∧ t < a.slot.stop) ∧ (b.slot.start ≤ t ∧ t < b.slot.stop) ∧
    (a.task.sampleAt a.slot t).Overlaps (b.task.sampleAt b.slot t)

instance instDecidableCollide (a b : Booking I Tween) (t : Rat) : Decidable (Collide a b t) := by
  unfold Collide ScreenBox.Overlaps
  infer_instance

/-- Prefer the first common tick if it overlaps. Otherwise return a point
inside the crossing, which need not have a least time. -/
def collisionTime? (a b : Booking I Tween) : Option Rat :=
  let t := max (a.slot.start : Rat) b.slot.start
  if a.slot.overlap b.slot then
    if Collide a b t then some t
    else (a.task.overlapAt a.slot b.task b.slot).map Crossing.witness
  else none

theorem collisionTime?_spec (a b : Booking I Tween) :
    match collisionTime? a b with
    | none => ∀ t, ¬Collide a b t
    | some t => Collide a b t := by
  unfold collisionTime?
  dsimp only
  by_cases common : a.slot.overlap b.slot
  · rw [ite_eq_left common]
    by_cases clear : Collide a b (max (a.slot.start : Rat) b.slot.start)
    · rw [ite_eq_left clear]; exact clear
    · rw [ite_eq_right clear]
      cases h : a.task.overlapAt a.slot b.task b.slot with
      | none =>
        intro t hit
        obtain ⟨⟨lo,hi⟩,⟨lo',hi'⟩,over⟩ := hit
        have ne : t ≠ max (a.slot.start : Rat) b.slot.start := by
          intro e
          subst t
          exact clear ⟨⟨lo,hi⟩,⟨lo',hi'⟩,over⟩
        exact (overlapAt_none_iff ..).mp h t (by grind) hi (by grind) hi' over
      | some c =>
        obtain ⟨⟨lo,hi⟩,⟨lo',hi'⟩,over⟩ :=
          (overlapAt_iff ..).mp ⟨c,h,c.during_witness⟩
        exact ⟨⟨by grind,hi⟩,⟨by grind,hi'⟩,over⟩
  · rw [ite_eq_right common]
    intro t hit
    obtain ⟨⟨lo,hi⟩,⟨lo',hi'⟩,_⟩ := hit
    apply common
    simp only [Window.overlap,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨Rat.natCast_lt_natCast.mp (by grind),Rat.natCast_lt_natCast.mp (by grind)⟩

structure Collision (I : Type) where
  first : Booking I Tween
  second : Booking I Tween
  time : Rat

private def reportPair (a b : Booking I Tween) :=
  (collisionTime? a b).map (Collision.mk a b)

/-- Report each colliding pair of occurrences once, in input order. Owners label
animations and do not partition the screen. -/
def collisions : List (Booking I Tween) → List (Collision I)
  | [] => []
  | a :: rest =>
    rest.filterMap (reportPair a) ++ collisions rest

theorem mem_collisions (xs : List (Booking I Tween)) (c : Collision I) :
    c ∈ collisions xs ↔ [c.first,c.second].Sublist xs ∧
      collisionTime? c.first c.second = some c.time := by
  cases c with
  | mk a b t =>
    induction xs with
    | nil => simp [collisions]
    | cons x xs ih =>
      simp only [collisions,reportPair,List.mem_append,List.mem_filterMap,Option.map_eq_some_iff,
        Collision.mk.injEq,ih,List.sublist_cons_iff,List.cons.injEq]
      grind

theorem collision_sound {xs : List (Booking I Tween)} {c : Collision I}
    (m : c ∈ collisions xs) : Collide c.first c.second c.time := by
  have spec := collisionTime?_spec c.first c.second
  rw [((mem_collisions xs c).mp m).2] at spec
  exact spec

theorem collisions_empty_iff (xs : List (Booking I Tween)) :
    collisions xs = [] ↔ xs.Pairwise (fun a b => ∀ t, ¬ Collide a b t) := by
  rw [List.pairwise_iff_forall_sublist]
  constructor
  · intro no a b m
    have spec := collisionTime?_spec a b
    cases e : collisionTime? a b with
    | none => rwa [e] at spec
    | some t =>
      have := (mem_collisions xs ⟨a,b,t⟩).mpr ⟨m,e⟩
      simp [no] at this
  · intro clear
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c m
    exact clear ((mem_collisions xs c).mp m).1 c.time (collision_sound m)

private theorem pastEnd {sorted : Bool} {a b : Booking I Tween} {bs : List (Booking I Tween)}
    (order : sorted → (b :: bs).Pairwise (fun x y => x.slot.start ≤ y.slot.start))
    (stop : sorted && a.slot.stop ≤ b.slot.start) :
    ∀ c ∈ b :: bs, reportPair a c = none := by
  obtain ⟨yes,late⟩ := Bool.and_eq_true_iff.mp stop
  have bound := (List.pairwise_cons.mp (order yes)).1
  intro c m
  have le : b.slot.start ≤ c.slot.start := by
    rcases List.mem_cons.mp m with rfl | m
    · exact Nat.le_refl _
    · exact bound c m
  have disjoint : a.slot.overlap c.slot = false := by
    simp [Window.overlap] at late ⊢
    omega
  simp [reportPair,collisionTime?,disjoint]

private def collectAgainst (sorted : Bool) (a : Booking I Tween) :
    List (Booking I Tween) → List (Collision I) → List (Collision I)
  | [], acc => acc
  | b :: bs, acc =>
    if sorted && a.slot.stop ≤ b.slot.start then acc
    else collectAgainst sorted a bs (match reportPair a b with
      | some c => c :: acc
      | none => acc)

private theorem collectAgainst_eq (sorted : Bool) (a : Booking I Tween)
    (xs : List (Booking I Tween)) (acc : List (Collision I))
    (order : sorted → xs.Pairwise (fun x y => x.slot.start ≤ y.slot.start)) :
    (collectAgainst sorted a xs acc).reverse = acc.reverse ++ xs.filterMap (reportPair a) := by
  induction xs generalizing acc with
  | nil => simp [collectAgainst]
  | cons b bs ih =>
    rw [collectAgainst]
    split
    · rename_i stop
      rw [List.filterMap_eq_nil_iff.mpr (pastEnd order stop),List.append_nil]
    · rw [ih _ (fun h => (List.pairwise_cons.mp (order h)).2),List.filterMap_cons]
      cases reportPair a b <;> simp

private def collectPairs (sorted : Bool) :
    List (Booking I Tween) → List (Collision I) → List (Collision I)
  | [], acc => acc.reverse
  | a :: rest, acc => collectPairs sorted rest (collectAgainst sorted a rest acc)

private theorem collectPairs_eq (sorted : Bool) (xs : List (Booking I Tween))
    (acc : List (Collision I))
    (order : sorted → xs.Pairwise (fun x y => x.slot.start ≤ y.slot.start)) :
    collectPairs sorted xs acc = acc.reverse ++ collisions xs := by
  induction xs generalizing acc with
  | nil => simp [collectPairs,collisions]
  | cons a rest ih =>
    have tail := fun h => (List.pairwise_cons.mp (order h)).2
    rw [collectPairs,ih _ tail,collectAgainst_eq _ _ _ _ tail,collisions,List.append_assoc]

private def collectCollisions (xs : List (Booking I Tween)) :=
  collectPairs (TimeOrder.check (·.slot.start) xs) xs []

@[csimp] private theorem collisions_fast : @collisions = @collectCollisions := by
  funext I xs
  rw [collectCollisions,collectPairs_eq _ _ _ (TimeOrder.check_iff (·.slot.start) xs).mp]
  rfl

private def firstAgainst (sorted : Bool) (a : Booking I Tween) :
    List (Booking I Tween) → Option (Collision I)
  | [] => none
  | b :: bs =>
    if sorted && a.slot.stop ≤ b.slot.start then none
    else match reportPair a b with
      | some c => some c
      | none => firstAgainst sorted a bs

private theorem firstAgainst_eq (sorted : Bool) (a : Booking I Tween)
    (xs : List (Booking I Tween))
    (order : sorted → xs.Pairwise (fun x y => x.slot.start ≤ y.slot.start)) :
    firstAgainst sorted a xs = xs.findSome? (reportPair a) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [firstAgainst]
    split
    · rename_i stop
      exact (List.findSome?_eq_none_iff.mpr (pastEnd order stop)).symm
    · rw [List.findSome?_cons,ih (fun h => (List.pairwise_cons.mp (order h)).2)]
      cases reportPair a b <;> rfl

private def scanPairs (sorted : Bool) : List (Booking I Tween) → Option (Collision I)
  | [] => none
  | a :: rest =>
    match firstAgainst sorted a rest with
    | some c => some c
    | none => scanPairs sorted rest

/-- First colliding pair in input order. For nondecreasing start times,
skip the remaining partners once their windows start too late. -/
def firstCollision? (xs : List (Booking I Tween)) :=
  scanPairs (TimeOrder.check (·.slot.start) xs) xs

private theorem scanPairs_eq (sorted : Bool) (xs : List (Booking I Tween))
    (order : sorted → xs.Pairwise (fun x y => x.slot.start ≤ y.slot.start)) :
    scanPairs sorted xs = (collisions xs).head? := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have tail := fun h => (List.pairwise_cons.mp (order h)).2
    rw [scanPairs,firstAgainst_eq sorted a rest tail,ih tail,collisions,
      List.head?_append,List.head?_filterMap]
    cases rest.findSome? (reportPair a) <;> rfl

theorem firstCollision?_eq (xs : List (Booking I Tween)) :
    firstCollision? xs = (collisions xs).head? :=
  scanPairs_eq _ xs (TimeOrder.check_iff (·.slot.start) xs).mp

theorem firstCollision?_sound {xs : List (Booking I Tween)} {c : Collision I}
    (h : firstCollision? xs = some c) : Collide c.first c.second c.time := by
  rw [firstCollision?_eq,List.head?_eq_some_iff] at h
  obtain ⟨rest,e⟩ := h
  exact collision_sound (xs := xs) (by rw [e]; simp)

theorem firstCollision?_none_iff (xs : List (Booking I Tween)) :
    firstCollision? xs = none ↔ xs.Pairwise (fun a b => ∀ t, ¬ Collide a b t) := by
  rw [firstCollision?_eq,List.head?_eq_none_iff,collisions_empty_iff]

end Gamelib.CameraRig.Tween
