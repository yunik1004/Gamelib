import Gamelib.Time.Schedule
import Gamelib.Space.Zoom

namespace Gamelib.CameraRig

/-- Open interval of normalized time within a camera transition. -/
structure Exposure where
  enter : Rat
  leave : Rat
  lower : 0 ≤ enter
  ordered : enter < leave
  upper : leave ≤ 1
  deriving Repr, DecidableEq

namespace Exposure

def During (span : Exposure) (t : Rat) := span.enter < t ∧ t < span.leave

def witness (span : Exposure) := (span.enter + span.leave) / 2

theorem during_witness (span : Exposure) : span.During span.witness := by
  have pos : (0 : Rat) < 2 := by decide
  have h := span.ordered
  simp only [During,witness,Rat.lt_div_iff pos,Rat.div_lt_iff pos]
  grind

private def restrict (s : Exposure) (a b : Rat) : Option Exposure :=
  if h : a < b then
    let start := max s.enter (-a / (b-a))
    if ok : start < s.leave then
      some ⟨start,s.leave,by have := s.lower; unfold start; grind,ok,s.upper⟩
    else none
  else if h : b < a then
    let stop := min s.leave (a / (a-b))
    if ok : s.enter < stop then
      some ⟨s.enter,stop,s.lower,ok,by have := s.upper; unfold stop; grind⟩
    else none
  else if 0 < a then some s else none

private theorem restrict_iff (s : Exposure) (a b t : Rat) :
    (∃ r, s.restrict a b = some r ∧ r.During t) ↔
      s.During t ∧ 0 < a + t*(b-a) := by
  unfold restrict
  split
  · have pos : 0 < b-a := by grind
    have eq : -a / (b-a) < t ↔ 0 < a + t*(b-a) := by rw [Rat.div_lt_iff pos]; grind
    dsimp only
    split <;> simp [During] <;> grind
  · split
    · have pos : 0 < a-b := by grind
      have eq : t < a / (a-b) ↔ 0 < a + t*(b-a) := by rw [Rat.lt_div_iff pos]; grind
      dsimp only
      split <;> simp [During] <;> grind
    · have e : b = a := by grind
      subst b
      split <;> simp [During] <;> grind

/-- Normalized times when a linearly interpolated value is strictly positive. -/
def positive (a b : Rat) :=
  restrict ⟨0,1,by decide,by decide,by decide⟩ a b

theorem positive_iff (a b t : Rat) :
    (∃ span, positive a b = some span ∧ span.During t) ↔
      (0 < t ∧ t < 1) ∧ 0 < a + t*(b-a) :=
  restrict_iff _ _ _ _

private def solve (s : Exposure) : List (Rat × Rat) → Option Exposure
  | [] => some s
  | (a,b)::rest => (s.restrict a b).bind fun r => solve r rest

private theorem solve_iff (s : Exposure) (gaps : List (Rat × Rat)) (t : Rat) :
    (∃ r, s.solve gaps = some r ∧ r.During t) ↔
      s.During t ∧ ∀ g ∈ gaps, 0 < g.1 + t*(g.2-g.1) := by
  induction gaps generalizing s with
  | nil => simp [solve]
  | cons g gs ih =>
    obtain ⟨a,b⟩ := g
    have step := restrict_iff s a b t
    cases h : s.restrict a b with
    | none => simp [solve,h] at step ⊢; grind
    | some r =>
      simp [solve,h] at step ⊢
      rw [ih,step]
      grind

end Exposure

/-- Unrounded screen edges in pixels. Offscreen coordinates may be negative. -/
structure ScreenBox where
  left : Rat
  top : Rat
  right : Rat
  bottom : Rat
  deriving Repr, DecidableEq

def ScreenBox.ofRect (r : Rect) : ScreenBox :=
  ⟨r.x,r.y,r.x+r.width,r.y+r.height⟩

def Shot.projectBox (s : Shot) (world : Rect) : ScreenBox :=
  let project := fun (x offset : Nat) =>
    (((x*s.zoom.pixels : Nat) : Rat) - offset) / s.zoom.units
  ⟨project world.x s.origin.1,project world.y s.origin.2,
    project (world.x+world.width) s.origin.1,project (world.y+world.height) s.origin.2⟩

/-- Positive intersection area excludes empty rectangles and edge contact. -/
def ScreenBox.Overlaps (a b : ScreenBox) : Prop :=
  max a.left b.left < min a.right b.right ∧ max a.top b.top < min a.bottom b.bottom

structure Tween where
  start : ScreenBox
  finish : ScreenBox
  deriving Repr, DecidableEq

namespace Tween

def sample (m : Tween) (t : Rat) : ScreenBox :=
  let lerp := fun (f : ScreenBox → Rat) => f m.start + t*(f m.finish - f m.start)
  ⟨lerp ScreenBox.left,lerp ScreenBox.top,lerp ScreenBox.right,lerp ScreenBox.bottom⟩

@[simp] theorem sample_start (m : Tween) : m.sample 0 = m.start := by
  simp [sample,Rat.add_zero]

@[simp] theorem sample_finish (m : Tween) : m.sample 1 = m.finish := by
  have eq (a b : Rat) : a + 1*(b-a) = b := by grind
  simp only [sample,eq]

private def gap (a b : Tween) (hi lo : ScreenBox → Rat) : Rat × Rat :=
  (hi a.start - lo b.start,hi a.finish - lo b.finish)

private theorem gap_pos (a b : Tween) (hi lo : ScreenBox → Rat) (t : Rat) :
    0 < (gap a b hi lo).1 + t*((gap a b hi lo).2-(gap a b hi lo).1) ↔
      lo b.start + t*(lo b.finish-lo b.start) < hi a.start + t*(hi a.finish-hi a.start) := by
  simp only [gap]
  grind

private def gaps (a b : Tween) :=
  [gap a a ScreenBox.right ScreenBox.left,gap b b ScreenBox.right ScreenBox.left,
   gap a b ScreenBox.right ScreenBox.left,gap b a ScreenBox.right ScreenBox.left,
   gap a a ScreenBox.bottom ScreenBox.top,gap b b ScreenBox.bottom ScreenBox.top,
   gap a b ScreenBox.bottom ScreenBox.top,gap b a ScreenBox.bottom ScreenBox.top]

/-- Clip the transition against each linear inequality for positive area. -/
def overlap (a b : Tween) : Option Exposure :=
  Exposure.solve ⟨0,1,by decide,by decide,by decide⟩ (a.gaps b)

private theorem axis (x y u v : Rat) :
    max x y < min u v ↔ x < u ∧ y < v ∧ y < u ∧ x < v := by grind

theorem overlap_iff (a b : Tween) (t : Rat) :
    (∃ span, a.overlap b = some span ∧ span.During t) ↔
      (0 < t ∧ t < 1) ∧ (a.sample t).Overlaps (b.sample t) := by
  rw [overlap,Exposure.solve_iff]
  simp only [gaps,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,gap_pos,
    Exposure.During,ScreenBox.Overlaps,axis,sample]
  simp only [and_assoc]

/-- Progress on the original clock, including extrapolation outside the window. -/
def phase (w : Window) (t : Rat) := (t - w.start) / ((w.stop : Rat) - w.start)

def stamp (w : Window) (u : Rat) := w.start + u * ((w.stop : Rat) - w.start)

private theorem durationPos (w : Window) : 0 < (w.stop : Rat) - w.start := by
  have := Rat.natCast_lt_natCast.mpr w.ordered
  grind

theorem stamp_iff (w : Window) (t a b : Rat) :
    stamp w a < t ∧ t < stamp w b ↔ a < phase w t ∧ phase w t < b := by
  rw [phase,Rat.lt_div_iff (durationPos w),Rat.div_lt_iff (durationPos w)]
  unfold stamp
  grind

theorem phase_range (w : Window) (t : Rat) :
    (w.start : Rat) < t ∧ t < w.stop ↔ 0 < phase w t ∧ phase w t < 1 := by
  have := stamp_iff w t 0 1
  unfold stamp at this
  grind

def sampleAt (m : Tween) (w : Window) (t : Rat) := m.sample (phase w t)

private def rebase (m : Tween) (w s : Window) : Tween :=
  ⟨m.sampleAt w s.start,m.sampleAt w s.stop⟩

private theorem rebase_sample (m : Tween) (w s : Window) (t : Rat) :
    (m.rebase w s).sample (phase s t) = m.sampleAt w t := by
  have cancel : phase s t * ((s.stop : Rat) - s.start) = t - s.start :=
    Rat.div_mul_cancel (by have := durationPos s; grind)
  have aux (a b : Rat) :
      a + phase w s.start * (b-a) + phase s t *
        ((a + phase w s.stop * (b-a)) - (a + phase w s.start * (b-a))) =
        a + phase w t * (b-a) := by
    generalize phase s t = u at *
    simp only [phase,Rat.div_def]
    grind
  simp only [rebase,sampleAt,sample,aux]

/-- Open interval in absolute ticks. -/
structure Crossing where
  enter : Rat
  leave : Rat
  ordered : enter < leave
  deriving Repr, DecidableEq

def Crossing.During (c : Crossing) (t : Rat) := c.enter < t ∧ t < c.leave

def Crossing.witness (c : Crossing) := (c.enter + c.leave)/2

theorem Crossing.during_witness (c : Crossing) : c.During c.witness := by
  have pos : (0 : Rat) < 2 := by decide
  have := c.ordered
  simp only [During,witness,Rat.lt_div_iff pos,Rat.div_lt_iff pos]
  grind

private def absolute (w : Window) (e : Exposure) : Crossing :=
  ⟨stamp w e.enter,stamp w e.leave,by
    have h := Rat.mul_lt_mul_of_pos_right e.ordered (durationPos w)
    unfold stamp
    grind⟩

/-- Compare linear edge motion on independent clocks. Both windows are open. -/
def overlapAt (a : Tween) (w : Window) (b : Tween) (v : Window) : Option Crossing :=
  if h : max w.start v.start < min w.stop v.stop then
    let s := Window.mk _ _ h
    ((a.rebase w s).overlap (b.rebase v s)).map (absolute s)
  else none

theorem overlapAt_iff (a : Tween) (w : Window) (b : Tween) (v : Window) (t : Rat) :
    (∃ c, a.overlapAt w b v = some c ∧ c.During t) ↔
      ((w.start : Rat) < t ∧ t < w.stop) ∧ ((v.start : Rat) < t ∧ t < v.stop) ∧
        (a.sampleAt w t).Overlaps (b.sampleAt v t) := by
  have range : (((max w.start v.start : Nat) : Rat) < t ∧ t < (min w.stop v.stop : Nat)) ↔
      ((w.start : Rat) < t ∧ t < w.stop) ∧ ((v.start : Rat) < t ∧ t < v.stop) := by
    simp only [Nat.max_def,Nat.min_def]
    split <;> split <;> rename_i lo hi <;>
      simp only [← Rat.natCast_le_natCast (a := w.start) (b := v.start),
        ← Rat.natCast_le_natCast (a := w.stop) (b := v.stop)] at lo hi <;> grind
  rw [← and_assoc,← range]
  unfold overlapAt
  split
  · rename_i h
    let s := Window.mk _ _ h
    have hit := overlap_iff (a.rebase w s) (b.rebase v s) (phase s t)
    rw [rebase_sample,rebase_sample,← phase_range] at hit
    refine Iff.trans ?_ hit
    constructor
    · rintro ⟨c,hc,on⟩
      obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp hc
      exact ⟨e,he,(stamp_iff s t _ _).mp on⟩
    · rintro ⟨e,he,on⟩
      exact ⟨absolute s e,Option.map_eq_some_iff.mpr ⟨e,he,rfl⟩,(stamp_iff s t _ _).mpr on⟩
  · rename_i h
    simp only [reduceCtorEq,false_and,exists_false,false_iff]
    exact fun z => h (Rat.natCast_lt_natCast.mp (by have := z.1; grind))

theorem overlapAt_none_iff (a : Tween) (w : Window) (b : Tween) (v : Window) :
    a.overlapAt w b v = none ↔
      ∀ t : Rat, w.start < t → t < w.stop → v.start < t → t < v.stop →
        ¬ (a.sampleAt w t).Overlaps (b.sampleAt v t) := by
  constructor
  · intro no t lo hi lo' hi' shared
    obtain ⟨c,h,_⟩ := (overlapAt_iff a w b v t).mpr ⟨⟨lo,hi⟩,⟨lo',hi'⟩,shared⟩
    simp [no] at h
  · intro clear
    cases e : a.overlapAt w b v with
    | none => rfl
    | some c =>
      obtain ⟨⟨lo,hi⟩,⟨lo',hi'⟩,shared⟩ :=
        (overlapAt_iff a w b v _).mp ⟨c,e,c.during_witness⟩
      exact (clear _ lo hi lo' hi' shared).elim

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

private def orderedFrom (low : Nat) : List (Booking I Tween) → Bool
  | [] => true
  | b :: rest => low ≤ b.slot.start && orderedFrom b.slot.start rest

private theorem orderedFrom_sound (low : Nat) (xs : List (Booking I Tween))
    (h : orderedFrom low xs) :
    (∀ b ∈ xs, low ≤ b.slot.start) ∧ xs.Pairwise (fun a b => a.slot.start ≤ b.slot.start) := by
  induction xs generalizing low with
  | nil => simp
  | cons b bs ih =>
    simp only [orderedFrom,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨bound,tail⟩ := ih b.slot.start h.2
    exact ⟨List.forall_mem_cons.mpr ⟨h.1,fun c m => Nat.le_trans h.1 (bound c m)⟩,
      List.pairwise_cons.mpr ⟨bound,tail⟩⟩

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
  collectPairs (orderedFrom 0 xs) xs []

@[csimp] private theorem collisions_fast : @collisions = @collectCollisions := by
  funext I xs
  rw [collectCollisions,collectPairs_eq _ _ _ (fun h => (orderedFrom_sound 0 xs h).2)]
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
  scanPairs (orderedFrom 0 xs) xs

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
  scanPairs_eq _ xs (fun h => (orderedFrom_sound 0 xs h).2)

theorem firstCollision?_sound {xs : List (Booking I Tween)} {c : Collision I}
    (h : firstCollision? xs = some c) : Collide c.first c.second c.time := by
  rw [firstCollision?_eq,List.head?_eq_some_iff] at h
  obtain ⟨rest,e⟩ := h
  exact collision_sound (xs := xs) (by rw [e]; simp)

theorem firstCollision?_none_iff (xs : List (Booking I Tween)) :
    firstCollision? xs = none ↔ xs.Pairwise (fun a b => ∀ t, ¬ Collide a b t) := by
  rw [firstCollision?_eq,List.head?_eq_none_iff,collisions_empty_iff]

end Tween

/-- Interpolate the projected edges of a fixed world rectangle between shots. -/
def Shot.transition (first last : Shot) (world : Rect) : Tween :=
  ⟨first.projectBox world,last.projectBox world⟩

def Tween.fixed (r : Rect) : Tween := ⟨.ofRect r,.ofRect r⟩

@[simp] theorem Tween.sample_fixed (r : Rect) (t : Rat) :
    (Tween.fixed r).sample t = .ofRect r := by
  have eq (x : Rat) : x + t*(x-x) = x := by grind
  simp only [fixed,sample,eq]

structure Obstruction (Id : Type) where
  target : Target Id
  overlay : Rect
  span : Exposure
  deriving Repr, DecidableEq

variable {Id : Type} (first last : Shot) (targets : List (Target Id)) (overlays : List Rect)

/-- Report all occlusions during the open transition, in subject then overlay order. -/
def Shot.obstructions : List (Obstruction Id) :=
  targets.flatMap fun subject =>
    let path := first.transition last subject.world
    overlays.filterMap fun panel =>
      (path.overlap (.fixed panel)).map (Obstruction.mk subject panel)

theorem Shot.mem_obstructions (o : Obstruction Id) :
    o ∈ first.obstructions last targets overlays ↔
      o.target ∈ targets ∧ o.overlay ∈ overlays ∧
      (first.transition last o.target.world).overlap (.fixed o.overlay) = some o.span := by
  cases o
  simp [obstructions,List.mem_flatMap,List.mem_filterMap,Option.map_eq_some_iff,and_assoc,
    and_left_comm,and_comm]

theorem Shot.obstructions_iff (subject : Target Id) (panel : Rect) (t : Rat) :
    (∃ span, ⟨subject,panel,span⟩ ∈ first.obstructions last targets overlays ∧ span.During t) ↔
      subject ∈ targets ∧ panel ∈ overlays ∧ (0 < t ∧ t < 1) ∧
      ((first.transition last subject.world).sample t).Overlaps (.ofRect panel) := by
  simp only [mem_obstructions]
  have h := (first.transition last subject.world).overlap_iff (.fixed panel) t
  rw [Tween.sample_fixed] at h
  rw [← h]
  grind

theorem Shot.obstructions_empty_iff :
    first.obstructions last targets overlays = [] ↔
      ∀ subject ∈ targets, ∀ panel ∈ overlays, ∀ t : Rat, 0 < t → t < 1 →
        ¬((first.transition last subject.world).sample t).Overlaps (.ofRect panel) := by
  constructor
  · intro empty subject m panel n t lo hi hit
    obtain ⟨_,mem,_⟩ := (first.obstructions_iff last targets overlays subject panel t).mpr
      ⟨m,n,⟨lo,hi⟩,hit⟩
    simp [empty] at mem
  · intro clear
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨subject,panel,span⟩ mem
    obtain ⟨m,n,⟨lo,hi⟩,hit⟩ :=
      (first.obstructions_iff last targets overlays subject panel span.witness).mp
        ⟨span,mem,span.during_witness⟩
    exact clear subject m panel n _ lo hi hit

/-- Verify both endpoint placements and HUD clearance between them. -/
def checkTransition (rig : CameraRig) : Bool :=
  first.check rig targets overlays && last.check rig targets overlays &&
    (first.obstructions last targets overlays).isEmpty

theorem checkTransition_iff (rig : CameraRig) :
    rig.checkTransition first last targets overlays ↔
      first.Valid rig targets overlays ∧ last.Valid rig targets overlays ∧
      ∀ subject ∈ targets, ∀ panel ∈ overlays, ∀ t : Rat, 0 < t → t < 1 →
        ¬((first.transition last subject.world).sample t).Overlaps (.ofRect panel) := by
  simp only [checkTransition,Bool.and_eq_true,Shot.check_iff,List.isEmpty_iff,
    Shot.obstructions_empty_iff,and_assoc]

end Gamelib.CameraRig
