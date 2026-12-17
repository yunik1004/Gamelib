import Gamelib.Time.Schedule.Window

namespace Gamelib

-- A node stores a uniform increment and the largest child load.
-- Splitting a constant span allocates children only on a partial update.
private inductive LoadTree where
  | flat (value : Nat)
  | fork (bias high : Nat) (left right : LoadTree)

namespace LoadTree

private def peak : LoadTree → Nat
  | .flat n => n
  | .fork b h _ _ => b+h

private def join (b : Nat) (l r : LoadTree) := fork b (max l.peak r.peak) l r

private def shift (n : Nat) : LoadTree → LoadTree
  | .flat v => .flat (v+n)
  | .fork b h l r => .fork (b+n) h l r

private def parts : LoadTree → Nat × LoadTree × LoadTree
  | .flat v => (v,.flat 0,.flat 0)
  | .fork b _ l r => (b,l,r)

private def add (w : Window) (n a z : Nat) (tree : LoadTree) : LoadTree :=
  if z ≤ w.start ∨ w.stop ≤ a then tree
  else if w.start ≤ a ∧ z ≤ w.stop then tree.shift n
  else
    let m := (a+z)/2
    let (b,l,r) := tree.parts
    join b (add w n a m l) (add w n m z r)
termination_by z-a
decreasing_by all_goals omega

private def query (w : Window) (a z carry : Nat) (tree : LoadTree) : Nat :=
  if z ≤ w.start ∨ w.stop ≤ a then 0
  else if w.start ≤ a ∧ z ≤ w.stop then carry + tree.peak
  else match tree with
    | .flat v => carry+v
    | .fork b _ l r =>
      let m := (a+z)/2
      max (query w a m (carry+b) l) (query w m z (carry+b) r)

private inductive Tracks : Nat → Nat → (Nat → Nat) → LoadTree → Prop where
  | flat {a z v f} (eq : ∀ t, a ≤ t → t < z → f t = v) : Tracks a z f (.flat v)
  | fork {a z b f g l r} (width : a+1 < z) (eq : ∀ t, a ≤ t → t < z → f t = b + g t)
      (left : Tracks a ((a+z)/2) g l) (right : Tracks ((a+z)/2) z g r) :
      Tracks a z f (join b l r)

private theorem Tracks.peak_iff {a z f tree} (h : Tracks a z f tree) (span : a < z)
    (carry k : Nat) :
    carry + tree.peak ≤ k ↔ ∀ t, a ≤ t → t < z → carry + f t ≤ k := by
  induction h generalizing carry with
  | @flat a z v f eq =>
    exact ⟨fun ok t lo hi => by rw [eq t lo hi]; exact ok,
      fun ok => by simpa [peak,eq a (Nat.le_refl _) span] using ok a (Nat.le_refl _) span⟩
  | @fork a z b f g l r width eq left right il ir =>
    have lo : a < (a+z)/2 := by omega
    have hi : (a+z)/2 < z := by omega
    rw [join,peak,← Nat.add_assoc,show ∀ x y, x + max l.peak r.peak ≤ y ↔
        x + l.peak ≤ y ∧ x + r.peak ≤ y by intros; omega,il lo,ir hi]
    constructor
    · rintro ⟨x,y⟩ t u v
      rw [eq t u v,← Nat.add_assoc]
      by_cases h : t < (a+z)/2
      · exact x t u h
      · exact y t (by omega) v
    · intro ok
      constructor <;> intro t x y <;>
        simpa [eq t (by omega) (by omega),Nat.add_assoc] using ok t (by omega) (by omega)

private theorem Tracks.query_iff {a z f tree} (h : Tracks a z f tree) (span : a < z)
    (w : Window) (carry k : Nat) :
    tree.query w a z carry ≤ k ↔
      ∀ t, a ≤ t → t < z → w.active t → carry + f t ≤ k := by
  have ord := w.ordered
  induction h generalizing carry with
  | @flat a z v f eq =>
    rw [query]
    split
    · simp [Window.active]; omega
    · have inside : w.active (max a w.start) := by simp [Window.active]; omega
      have lo : a ≤ max a w.start := by omega
      have hi : max a w.start < z := by omega
      simp only [peak,ite_self]
      exact ⟨fun ok t x y _ => by rw [eq t x y]; exact ok,
        fun ok => by simpa [eq _ lo hi] using ok _ lo hi inside⟩
  | @fork a z b f g l r width eq left right il ir =>
    rw [query.eq_def]
    split
    · simp [Window.active]; omega
    split
    · rw [Tracks.peak_iff (.fork width eq left right) span]
      exact ⟨fun ok t x y _ => ok t x y,
        fun ok t x y => ok t x y (by simp [Window.active]; omega)⟩
    simp only [join,Nat.max_le,il (by omega),ir (by omega)]
    constructor
    · rintro ⟨x,y⟩ t u v active
      rw [eq t u v,← Nat.add_assoc]
      by_cases h : t < (a+z)/2
      · exact x t u h active
      · exact y t (by omega) v active
    · intro ok
      constructor <;> intro t x y active <;>
        simpa [eq t (by omega) (by omega),Nat.add_assoc] using ok t (by omega) (by omega) active

-- Skip disjoint spans and subtrees whose maximum fits. Visit the earlier
-- half first and only descend into the later half if the earlier one fits.
private def first (w : Window) (limit a z carry : Nat) (tree : LoadTree) : Option (Nat × Nat) :=
  if z ≤ w.start ∨ w.stop ≤ a ∨ carry + tree.peak ≤ limit then none
  else match tree with
    | .flat v => some (max a w.start,carry+v)
    | .fork b _ l r =>
      let m := (a+z)/2
      first w limit a m (carry+b) l <|> first w limit m z (carry+b) r

private theorem Tracks.first_spec {a z f tree} (h : Tracks a z f tree) (span : a < z)
    (w : Window) (limit carry : Nat) :
    match tree.first w limit a z carry with
    | none => ∀ t, a ≤ t → t < z → w.active t → carry + f t ≤ limit
    | some (t,v) => a ≤ t ∧ t < z ∧ w.active t ∧ v = carry + f t ∧ limit < v ∧
        ∀ u, a ≤ u → u < t → w.active u → carry + f u ≤ limit := by
  have ord := w.ordered
  induction h generalizing carry with
  | @flat a z v f eq =>
    rw [first]
    by_cases skip : z ≤ w.start ∨ w.stop ≤ a ∨ carry + (LoadTree.flat v).peak ≤ limit
    · rw [ite_eq_left skip]
      intro t x y active
      rw [eq t x y]
      simp [peak,Window.active] at skip active
      omega
    · rw [ite_eq_right skip]
      simp only [peak] at skip
      refine ⟨by omega,by omega,by simp [Window.active]; omega,?_,by omega,?_⟩
      · rw [eq _ (by omega) (by omega)]
      · intro t x y active
        simp [Window.active] at active
        omega
  | @fork a z b f g l r width eq left right il ir =>
    rw [first.eq_def]
    by_cases skip : z ≤ w.start ∨ w.stop ≤ a ∨ carry + (join b l r).peak ≤ limit
    · rw [ite_eq_left skip]
      intro t lo hi active
      rcases skip with before | after | low
      · simp [Window.active] at active; omega
      · simp [Window.active] at active; omega
      exact (Tracks.peak_iff (.fork width eq left right) span carry limit).mp low t lo hi
    let m := (a+z)/2
    specialize il (by omega) (carry+b)
    specialize ir (by omega) (carry+b)
    have same (t : Nat) (lo : a ≤ t) (hi : t < z) : carry + f t = carry+b+g t := by
      rw [eq t lo hi,Nat.add_assoc]
    rw [ite_eq_right skip]
    simp only [join]
    cases hl : l.first w limit a m (carry+b) with
    | some p =>
      obtain ⟨t,v⟩ := p
      rw [hl] at il
      obtain ⟨lo,hi,active,load,over,prior⟩ := il
      refine ⟨lo,by omega,active,load.trans (same t lo (by omega)).symm,over,?_⟩
      intro u x y live
      rw [same u x (by omega)]
      exact prior u x y live
    | none =>
      rw [hl] at il
      have earlier (t : Nat) (x : a ≤ t) (y : t < m) (live : w.active t) :
          carry + f t ≤ limit := by
        rw [same t x (by omega)]
        exact il t x y live
      cases hr : r.first w limit m z (carry+b) with
      | none =>
        rw [hr] at ir
        intro t x y live
        by_cases early : t < m
        · exact earlier t x early live
        rw [same t x y]
        exact ir t (by omega) y live
      | some p =>
        obtain ⟨t,v⟩ := p
        rw [hr] at ir
        obtain ⟨lo,hi,active,load,over,prior⟩ := ir
        refine ⟨by omega,hi,active,load.trans (same t (by omega) hi).symm,over,?_⟩
        intro u x y live
        by_cases early : u < m
        · exact earlier u x early live
        rw [same u x (by omega)]
        exact prior u (by omega) y live

private theorem Tracks.add {a z f tree} (h : Tracks a z f tree) (w : Window) (n : Nat) :
    Tracks a z (fun t => f t + if w.active t then n else 0) (tree.add w n a z) := by
  rw [LoadTree.add]
  split
  · have same (t) (x : a ≤ t) (y : t < z) : w.active t = false := by
      simp [Window.active]; omega
    cases h with
    | flat eq => exact .flat (fun t x y => by simp [same t x y,eq t x y])
    | fork width eq left right =>
      exact .fork width (fun t x y => by simp [same t x y,eq t x y]) left right
  split
  · have inside (t) (x : a ≤ t) (y : t < z) : w.active t := by
      simp [Window.active]; omega
    cases h with
    | flat eq => exact .flat (fun t x y => by simp [inside t x y,eq t x y])
    | fork width eq left right =>
      apply Tracks.fork (b := _+n) width _ left right
      intro t x y
      simp [inside t x y,eq t x y,Nat.add_right_comm]
  have width : a+1 < z := by omega
  obtain ⟨g,eq,left,right⟩ : ∃ g : Nat → Nat,
      (∀ t, a ≤ t → t < z → f t = tree.parts.1 + g t) ∧
      Tracks a ((a+z)/2) g tree.parts.2.1 ∧ Tracks ((a+z)/2) z g tree.parts.2.2 := by
    cases h with
    | flat eq => exact ⟨fun _ => 0,fun t x y => eq t x y,.flat (by simp),.flat (by simp)⟩
    | fork _ eq left right => exact ⟨_,eq,left,right⟩
  exact .fork width (fun t x y => by simp [eq t x y,Nat.add_assoc,parts])
    (left.add w n) (right.add w n)
termination_by z-a
decreasing_by all_goals omega

end LoadTree

/-- Persistent range additions and peak queries on ticks before `stop`. -/
structure LoadIndex where
  stop : Nat
  private tree : LoadTree

namespace LoadIndex

def empty (stop : Nat) : LoadIndex := ⟨stop,.flat 0⟩

variable (idx : LoadIndex)

/-- Both reservations and queries are clipped to the index horizon. -/
def add (w : Window) (amount : Nat) : LoadIndex :=
  if amount = 0 then idx else ⟨idx.stop,idx.tree.add w amount 0 idx.stop⟩

@[simp] theorem add_stop (w : Window) (amount : Nat) :
    (idx.add w amount).stop = idx.stop := by simp [add]; split <;> rfl

def peakDuring (w : Window) :=
  if idx.stop = 0 then 0 else idx.tree.query w 0 idx.stop 0

/-- Earliest tick and actual load strictly above the limit within the
indexed part of the window. A zero horizon has no indexed ticks. -/
def firstExcess (w : Window) (limit : Nat) : Option (Nat × Nat) :=
  if idx.stop = 0 then none else idx.tree.first w limit 0 idx.stop 0

def Represents (f : Nat → Nat) : Prop := LoadTree.Tracks 0 idx.stop f idx.tree

theorem empty_represents (stop : Nat) : (empty stop).Represents (fun _ => 0) :=
  .flat (by simp)

variable {idx} {f : Nat → Nat}

theorem Represents.congr {g : Nat → Nat} (rep : idx.Represents f)
    (eq : ∀ t < idx.stop, f t = g t) : idx.Represents g := by
  cases idx with
  | mk stop tree =>
    cases rep with
    | flat h => exact .flat fun t x y => (eq t y).symm.trans (h t x y)
    | fork width h l r => exact .fork width (fun t x y => (eq t y).symm.trans (h t x y)) l r

theorem Represents.add (rep : idx.Represents f) (w : Window) (amount : Nat) :
    (idx.add w amount).Represents (fun t => f t + if w.active t then amount else 0) := by
  unfold LoadIndex.add
  split
  · subst amount; simpa using rep
  · exact LoadTree.Tracks.add rep w amount

theorem Represents.peakDuring_iff (rep : idx.Represents f) (w : Window) (k : Nat) :
    idx.peakDuring w ≤ k ↔ ∀ t < idx.stop, w.active t → f t ≤ k := by
  unfold peakDuring
  split
  · rename_i zero; simp [zero]
  · simpa using LoadTree.Tracks.query_iff rep (by omega) w 0 k

theorem Represents.firstExcess_spec (rep : idx.Represents f) (w : Window) (limit : Nat) :
    match idx.firstExcess w limit with
    | none => ∀ t < idx.stop, w.active t → f t ≤ limit
    | some (t,v) => t < idx.stop ∧ w.active t ∧ v = f t ∧ limit < v ∧
        ∀ u < t, w.active u → f u ≤ limit := by
  unfold firstExcess
  by_cases zero : idx.stop = 0
  · simp [zero]
  rw [ite_eq_right zero]
  have spec := LoadTree.Tracks.first_spec rep (by omega) w limit 0
  cases h : idx.tree.first w limit 0 idx.stop 0 with
  | none => rw [h] at spec; simpa using spec
  | some pair =>
    obtain ⟨t,v⟩ := pair
    rw [h] at spec
    simpa using spec

theorem Represents.firstExcess_none (rep : idx.Represents f) (w : Window) (limit : Nat) :
    idx.firstExcess w limit = none ↔ idx.peakDuring w ≤ limit := by
  rw [rep.peakDuring_iff]
  have spec := rep.firstExcess_spec w limit
  cases h : idx.firstExcess w limit with
  | none => rw [h] at spec; exact iff_of_true rfl spec
  | some p =>
    obtain ⟨t,v⟩ := p
    rw [h] at spec
    obtain ⟨lt,live,rfl,high,_⟩ := spec
    exact iff_of_false (by simp) (fun ok => Nat.not_le.mpr high (ok t lt live))

/-- Earliest peak tick and load in the indexed part of the window.
A silent interval returns its start and zero. An empty intersection returns none. -/
def peakPointDuring? (idx : LoadIndex) (w : Window) : Option (Nat × Nat) :=
  if idx.stop ≤ w.start then none else
  let peak := idx.peakDuring w
  if peak = 0 then some (w.start,0) else idx.firstExcess w (peak-1)

theorem Represents.peakPointDuring_spec (rep : idx.Represents f) (w : Window) :
    match idx.peakPointDuring? w with
    | none => idx.stop ≤ w.start
    | some (t,v) => t < idx.stop ∧ w.active t ∧ v = f t ∧ v = idx.peakDuring w ∧
        ∀ u < t, w.active u → f u < v := by
  have bound := (rep.peakDuring_iff w _).mp (Nat.le_refl _)
  by_cases inside : idx.stop ≤ w.start
  · simp [peakPointDuring?,inside]
  · by_cases zero : idx.peakDuring w = 0
    · simp only [peakPointDuring?,ite_eq_right inside,zero,ite_true]
      have active : w.active w.start := by simp [Window.active,w.ordered]
      have le := bound w.start (by omega) active
      refine ⟨by omega,active,by omega,trivial,?_⟩
      intro t lt on
      have := of_decide_eq_true (Bool.and_eq_true_iff.mp on).1
      omega
    · simp only [peakPointDuring?,ite_eq_right inside,ite_eq_right zero]
      have spec := rep.firstExcess_spec w (idx.peakDuring w - 1)
      cases h : idx.firstExcess w (idx.peakDuring w - 1) with
      | none =>
        rw [h] at spec
        have := (rep.peakDuring_iff w _).mpr spec
        omega
      | some p =>
        obtain ⟨t,v⟩ := p
        rw [h] at spec
        obtain ⟨lt,on,rfl,high,prior⟩ := spec
        have := bound t lt on
        refine ⟨lt,on,rfl,show f t = idx.peakDuring w by omega,?_⟩
        intro u earlier live
        have := prior u earlier live
        omega

/-- Earliest peak in the indexed part of the window. Return none only if
the window starts outside the index. A zero load still has a first tick. -/
def peakTimeDuring? (idx : LoadIndex) (w : Window) : Option Nat :=
  (idx.peakPointDuring? w).map Prod.fst

theorem Represents.peakTimeDuring_spec (rep : idx.Represents f) (w : Window) :
    match idx.peakTimeDuring? w with
    | none => idx.stop ≤ w.start
    | some t => t < idx.stop ∧ w.active t ∧ f t = idx.peakDuring w ∧
        ∀ u < t, w.active u → f u < idx.peakDuring w := by
  have spec := rep.peakPointDuring_spec w
  unfold peakTimeDuring?
  cases h : idx.peakPointDuring? w with
  | none => rw [h] at spec; exact spec
  | some p =>
    obtain ⟨t,v⟩ := p
    rw [h] at spec
    obtain ⟨inside,live,rfl,eq,earlier⟩ := spec
    exact ⟨inside,live,eq,eq ▸ earlier⟩

end LoadIndex
end Gamelib
