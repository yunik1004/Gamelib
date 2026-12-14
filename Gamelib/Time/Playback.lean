import Gamelib.Time.Capacity
import Gamelib.Time.Schedule
import Std.Data.HashMap

namespace Gamelib.Booking

/-- A single resource plays each selected booking for its entire window. -/
structure Schedule (I T : Type) where
  entries : List (Booking I T) := []
  score : Int := 0

variable {I T : Type} (value : Booking I T → Int)

def total (xs : List (Booking I T)) := (xs.map value).sum

def Compatible (a b : Booking I T) : Prop := a.slot.overlap b.slot = false

private def After (t : Nat) (b : Booking I T) : Bool := t ≤ b.slot.start

private def Valid (xs : List (Booking I T)) (p : Schedule I T) : Prop :=
  p.entries.Sublist xs ∧ p.entries.Pairwise (fun a b => a.slot.stop ≤ b.slot.start) ∧
  p.score = total value p.entries ∧
  ∀ ys, ys.Sublist xs → ys.Pairwise Compatible → total value ys ≤ p.score

private def choose (b : Booking I T) (skip later : Schedule I T) : Schedule I T :=
  let gain := value b + later.score
  if skip.score < gain then ⟨b :: later.entries,gain⟩ else skip

private theorem choose_valid {b : Booking I T} {xs : List (Booking I T)}
    {skip later : Schedule I T} (first : ∀ x ∈ xs, b.slot.start ≤ x.slot.start)
    (s : Valid value xs skip)
    (l : Valid value (xs.filter (After b.slot.stop)) later) :
    Valid value (b :: xs) (choose value b skip later) := by
  obtain ⟨sSub,sOrder,sScore,sBest⟩ := s
  obtain ⟨lSub,lOrder,lScore,lBest⟩ := l
  have earlier : ∀ x ∈ later.entries, b.slot.stop ≤ x.slot.start := by
    intro x mem
    exact of_decide_eq_true (List.mem_filter.mp (lSub.subset mem)).2
  have bound (ys : List (Booking I T)) (sub : ys.Sublist (b :: xs))
      (ok : ys.Pairwise Compatible) :
      total value ys ≤ max skip.score (value b + later.score) := by
    rcases List.sublist_cons_iff.mp sub with m|⟨rest,rfl,m⟩
    · have := sBest _ m ok
      omega
    obtain ⟨avoid,ordered⟩ := List.pairwise_cons.mp ok
    have fits : rest.filter (After b.slot.stop) = rest := by
      apply List.filter_eq_self.mpr
      intro x mem
      have := first x (m.subset mem)
      have lt := x.slot.ordered
      have no := avoid x mem
      simp [Compatible,Window.overlap] at no
      exact decide_eq_true (by omega)
    have subset := m.filter (After b.slot.stop)
    rw [fits] at subset
    have best := lBest rest subset ordered
    rw [show total value (b :: rest) = value b + total value rest by simp [total]]
    omega
  unfold choose
  dsimp only
  split
  · refine ⟨(lSub.trans List.filter_sublist).cons_cons b,
      List.pairwise_cons.mpr ⟨earlier,lOrder⟩,by simp [total,lScore],?_⟩
    intro ys m ok
    have := bound ys m ok
    simp only
    omega
  · refine ⟨sSub.cons b,sOrder,sScore,?_⟩
    intro ys m ok
    have := bound ys m ok
    omega

private inductive Event (I T : Type) where
  | save (tick : Nat)
  | play (item : Booking I T)

-- A reverse scan handles starts before saving the suffix at the same tick.
private def rank : Event I T → Nat
  | .save t => 2*t
  | .play b => 2*b.slot.start + 1

private def item : Event I T → Option (Booking I T)
  | .save _ => none
  | .play b => some b

private structure Table (I T : Type) where
  best : Schedule I T := {}
  cache : Std.HashMap Nat (Schedule I T) := ∅

private def update (e : Event I T) (s : Table I T) : Table I T :=
  match e with
  | .save t => {s with cache := s.cache.insert t s.best}
  | .play b => {s with best := choose value b s.best (s.cache.getD b.slot.stop {})}

private def Correct (es : List (Event I T)) (s : Table I T) : Prop :=
  Valid value (es.filterMap item) s.best ∧
  ∀ t, Event.save t ∈ es →
    Valid value ((es.filterMap item).filter (After t)) (s.cache.getD t {})

private theorem scan_correct (es : List (Event I T))
    (sorted : es.Pairwise (fun a b => rank a ≤ rank b))
    (covered : ∀ b, Event.play b ∈ es → Event.save b.slot.stop ∈ es) :
    Correct value es (es.foldr (update value) {}) := by
  induction es with
  | nil =>
    simp [Correct,Valid,total]
  | cons e es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    have rest : ∀ b, Event.play b ∈ es → Event.save b.slot.stop ∈ es := by
      intro b mem
      rcases List.mem_cons.mp (covered b (by simp [mem])) with rfl|m
      · have := head _ mem
        have lt := b.slot.ordered
        simp [rank] at this
        omega
      · exact m
    obtain ⟨best,cache⟩ := ih tail rest
    have lower : ∀ b ∈ es.filterMap item, rank e ≤ 2*b.slot.start+1 := by
      intro b mem
      obtain ⟨event,m,eq⟩ := List.mem_filterMap.mp mem
      cases event with
      | save => simp [item] at eq
      | play x => simp [item] at eq; subst x; exact head _ m
    rw [List.foldr_cons]
    cases e with
    | save u =>
      simp only [Correct,List.filterMap_cons,item,update,Std.HashMap.getD_insert]
      refine ⟨best,?_⟩
      intro t mem
      by_cases eq : u = t
      · subst t
        have all : (es.filterMap item).filter (After u) = es.filterMap item := by
          apply List.filter_eq_self.mpr
          intro b m
          have := lower b m
          simp [rank] at this
          exact decide_eq_true (by omega)
        simp [all,best]
      · simpa [eq] using cache t (by simpa [Ne.symm eq] using mem)
    | play b =>
      have saved : Event.save b.slot.stop ∈ es := by
        simpa using covered b (by simp)
      simp only [Correct,List.filterMap_cons,item,update]
      refine ⟨choose_valid value ?_ best (cache _ saved),?_⟩
      · intro x m
        have := lower x m
        simp [rank] at this
        omega
      · intro t mem
        have m : Event.save t ∈ es := by simpa using mem
        have r := head _ m
        simp [rank] at r
        have no : After t b = false := decide_eq_false (by omega)
        simpa [no] using cache t m

private def events (xs : List (Booking I T)) :=
  (xs.flatMap fun b => [Event.play b,.save b.slot.stop]).mergeSort fun a b => rank a ≤ rank b

private theorem event_perm (xs : List (Booking I T)) :
    ((events xs).filterMap item).Perm xs := by
  unfold events
  have h := (List.mergeSort_perm (xs.flatMap fun b => [Event.play b,.save b.slot.stop])
    (fun a b => decide (rank a ≤ rank b))).filterMap item
  simpa [List.filterMap_flatMap,List.filterMap_cons,item] using h

private theorem perm_score {xs ys : List (Booking I T)} (h : xs.Perm ys) :
    total value xs = total value ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [total] at *; omega
  | swap => simp [total]; omega
  | trans _ _ ih jh => exact ih.trans jh

variable [DecidableEq I] (owner : I) (bookings : List (Booking I T))

/-- Maximize the total value of uninterrupted bookings on one resource.
On equal totals, skip the current candidate in the reverse scan. -/
def schedule : Schedule I T :=
  ((events (bookings.filter (·.owner == owner))).foldr (update value) {}).best

/-- The result uses available occurrences, in chronological order. Its score
bounds every compatible subset, regardless of input order. -/
def Optimal (p : Schedule I T) : Prop :=
  let pool := bookings.filter (·.owner == owner)
  (∃ xs : List (Booking I T), xs.Sublist pool ∧ xs.Perm p.entries) ∧
  p.entries.Pairwise (fun a b => a.slot.stop ≤ b.slot.start) ∧
  p.score = total value p.entries ∧
  ∀ ys, ys.Sublist pool → ys.Pairwise Compatible → total value ys ≤ p.score

theorem schedule_optimal : Optimal value owner bookings (schedule value owner bookings) := by
  let pool := bookings.filter (·.owner == owner)
  have sorted : (events pool).Pairwise (fun a b => rank a ≤ rank b) := by
    exact (List.pairwise_mergeSort (le := fun a b : Event I T => rank a ≤ rank b)
      (by simp; intros; omega) (by simp; intros; omega) _).imp (by simp)
  have covered : ∀ b, Event.play b ∈ events pool → Event.save b.slot.stop ∈ events pool := by
    intro b mem
    simp [events] at mem ⊢
    exact ⟨b,mem,rfl⟩
  obtain ⟨⟨sub,order,score,best⟩,_⟩ := scan_correct value _ sorted covered
  have perm := event_perm pool
  obtain ⟨xs,eq,inc⟩ := List.exists_perm_sublist sub perm
  refine ⟨⟨xs,inc,eq⟩,order,score,?_⟩
  intro ys m ok
  obtain ⟨zs,perm',sub'⟩ := List.exists_perm_sublist m perm.symm
  have symm : ∀ {a b : Booking I T}, Compatible a b → Compatible b a := by
    simp [Compatible,Window.overlap]
    intros
    omega
  rw [← perm_score value perm']
  exact best zs sub' ((perm'.pairwise_iff symm).mpr ok)

theorem schedule_compatible : (schedule value owner bookings).entries.Pairwise Compatible := by
  apply (schedule_optimal value owner bookings).2.1.imp
  intro a b h
  simp [Compatible,Window.overlap,Nat.not_lt.mpr h]

theorem schedule_single (t : Nat) :
    (Capacity.activeAt owner (schedule value owner bookings).entries t).length ≤ 1 := by
  unfold Capacity.activeAt
  rw [List.length_map]
  have ok := schedule_compatible value owner bookings
  generalize (schedule value owner bookings).entries = xs at ok ⊢
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨avoid,tail⟩ := List.pairwise_cons.mp ok
    rw [List.filter_cons]
    split
    · rename_i active
      have empty : (xs.filter fun b => b.owner == owner && b.slot.active t) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y mem hit
        simp only [Bool.and_eq_true] at active hit
        have both := (Window.shared x.slot y.slot).mpr
          ⟨t,active.2,hit.2⟩
        exact Bool.noConfusion ((avoid y mem).symm.trans both)
      simp [empty]
    · exact ih tail

end Gamelib.Booking
