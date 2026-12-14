import Gamelib.Verification.Stream

namespace Gamelib
variable {S : Type}

/-- Equal suffixes agree on every LTL formula. -/
theorem LTL.suffix_iff {x y : Nat → S} (p : LTL S) {i j : Nat}
    (h : ∀ d, x (i+d) = y (j+d)) : p.Holds x i ↔ p.Holds y j := by
  induction p generalizing i j with
  | atom f => simp [Holds,show x i = y j from h 0]
  | neg p ih => exact not_congr (ih h)
  | both p q a b => exact and_congr (a h) (b h)
  | next p ih =>
    exact ih (i := i+1) (j := j+1) fun d => by simpa [Nat.add_assoc] using h (1+d)
  | untilOp p q a b =>
    have hp (d : Nat) := a (i := i+d) (j := j+d) (fun k => by
      simpa [Nat.add_assoc] using h (d+k))
    have hq (d : Nat) := b (i := i+d) (j := j+d) (fun k => by
      simpa [Nat.add_assoc] using h (d+k))
    simp only [Holds]
    constructor
    · rintro ⟨u,le,g,s⟩
      obtain ⟨d,rfl⟩ := Nat.le.dest le
      refine ⟨j+d,by omega,(hq d).mp g,fun k hk lt => ?_⟩
      obtain ⟨e,rfl⟩ := Nat.le.dest hk
      exact (hp e).mp (s _ (by omega) (by omega))
    · rintro ⟨u,le,g,s⟩
      obtain ⟨d,rfl⟩ := Nat.le.dest le
      refine ⟨i+d,by omega,(hq d).mpr g,fun k hk lt => ?_⟩
      obtain ⟨e,rfl⟩ := Nat.le.dest hk
      exact (hp e).mpr (s _ (by omega) (by omega))

namespace Lasso
variable (l : Lasso S)

theorem position_lt (i : Nat) : l.position i < l.stem.length + l.loop.length := by
  have pos : 0 < l.loop.length := by simp [loop]
  have := Nat.mod_lt (i-l.stem.length) pos
  simp only [position_eq]
  split <;> omega

theorem position_add (i d : Nat) : l.position (l.position i + d) = l.position (i+d) := by
  by_cases h : i < l.stem.length
  · rw [show l.position i = i by simp [position_eq,h]]
  have e : i+d-l.stem.length = i-l.stem.length+d := by omega
  simp [position_eq,h,show ¬ i+d < l.stem.length by omega,Nat.add_assoc,e] <;> omega

theorem read_position (i : Nat) :
    l.positions[l.position i]?.getD l.first = l.read i := by
  by_cases h : i < l.stem.length
  · simp [positions,position_eq,read,h,List.getElem?_append_left h]
  · simp [positions,position_eq,read,h,List.getElem?_append_right]

theorem holds_position (p : LTL S) (i : Nat) :
    p.Holds l.read (l.position i) ↔ p.Holds l.read i := by
  apply p.suffix_iff
  intro d
  rw [← l.read_position (l.position i+d),l.position_add,l.read_position]

private def Before (p q : Nat → Bool) (n i : Nat) :=
  ∃ j ≥ i, j < n ∧ q j = true ∧ ∀ k, i ≤ k → k < j → p k = true

private theorem before_step {p q : Nat → Bool} {i n : Nat} (lt : i < n) :
    Before p q n i ↔ q i = true ∨ (p i = true ∧ Before p q n (i+1)) := by
  constructor
  · rintro ⟨j,h,b,g,s⟩
    by_cases e : j = i
    · exact .inl (e ▸ g)
    exact .inr ⟨s i (by omega) (by omega),j,by omega,b,g,fun k a c => s k (by omega) c⟩
  · rintro (g | ⟨a,j,h,b,g,s⟩)
    · exact ⟨i,by omega,lt,g,by intros; omega⟩
    · refine ⟨j,by omega,b,g,fun k hk lk => ?_⟩
      by_cases e : k = i
      · exact e.symm ▸ a
      exact s k (by omega) lk

private theorem fill_spec (p q : Nat → Bool) (n k : Nat) (a : Array Bool)
    (le : k ≤ n) (size : a.size = n-k+1)
    (inv : ∀ i, k ≤ i → i ≤ n → (a[n-i]?.getD false = true ↔ Before p q n i)) :
    ∀ i ≤ n, (fillUntil p q k a)[n-i]?.getD false = true ↔ Before p q n i := by
  induction k generalizing a with
  | zero => exact fun i hi => inv i (Nat.zero_le _) hi
  | succ k ih =>
    rw [fillUntil]
    apply ih _ (by omega) (by simp; omega)
    intro i lo hi
    rw [Array.getElem?_push]
    by_cases e : i = k
    · subst i
      rw [ite_eq_left (by omega),before_step (by omega),Array.back?_eq_getElem?,
        show a.size-1 = n-(k+1) by omega]
      simp only [Option.getD_some,Bool.or_eq_true,Bool.and_eq_true,inv _ (by omega) le]
    · rw [ite_eq_right (by omega)]
      exact inv i (by omega) hi

private theorem shorten (q : LTL S) (i j : Nat) (bound : i < l.stem.length + l.loop.length)
    (le : i ≤ j) (goal : q.Holds l.read j) :
    ∃ t ≥ i, t ≤ j ∧ t < l.stem.length + 2*l.loop.length ∧ q.Holds l.read t := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j < l.stem.length + 2*l.loop.length
    · exact ⟨j,le,by omega,h,goal⟩
    have pos : 0 < l.loop.length := by simp [loop]
    have earlier : q.Holds l.read (j-l.loop.length) := by
      apply (q.suffix_iff (i := j-l.loop.length) (j := j) _).mpr goal
      intro d
      exact (l.periodic (j-l.loop.length+d) (by omega) |>.symm.trans
        (congrArg l.read (by omega : j-l.loop.length+d+l.loop.length = j+d)))
    obtain ⟨t,a,b,c,g⟩ := ih _ (by omega) (by omega) earlier
    exact ⟨t,a,by omega,c,g⟩

theorem evaluate_iff (p : LTL S) (i : Nat) :
    l.evaluate p i = true ↔ p.Holds l.read i := by
  induction p generalizing i with
  | atom f => simp [evaluate_atom,read_position,LTL.Holds]
  | neg p ih =>
    change (!l.evaluate p i) = true ↔ ¬ p.Holds l.read i
    simp [← ih]
  | both p q a b => exact Bool.and_eq_true_iff.trans (and_congr (a i) (b i))
  | next p ih => exact ih (i+1)
  | untilOp p q a b =>
    let n := l.stem.length + 2*l.loop.length
    have bound := l.position_lt i
    have spec := fill_spec (l.evaluate p) (l.evaluate q) n n #[false] (by omega)
      (by simp) (by
        intro j lo hi
        have e : j = n := by omega
        subst j
        simp [Before]
        intros
        omega) (l.position i) (by unfold n; omega)
    rw [← l.holds_position (p.untilOp q) i]
    apply spec.trans
    simp only [Before,a,b,LTL.Holds]
    constructor
    · rintro ⟨j,le,_,g,s⟩
      exact ⟨j,le,g,s⟩
    · rintro ⟨j,le,g,s⟩
      obtain ⟨t,lo,hi,lt,goal⟩ := l.shorten q _ j bound le g
      exact ⟨t,lo,lt,goal,fun k x y => s k x (by omega)⟩

theorem holds_iff (p : LTL S) : l.holds p = true ↔ p.Holds l.read 0 :=
  l.evaluate_iff p 0

private theorem next_position (i : Nat) :
    (if l.position i + 1 < l.positions.size then l.position i + 1 else l.stem.length)
      = l.position (i+1) := by
  rw [← l.position_add i 1]
  have bound := l.position_lt i
  have sz : l.positions.size = l.stem.length+l.loop.length := by simp [positions]
  generalize l.position i = k at *
  simp only [position_eq]
  split
  · split
    · rfl
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  · rw [show k+1 = l.stem.length+l.loop.length by omega]
    simp <;> omega

theorem run_of_follows [DecidableEq S] {m : Model S} (h : l.follows m = true) :
    m.Run (l.read 0) l.read := by
  refine ⟨rfl,fun i => ?_⟩
  have edges := (Bool.and_eq_true_iff.mp h).2
  have mem : l.position i ∈ List.range l.positions.size := by
    simpa [positions] using l.position_lt i
  have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp edges _ mem)).2
  have step := List.all_eq_true.mp ok _ (List.mem_singleton_self _)
  simp only [List.contains_iff_mem] at step
  rw [← l.read_position i,← l.read_position (i+1),← l.next_position]
  exact step

theorem read_mem_loop (i : Nat) (h : l.stem.length ≤ i) : l.read i ∈ l.loop := by
  have pos : 0 < l.loop.length := by simp [loop]
  have lt := Nat.mod_lt (i-l.stem.length) pos
  simp [read,Nat.not_lt.mpr h,List.getElem?_eq_getElem lt]

theorem loop_recurs {s : S} (h : s ∈ l.loop) (i : Nat) :
    ∃ j ≥ i, l.read j = s := by
  suffices ∃ j ≥ i, l.stem.length ≤ j ∧ l.read j = s by
    obtain ⟨j,ge,_,eq⟩ := this
    exact ⟨j,ge,eq⟩
  induction i with
  | zero =>
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp h
    exact ⟨l.stem.length+k,by omega,by omega,by
      simp [read,Nat.mod_eq_of_lt hk,List.getElem?_eq_getElem hk,e] <;> omega⟩
  | succ i ih =>
    obtain ⟨j,ge,b,eq⟩ := ih
    have pos : 0 < l.loop.length := by simp [loop]
    exact ⟨j+l.loop.length,by omega,by omega,(l.periodic j b).trans eq⟩

theorem infinitely_often_iff (f : S → Bool) (i : Nat) :
    (LTL.atom f).eventually.always.Holds l.read i ↔ l.loop.any f = true := by
  simp only [LTL.always_iff,LTL.eventually_iff,LTL.Holds,List.any_eq_true]
  constructor
  · intro h
    obtain ⟨k,b,hk⟩ := h (i+l.stem.length) (by omega)
    exact ⟨_,l.read_mem_loop k (by omega),hk⟩
  · rintro ⟨s,hs,ok⟩ j _
    obtain ⟨k,b,e⟩ := l.loop_recurs hs j
    exact ⟨k,b,by rwa [e]⟩

theorem eventually_always_iff (f : S → Bool) (i : Nat) :
    (LTL.atom f).always.eventually.Holds l.read i ↔ l.loop.all f = true := by
  simp only [LTL.eventually_iff,LTL.always_iff,LTL.Holds,List.all_eq_true]
  constructor
  · rintro ⟨j,_,h⟩ s hs
    obtain ⟨k,b,e⟩ := l.loop_recurs hs j
    exact e ▸ h k b
  · exact fun h => ⟨i+l.stem.length,by omega,fun k b => h _ (l.read_mem_loop k (by omega))⟩

end Lasso
end Gamelib
