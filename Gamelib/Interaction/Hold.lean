import Gamelib.Interaction.Consumption

namespace Gamelib

/-- The first hold fires after a positive delay. No period means one hold per press. -/
structure Hold where
  delay : Nat
  period : Option {n : Nat // 0 < n} := none
  positive : 0 < delay := by decide
  deriving Repr, DecidableEq

namespace Hold

inductive Gesture where
  | tap | hold | again
  deriving Repr, DecidableEq

inductive Input (K : Type) where
  | key (change : KeyChange K)
  | tick
  | cancel
  deriving Repr, DecidableEq

structure State (K : Type) where
  now : Nat := 0
  held : List (K × Nat) := []
  deriving Repr, DecidableEq

variable (rule : Hold)

/-- Number of scheduled hold and repeat events up to and including the given tick. -/
def count (start t : Nat) :=
  if start + rule.delay ≤ t then
    match rule.period with
    | none => 1
    | some p => 1 + (t - (start + rule.delay)) / p.val
  else 0

theorem count_mono (start : Nat) {a b : Nat} (le : a ≤ b) :
    rule.count start a ≤ rule.count start b := by
  unfold count
  split
  · rename_i h
    rw [ite_eq_left (Nat.le_trans h le)]
    cases rule.period with
    | none => exact Nat.le_refl _
    | some p => exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.sub_le_sub_right le _)) _
  · exact Nat.zero_le _

theorem count_eq_zero (start t : Nat) :
    rule.count start t = 0 ↔ t < start + rule.delay := by
  unfold count
  split <;> cases rule.period <;> simp <;> omega

/-- Index zero denotes the hold. Later indices require a repeat period. -/
def deadline (start i : Nat) :=
  start + rule.delay + i * (rule.period.map Subtype.val).getD 0

theorem lt_count (start i t : Nat) :
    i < rule.count start t ↔
      (i = 0 ∨ rule.period.isSome) ∧ rule.deadline start i ≤ t := by
  unfold count deadline
  cases rule.period with
  | none => simp; split <;> omega
  | some p =>
    simp only [Option.isSome_some,or_true,true_and,Option.map_some,Option.getD_some]
    split
    · rw [Nat.add_comm 1,Nat.lt_succ_iff,Nat.le_div_iff_mul_le p.property]
      omega
    · omega

/-- Emit only the events in (fromTick, toTick]. Work is proportional to the
number of newly due events, independent of the duration already processed. -/
def between (start fromTick toTick : Nat) : Timeline Nat Gesture :=
  let first := rule.count start fromTick
  (List.range' first (rule.count start toTick - first)).map fun i =>
    ⟨rule.deadline start i,if i = 0 then .hold else .again⟩

theorem between_append (start : Nat) {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    rule.between start a b ++ rule.between start b c = rule.between start a c := by
  have hab := rule.count_mono start ab
  have hbc := rule.count_mono start bc
  unfold between
  dsimp only
  rw [← List.map_append]
  congr 1
  have eq := List.range'_append_1 (s := rule.count start a)
    (m := rule.count start b - rule.count start a) (n := rule.count start c - rule.count start b)
  rw [Nat.add_sub_of_le hab,show rule.count start b - rule.count start a +
    (rule.count start c - rule.count start b) = rule.count start c - rule.count start a by omega] at eq
  exact eq

theorem mem_between {start a b : Nat} {event : Timed Nat Gesture} :
    event ∈ rule.between start a b ↔ ∃ i, (i = 0 ∨ rule.period.isSome) ∧
      a < rule.deadline start i ∧ rule.deadline start i ≤ b ∧
      event = ⟨rule.deadline start i,if i = 0 then .hold else .again⟩ := by
  simp only [between,List.mem_map,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨i,⟨j,lt,rfl⟩,rfl⟩
    obtain ⟨valid,last⟩ := (rule.lt_count start (rule.count start a + j) b).mp (by omega)
    refine ⟨_,valid,?_,last,rfl⟩
    exact Nat.lt_of_not_ge fun h => by
      have := (rule.lt_count start _ a).mpr ⟨valid,h⟩
      omega
  · rintro ⟨i,valid,first,last,rfl⟩
    have lt := (rule.lt_count start i b).mpr ⟨valid,last⟩
    have ge : rule.count start a ≤ i := Nat.le_of_not_gt fun h =>
      Nat.not_le_of_gt first ((rule.lt_count start i a).mp h).2
    exact ⟨i,⟨i-rule.count start a,by omega,by omega⟩,rfl⟩

variable {K : Type} (config : K → Hold)

def scheduled (key : K) (start a b : Nat) :=
  ((config key).between start a b).map fun e =>
    (⟨e.atTime,key,e.event⟩ : Timed Nat (K × Gesture))

private def earlier (x y : Timed Nat (K × Gesture)) := decide (x.atTime ≤ y.atTime)

/-- Merge simultaneous keys in press order, including all repeats since the last tick. -/
def due (a b : Nat) : List (K × Nat) → Timeline Nat (K × Gesture)
  | [] => []
  | (key,start) :: rest => (scheduled config key start a b).merge (due a b rest) earlier

private theorem scheduled_bounds {key : K} {start a b : Nat} {e : Timed Nat (K × Gesture)}
    (m : e ∈ scheduled config key start a b) : a < e.atTime ∧ e.atTime ≤ b := by
  obtain ⟨event,hit,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,_,lo,hi,rfl⟩ := (mem_between _).mp hit
  exact ⟨lo,hi⟩

theorem due_bounds {held : List (K × Nat)} {a b : Nat} {e : Timed Nat (K × Gesture)}
    (m : e ∈ due config a b held) : a < e.atTime ∧ e.atTime ≤ b := by
  induction held with
  | nil => simp [due] at m
  | cons x xs ih =>
    rw [due,List.mem_merge] at m
    exact m.elim (scheduled_bounds config) ih

theorem due_ordered (a b : Nat) (held : List (K × Nat)) :
    (due config a b held).Pairwise (fun x y => x.atTime ≤ y.atTime) := by
  suffices (due config a b held).Pairwise (fun x y => earlier x y = true) by
    simpa [earlier] using this
  induction held with
  | nil => simp [due]
  | cons x xs ih =>
    obtain ⟨key,start⟩ := x
    rw [due]
    refine List.pairwise_merge ?_ ?_ _ _ ?_ ih
    · simp only [earlier,decide_eq_true_eq]
      exact fun _ _ _ => Nat.le_trans
    · simp only [earlier,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => Nat.le_total _ _
    · simp only [scheduled,between,List.pairwise_map,earlier,decide_eq_true_eq,deadline]
      exact (List.pairwise_le_range' 1).imp fun h =>
        Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

private theorem merge_cut {t : Nat} {xs ys us vs : Timeline Nat (K × Gesture)}
    (left : ∀ x ∈ xs, x.atTime ≤ t) (right : ∀ y ∈ ys, y.atTime ≤ t)
    (later : ∀ u ∈ us, t < u.atTime) (after : ∀ v ∈ vs, t < v.atTime) :
    (xs ++ us).merge (ys ++ vs) earlier = xs.merge ys earlier ++ us.merge vs earlier := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp
    | cons y ys ih =>
      obtain ⟨hy,rest⟩ := List.forall_mem_cons.mp right
      cases us with
      | nil => simp
      | cons u us =>
        have no : ¬ earlier u y := by
          have := later u (by simp)
          simp only [earlier,decide_eq_true_eq]
          omega
        simp only [List.nil_append,List.cons_append,List.nil_merge,List.cons_merge_cons_neg _ _ _ no]
        simpa using congrArg (List.cons y) (ih rest)
  | cons x xs ih =>
    obtain ⟨hx,rest⟩ := List.forall_mem_cons.mp left
    induction ys with
    | nil =>
      cases vs with
      | nil => simp
      | cons v vs =>
        have yes : earlier x v := decide_eq_true (Nat.le_trans hx (Nat.le_of_lt (after v (by simp))))
        simpa [yes] using congrArg (List.cons x) (ih rest right)
    | cons y ys next =>
      rw [List.cons_append,List.cons_append,List.cons_merge_cons,List.cons_merge_cons]
      split
      · exact congrArg (List.cons x) (ih rest right)
      · exact congrArg (List.cons y) (next (List.forall_mem_cons.mp right).2)

theorem due_append (held : List (K × Nat)) {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    due config a b held ++ due config b c held = due config a c held := by
  induction held with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨key,start⟩ := x
    simp only [due]
    have eq : scheduled config key start a c =
        scheduled config key start a b ++ scheduled config key start b c := by
      simp only [scheduled,← between_append _ _ ab bc,List.map_append]
    rw [eq,← ih]
    exact (merge_cut (t := b) (fun _ m => (scheduled_bounds config m).2)
      (fun _ m => (due_bounds config m).2) (fun _ m => (scheduled_bounds config m).1)
      (fun _ m => (due_bounds config m).1)).symm

variable [DecidableEq K]

/-- A release strictly before the hold deadline produces a tap. Duplicate
downs preserve the original start and unmatched releases have no effect. -/
private def change (held : List (K × Nat)) (t : Nat) (key : K) (down : Bool) :
    Change (State K) (Timed Nat (K × Gesture)) :=
  match held.find? (fun p => p.1 == key) with
  | none => ⟨⟨t,if down then held ++ [(key,t)] else held⟩,[]⟩
  | some (_,start) =>
    if down then ⟨⟨t,held⟩,[]⟩
    else ⟨⟨t,held.filter fun p => p.1 != key⟩,
      if t < start + (config key).delay then [⟨t,key,.tap⟩] else []⟩

/-- Process nondecreasing timestamps. Flush scheduled gestures before a key
change. Cancel clears all held keys and discards unprocessed gestures. -/
def system : System (State K) (Timed Nat (Input K)) (Timed Nat (K × Gesture)) where
  initial := {}
  step s input :=
    let t := input.atTime
    if t < s.now then none else
    match input.event with
    | .cancel => some ⟨⟨t,[]⟩,[]⟩
    | .tick => some ⟨⟨t,s.held⟩,due config s.now t s.held⟩
    | .key e =>
      let out := change config s.held t e.key e.down
      some ⟨out.state,due config s.now t s.held ++ out.signals⟩

theorem step_isSome (s : State K) (input : Timed Nat (Input K)) :
    ((system config).step s input).isSome ↔ s.now ≤ input.atTime := by
  cases input with
  | mk t e => cases e <;> simp [system] <;> split <;> simp_all

theorem ticks (held : List (K × Nat)) {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    (system config).runFrom ⟨a,held⟩ [⟨b,.tick⟩,⟨c,.tick⟩] =
      (system config).runFrom ⟨a,held⟩ [⟨c,.tick⟩] := by
  simp [System.runFrom,system,Nat.not_lt_of_ge ab,Nat.not_lt_of_ge bc,
    Nat.not_lt_of_ge (Nat.le_trans ab bc),due_append config held ab bc]

theorem release (key : K) {start t : Nat} (le : start ≤ t) :
    (system config).replay [⟨start,.key ⟨key,true⟩⟩,⟨t,.key ⟨key,false⟩⟩] =
      some ⟨⟨t,[]⟩, if t < start + (config key).delay then [⟨t,key,.tap⟩] else
        scheduled config key start start t⟩ := by
  by_cases short : t < start + (config key).delay
  · have zero := ((config key).count_eq_zero start t).mpr short
    simp [System.replay,System.runFrom,system,change,due,scheduled,between,zero,short,
      Nat.not_lt_of_ge le]
  · simp [System.replay,System.runFrom,system,change,due,short,Nat.not_lt_of_ge le]

end Hold
end Gamelib
