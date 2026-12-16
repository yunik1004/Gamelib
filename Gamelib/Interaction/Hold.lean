import Gamelib.Interaction.Consumption

namespace Gamelib

/-- The first hold fires after a positive delay. No period means one hold per press. -/
structure Hold where
  delay : Nat
  period : Option {n : Nat // 0 < n} := none
  positive : 0 < delay := by decide
  deriving Repr, DecidableEq

namespace Hold

/-- Completed segments of a hold indicator, capped at the first deadline. -/
def filled (h : Hold) (segments elapsed : Nat) :=
  min segments (elapsed * segments / h.delay)

theorem filled_iff (h : Hold) (segments elapsed count : Nat) :
    count ≤ h.filled segments elapsed ↔
      count ≤ segments ∧ count * h.delay ≤ elapsed * segments := by
  rw [← Nat.le_div_iff_mul_le h.positive]
  unfold filled
  omega

theorem filled_lt (h : Hold) {segments elapsed : Nat} (pos : 0 < segments)
    (early : elapsed < h.delay) : h.filled segments elapsed < segments := by
  rw [← Nat.not_le,filled_iff,Nat.mul_comm segments]
  have := Nat.mul_lt_mul_of_pos_right early pos
  omega

/-- First elapsed tick for another segment or the first confirmation.
With no visible segments, wake only at the deadline. -/
def nextSample (h : Hold) (segments elapsed : Nat) :=
  if segments = 0 then h.delay else
    min h.delay (((h.filled segments elapsed + 1) * h.delay + segments - 1) / segments)

theorem nextSample_le_iff (h : Hold) (segments elapsed t : Nat) :
    h.nextSample segments elapsed ≤ t ↔
      h.delay ≤ t ∨ h.filled segments elapsed < h.filled segments t := by
  unfold nextSample
  split
  · subst segments
    simp [filled]
  · rename_i nz
    have pos : 0 < segments := by omega
    rw [show ∀ a b : Nat, min a b ≤ t ↔ a ≤ t ∨ b ≤ t by intros; omega,
      ← Nat.lt_succ_iff (m := _ / segments),
      Nat.div_lt_iff_lt_mul pos,Nat.succ_mul t segments]
    by_cases done : h.delay ≤ t
    · exact iff_of_true (.inl done) (.inl done)
    · rw [Nat.lt_iff_add_one_le (m := h.filled segments elapsed),filled_iff]
      have bound (k : Nat) (le : k * h.delay ≤ t * segments) : k ≤ segments := by
        apply Nat.le_of_mul_le_mul_right _ h.positive
        rw [Nat.mul_comm segments]
        exact Nat.le_trans le (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_of_not_le done)))
      specialize bound (h.filled segments elapsed + 1)
      omega

theorem nextSample_bounds (h : Hold) (segments elapsed : Nat) (early : elapsed < h.delay) :
    elapsed < h.nextSample segments elapsed ∧ h.nextSample segments elapsed ≤ h.delay := by
  rw [← Nat.not_le, nextSample_le_iff, nextSample_le_iff]
  omega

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


/-- Merge simultaneous keys in press order, including all repeats since the last tick. -/
def due (a b : Nat) : List (K × Nat) → Timeline Nat (K × Gesture)
  | [] => []
  | (key,start) :: rest => (scheduled config key start a b).merge (due a b rest) Timed.noLater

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
  suffices (due config a b held).Pairwise (fun x y => Timed.noLater x y = true) by
    simpa [Timed.noLater] using this
  induction held with
  | nil => simp [due]
  | cons x xs ih =>
    obtain ⟨key,start⟩ := x
    rw [due]
    refine List.pairwise_merge ?_ ?_ _ _ ?_ ih
    · simp only [Timed.noLater,decide_eq_true_eq]
      exact fun _ _ _ => Nat.le_trans
    · simp only [Timed.noLater,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => Nat.le_total _ _
    · simp only [scheduled,between,List.pairwise_map,Timed.noLater,decide_eq_true_eq,deadline]
      exact (List.pairwise_le_range' 1).imp fun h =>
        Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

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
    exact (Timed.merge_cut (t := b) (fun _ m => (scheduled_bounds config m).2)
      (fun _ m => (due_bounds config m).2) (fun _ m => (scheduled_bounds config m).1)
      (fun _ m => Nat.le_of_lt (due_bounds config m).1)).symm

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

theorem press_idle (key : K) {a t : Nat} (le : a ≤ t) :
    (system config).step ⟨a,[]⟩ ⟨t,.key ⟨key,true⟩⟩ =
      some ⟨⟨t,[(key,t)]⟩,[]⟩ := by
  simp [system,change,due,Nat.not_lt_of_ge le]

theorem release_short (key : K) {start t : Nat} (le : start ≤ t)
    (short : t < start + (config key).delay) :
    (system config).step ⟨start,[(key,start)]⟩ ⟨t,.key ⟨key,false⟩⟩ =
      some ⟨⟨t,[]⟩,[⟨t,key,.tap⟩]⟩ := by
  have zero := ((config key).count_eq_zero start t).mpr short
  simp [system,change,due,scheduled,between,zero,short,Nat.not_lt_of_ge le]

theorem step_now {s : State K} {i : Timed Nat (Input K)}
    {out : Change (State K) (Timed Nat (K × Gesture))}
    (ok : (system config).step s i = some out) : out.state.now = i.atTime := by
  obtain ⟨t,ev⟩ := i
  cases ev <;> simp [system] at ok <;> obtain ⟨_,rfl⟩ := ok <;> try rfl
  unfold change
  split <;> simp <;> split <;> rfl

/-- Keep the clock and cancellations. Replace other keys' changes with ticks. -/
def isolateInput (k : K) (i : Timed Nat (Input K)) : Timed Nat (Input K) :=
  match i.event with
  | .key e => if e.key = k then i else ⟨i.atTime,.tick⟩
  | _ => i

def isolateState (k : K) (s : State K) : State K :=
  ⟨s.now,s.held.filter fun p => p.1 == k⟩

def onKey {E : Type} (k : K) (e : Timed Nat (K × E)) := e.event.1 == k

theorem due_isolate (k : K) (a b : Nat) (held : List (K × Nat)) :
    due config a b (held.filter fun p => p.1 == k) =
      (due config a b held).filter (onKey k) := by
  induction held with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨key,start⟩ := p
    have sorted : (scheduled config key start a b).Pairwise
        (fun x y => x.atTime ≤ y.atTime) := by
      simpa [due] using due_ordered config a b [(key,start)]
    rw [List.filter_cons,due]
    unfold Timed.noLater
    rw [Timed.filter_merge (onKey k) sorted (due_ordered config a b rest)]
    by_cases eq : key = k
    · have all : (scheduled config key start a b).filter (onKey k) =
          scheduled config key start a b := by
        apply List.filter_eq_self.mpr
        intro e mem
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
        simp [onKey,eq]
      simp only [all,← ih,show (key == k) = true by simp [eq],↓reduceIte,due]
      rfl
    · have empty : (scheduled config key start a b).filter (onKey k) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e mem
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
        simp [onKey,eq]
      simp [empty,eq,ih]

private theorem change_same (k : K) (held : List (K × Nat)) (t : Nat) (down : Bool) :
    change config (held.filter fun p => p.1 == k) t k down =
      let out := change config held t k down
      ⟨isolateState k out.state,out.signals.filter (onKey k)⟩ := by
  have find : (held.filter fun p => p.1 == k).find? (fun p => p.1 == k) =
      held.find? (fun p => p.1 == k) := by
    simp
    congr 1
  unfold change
  rw [find]
  cases held.find? (fun p => p.1 == k) with
  | none => cases down <;> simp [isolateState]
  | some p =>
    obtain ⟨key,start⟩ := p
    cases down <;> simp [isolateState,List.filter_filter]
    split <;> simp [onKey,Bool.and_comm]

private theorem change_other (k key : K) (ne : key ≠ k) (held : List (K × Nat))
    (t : Nat) (down : Bool) :
    let out := change config held t key down
    isolateState k out.state = ⟨t,held.filter fun p => p.1 == k⟩ ∧
      out.signals.filter (onKey k) = [] := by
  unfold change
  cases held.find? (fun p => p.1 == key) with
  | none => cases down <;> simp [isolateState,ne]
  | some p =>
    obtain ⟨other,start⟩ := p
    cases down <;> simp [isolateState,List.filter_filter]
    constructor
    · apply List.filter_congr
      intro p _
      by_cases eq : p.1 = k <;> simp [eq,Ne.symm ne]
    · simp [onKey,ne]

theorem isolate_step (k : K) (s : State K) (i : Timed Nat (Input K)) :
    (system config).step (isolateState k s) (isolateInput k i) =
      ((system config).step s i).map fun c =>
        ⟨isolateState k c.state,c.signals.filter (onKey k)⟩ := by
  obtain ⟨a,held⟩ := s
  obtain ⟨t,ev⟩ := i
  by_cases back : t < a
  · cases ev <;> simp [system,isolateState,isolateInput,back]
    split <;> simp [back]
  cases ev with
  | cancel => simp [system,isolateInput,isolateState,back]
  | tick => simp [system,isolateInput,isolateState,back,due_isolate]
  | key e =>
    obtain ⟨key,down⟩ := e
    by_cases same : key = k
    · subst key
      simp [system,isolateInput,isolateState,back,due_isolate,change_same]
    · obtain ⟨state,signals⟩ := change_other config k key same held t down
      simp [system,isolateInput,same,back,signals]
      exact ⟨Nat.le_of_not_gt back,state.symm,due_isolate config k a t held⟩

/-- Filtering a full replay to one key agrees with replaying that key alone
on the same clock. Cancellation and backward timestamps affect both runs. -/
theorem isolate_run (k : K) (s : State K) (xs : Timeline Nat (Input K)) :
    (system config).runFrom (isolateState k s) (xs.map (isolateInput k)) =
      ((system config).runFrom s xs).map fun c =>
        ⟨isolateState k c.state,c.signals.filter (onKey k)⟩ :=
  (system config).runFrom_project (system config) (isolateState k) (isolateInput k)
    (onKey k) (isolate_step config k) s xs

theorem step_ordered {s : State K} {i : Timed Nat (Input K)}
    {out : Change (State K) (Timed Nat (K × Gesture))}
    (ok : (system config).step s i = some out) :
    out.signals.Pairwise (fun x y => x.atTime ≤ y.atTime) := by
  obtain ⟨t,ev⟩ := i
  cases ev with
  | cancel => simp [system] at ok; obtain ⟨_,rfl⟩ := ok; simp
  | tick => simp [system] at ok; obtain ⟨_,rfl⟩ := ok; exact due_ordered config _ _ _
  | key e =>
    simp [system] at ok
    obtain ⟨_,rfl⟩ := ok
    apply List.pairwise_append.mpr
    refine ⟨due_ordered config _ _ _,?_⟩
    unfold change
    split
    · simp
    · split
      · simp
      · split
        · simp
          exact fun a m => (due_bounds config m).2
        · simp

omit [DecidableEq K] in
theorem due_not_tap (a b : Nat) (held : List (K × Nat)) :
    ∀ e ∈ due config a b held, e.event.2 ≠ .tap := by
  induction held with
  | nil => simp [due]
  | cons p rest ih =>
    intro e m
    rw [due,List.mem_merge] at m
    rcases m with here | later
    · obtain ⟨x,h,rfl⟩ := List.mem_map.mp here
      obtain ⟨_,_,_,_,rfl⟩ := (mem_between _).mp h
      split <;> simp
    · exact ih _ later

theorem after_tick (s : State K) {b : Nat} {i : Timed Nat (Input K)}
    (ab : s.now ≤ b) (bc : b ≤ i.atTime) (keep : i.event ≠ .cancel) :
    ∃ out, (system config).step ⟨b,s.held⟩ i = some out ∧
      (system config).step s i = some ⟨out.state,due config s.now b s.held ++ out.signals⟩ ∧
      ∀ e ∈ out.signals, b ≤ e.atTime := by
  obtain ⟨t,ev⟩ := i
  change b ≤ t at bc
  cases ev with
  | cancel => contradiction
  | tick =>
    simp [system,bc,Nat.le_trans ab bc,due_append config s.held ab bc]
    exact fun _ m => Nat.le_of_lt (due_bounds config m).1
  | key key =>
    have last : ∀ e ∈ (change config s.held t key.key key.down).signals, b ≤ e.atTime := by
      unfold change
      split
      · simp
      · split <;> simp
        exact fun _ => bc
    simp [system,bc,Nat.le_trans ab bc,← List.append_assoc,due_append config s.held ab bc]
    intro e m
    exact m.elim (fun h => Nat.le_of_lt (due_bounds config h).1) (last e)

end Hold
end Gamelib
