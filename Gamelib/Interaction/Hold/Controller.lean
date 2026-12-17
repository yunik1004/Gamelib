import Gamelib.Time.Spacetime.Order
import Gamelib.Simulation.Dynamics.Signals
import Gamelib.Interaction.Hold.Input
import Gamelib.Interaction.Hold.Timing

namespace Gamelib.Hold

structure State (K : Type) where
  now : Nat := 0
  held : List (K × Nat) := []
  deriving Repr, DecidableEq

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

theorem isolate_replay (k : K) (xs : Timeline Nat (Input K)) :
    (system config).replay (xs.map (isolateInput k)) =
      ((system config).replay xs).map fun c =>
        ⟨isolateState k c.state,c.signals.filter (onKey k)⟩ :=
  isolate_run config k (system config).initial xs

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

end Gamelib.Hold
