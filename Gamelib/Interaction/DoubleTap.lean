import Gamelib.Interaction.Hold

namespace Gamelib.DoubleTap

inductive Gesture where
  | single | double | hold | again
  deriving Repr, DecidableEq

variable {K : Type} [DecidableEq K] (config : K → Hold) (gap : K → Option Nat)

abbrev State (K : Type) := Hold.State K × Timeline Nat K
abbrev Output (K : Type) := Timed Nat (K × Gesture)

private abbrev Batch (K : Type) := Change (Timeline Nat K) (Output K)

private def collect (acc : Batch K) (e : Timed Nat (K × Hold.Gesture)) : Batch K :=
  let key := e.event.1
  let emit := fun g => (⟨e.atTime,key,g⟩ : Output K) :: acc.signals
  match e.event.2 with
  | .hold => ⟨acc.state,emit .hold⟩
  | .again => ⟨acc.state,emit .again⟩
  | .tap =>
    match gap key with
    | none => ⟨acc.state,emit .single⟩
    | some n =>
      let same := fun p : Timed Nat K => p.event == key
      if acc.state.any same then ⟨acc.state.eraseP same,emit .double⟩
      else ⟨acc.state ++ [⟨e.atTime+n+1,key⟩],acc.signals⟩

private def process (pending : Timeline Nat K) (t : Nat)
    (events : Timeline Nat (K × Hold.Gesture)) : Batch K :=
  let expired := (pending.filter fun p => p.atTime ≤ t).mergeSort Timed.noLater
  let waiting := pending.filter fun p => t < p.atTime
  let out := events.foldl (collect gap) ⟨waiting,[]⟩
  let singles := expired.map fun p => (⟨p.atTime,p.event,.single⟩ : Output K)
  ⟨out.state,singles.merge out.signals.reverse Timed.noLater⟩

private def finish (pending : Timeline Nat K) (input : Timed Nat (Hold.Input K))
    (out : Change (Hold.State K) (Timed Nat (K × Hold.Gesture))) :
    Change (State K) (Output K) :=
  match input.event with
  | .cancel => ⟨(out.state,[]),[]⟩
  | _ =>
    let batch := process gap pending input.atTime out.signals
    ⟨(out.state,batch.state),batch.signals⟩

/-- Pair short releases on each key. A gap of n includes the tick n after the
first release. A single fires one tick later. None emits singles immediately.
Cancellation drops pending taps as well as held keys. -/
def system : System (State K) (Timed Nat (Hold.Input K)) (Output K) where
  initial := ((Hold.system config).initial,[])
  step s input := ((Hold.system config).step s.1 input).map (finish gap s.2 input)

omit [DecidableEq K] in
/-- Count the original taps represented by the emitted gestures. -/
def taps (events : List (Output K)) :=
  (events.map fun e => match e.event.2 with
    | .single => 1
    | .double => 2
    | _ => 0).sum

def isTap (e : Timed Nat (K × Hold.Gesture)) := e.event.2 == .tap

private theorem collect_count (acc : Batch K) (e : Timed Nat (K × Hold.Gesture)) :
    let out := collect gap acc e
    out.state.length + taps out.signals =
      acc.state.length + taps acc.signals + (if isTap e then 1 else 0) := by
  obtain ⟨t,key,g⟩ := e
  cases g with
  | hold | again => simp [collect,taps,isTap]
  | tap =>
    cases h : gap key with
    | none => simp [collect,taps,isTap,h]; omega
    | some n =>
      by_cases found : acc.state.any (fun p => p.event == key)
      · have pos : 0 < acc.state.length := by
          obtain ⟨x,m,_⟩ := List.any_eq_true.mp found
          exact List.length_pos_of_mem m
        simp [collect,taps,isTap,h,found,List.length_eraseP]
        omega
      · simp [collect,taps,isTap,h,found]
        omega

private theorem fold_count (events : Timeline Nat (K × Hold.Gesture)) (acc : Batch K) :
    let out := events.foldl (collect gap) acc
    out.state.length + taps out.signals =
      acc.state.length + taps acc.signals + events.countP isTap := by
  induction events generalizing acc with
  | nil => simp
  | cons e es ih =>
    rw [List.foldl_cons]
    dsimp only
    rw [ih,collect_count,List.countP_cons]
    omega

private theorem process_count (pending : Timeline Nat K) (t : Nat)
    (events : Timeline Nat (K × Hold.Gesture)) :
    let out := process gap pending t events
    out.state.length + taps out.signals = pending.length + events.countP isTap := by
  let expired := (pending.filter fun p => p.atTime ≤ t).mergeSort Timed.noLater
  let waiting := pending.filter fun p => t < p.atTime
  let out := events.foldl (collect gap) (⟨waiting,[]⟩ : Batch K)
  let singles := expired.map fun p => (⟨p.atTime,p.event,.single⟩ : Output K)
  have split : expired.length + waiting.length = pending.length := by
    unfold expired waiting
    rw [List.length_mergeSort]
    induction pending with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x.atTime ≤ t
      · simp [h,Nat.not_lt_of_ge h]; omega
      · simp [h,Nat.lt_of_not_ge h]; omega
  have total : out.state.length + taps out.signals = waiting.length + events.countP isTap := by
    simpa [taps] using fold_count gap events ⟨waiting,[]⟩
  have count : taps singles = expired.length := by simp [taps,singles,List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat]
  have sum : taps (singles.merge out.signals.reverse Timed.noLater) = taps singles + taps out.signals := by
    unfold taps
    rw [((List.merge_perm_append Timed.noLater).map _).sum_nat,List.map_append,List.sum_append,
      List.map_reverse,List.sum_reverse]
  change out.state.length + taps (singles.merge out.signals.reverse Timed.noLater) = _
  rw [sum,count]
  omega

private theorem step_eq (s : State K) (input : Timed Nat (Hold.Input K)) :
    (system config gap).step s input =
      ((Hold.system config).step s.1 input).map (finish gap s.2 input) := rfl

omit [DecidableEq K] in
private theorem taps_append (xs ys : List (Output K)) :
    taps (xs ++ ys) = taps xs + taps ys := by simp [taps]

private theorem run_count (s : State K) (xs : Timeline Nat (Hold.Input K))
    (keep : ∀ x ∈ xs, x.event ≠ .cancel) :
    match (Hold.system config).runFrom s.1 xs, (system config gap).runFrom s xs with
    | none,none => True
    | some raw,some out => out.state.1 = raw.state ∧
        out.state.2.length + taps out.signals = s.2.length + raw.signals.countP isTap
    | _,_ => False := by
  induction xs generalizing s with
  | nil => simp [System.runFrom,taps]
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.forall_mem_cons.mp keep
    rw [System.runFrom,System.runFrom,step_eq]
    cases h : (Hold.system config).step s.1 x with
    | none => simp
    | some first =>
      let next := finish gap s.2 x first
      have key : next.state.1 = first.state := by
        simp [next,finish]
      have balance : next.state.2.length + taps next.signals =
          s.2.length + first.signals.countP isTap := by
        unfold next finish
        split
        · contradiction
        · exact process_count gap s.2 x.atTime first.signals
      have tail := ih next.state rest
      rw [key] at tail
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [show finish gap s.2 x first = next from rfl]
      cases a : (Hold.system config).runFrom first.state xs <;>
        cases b : (system config gap).runFrom next.state xs <;>
        simp only [a,b,Option.bind_none,Option.bind_some,Option.pure_def,
          List.countP_append,taps_append] at tail ⊢
      · exact ⟨tail.1,by omega⟩

/-- Without cancellation, each tap is pending, emitted as one single, or
consumed as one of two taps in a double. Both systems reject the same traces. -/
theorem replay_count (xs : Timeline Nat (Hold.Input K))
    (keep : ∀ x ∈ xs, x.event ≠ .cancel) :
    match (Hold.system config).replay xs, (system config gap).replay xs with
    | none,none => True
    | some raw,some out => out.state.1 = raw.state ∧
        out.state.2.length + taps out.signals = raw.signals.countP isTap
    | _,_ => False := by
  simpa only [System.replay,system,List.length_nil,Nat.zero_add] using
    run_count config gap ((Hold.system config).initial,[]) xs keep

theorem step_isSome (s : State K) (input : Timed Nat (Hold.Input K)) :
    ((system config gap).step s input).isSome ↔ s.1.now ≤ input.atTime := by
  rw [step_eq,Option.isSome_map,Hold.step_isSome]

theorem cancel (s : State K) {t : Nat} (le : s.1.now ≤ t) :
    (system config gap).step s ⟨t,.cancel⟩ = some ⟨(⟨t,[]⟩,[]),[]⟩ := by
  simp [step_eq,Hold.system,finish,Nat.not_lt_of_ge le]

/-- Ticks from a short release to its single event if no second tap arrives. -/
def latency : Option Nat → Nat
  | none => 0
  | some n => n+1

private theorem idleTick {a t : Nat} (le : a ≤ t) :
    (Hold.system config).step ⟨a,[]⟩ ⟨t,.tick⟩ = some ⟨⟨t,[]⟩,[]⟩ := by
  simp [Hold.system,Hold.due,Nat.not_lt_of_ge le]

private theorem initial_eq :
    (system config gap).initial = (⟨0,[]⟩,[]) := rfl

/-- Replay two isolated taps and flush any pending single at its deadline. -/
theorem replay_pair (k : K) (d : Nat) :
    let wait := latency (gap k)
    (system config gap).replay
      [⟨0,.key ⟨k,true⟩⟩,⟨0,.key ⟨k,false⟩⟩,
       ⟨d,.key ⟨k,true⟩⟩,⟨d,.key ⟨k,false⟩⟩,⟨d+wait,.tick⟩] =
      some ⟨(⟨d+wait,[]⟩,[]), if d < wait then [⟨d,k,.double⟩]
        else [⟨wait,k,.single⟩,⟨d+wait,k,.single⟩]⟩ := by
  have up := fun t => Hold.release_short config k (Nat.le_refl t)
    (Nat.lt_add_of_pos_right (config k).positive)
  cases h : gap k with
  | none =>
    simp [System.replay,System.runFrom,initial_eq,step_eq,Hold.press_idle config k (Nat.zero_le _),
      up,idleTick config (Nat.le_refl _),finish,process,collect,h,latency]
  | some n =>
    by_cases lt : d < n+1 <;>
      simp [System.replay,System.runFrom,initial_eq,step_eq,Hold.press_idle config k (Nat.zero_le _),
        up,idleTick config (Nat.le_add_right ..),finish,process,collect,h,latency,lt,
        show n+1 ≤ d ↔ ¬d < n+1 by omega,Nat.add_assoc]

/-- A lone tap fires at the configured latency, including immediate singles. -/
theorem replay_single (k : K) :
    let wait := latency (gap k)
    (system config gap).replay
      [⟨0,.key ⟨k,true⟩⟩,⟨0,.key ⟨k,false⟩⟩,⟨wait,.tick⟩] =
      some ⟨(⟨wait,[]⟩,[]),[⟨wait,k,.single⟩]⟩ := by
  have up := Hold.release_short config k (Nat.le_refl 0)
    (Nat.lt_add_of_pos_right (config k).positive)
  cases h : gap k <;>
    simp [System.replay,System.runFrom,initial_eq,step_eq,Hold.press_idle config k (Nat.zero_le _),
      up,idleTick config (Nat.zero_le _),finish,process,collect,h,latency]

/-- Press and release a key at the same tick. -/
def tap (k : K) (t : Nat) : Timeline Nat (Hold.Input K) :=
  [⟨t,.key ⟨k,true⟩⟩,⟨t,.key ⟨k,false⟩⟩]

/-- Run a recording with no held keys or pending releases at tick a. -/
def fromIdle (a : Nat) (xs : Timeline Nat (Hold.Input K)) :=
  (system config gap).runFrom (⟨a,[]⟩,[]) xs

def prepend (e : Output K) (out : Change (State K) (Output K)) :=
  {out with signals := e :: out.signals}

theorem fromIdle_pair (k : K) {a t d : Nat} (le : a ≤ t) (lt : d < latency (gap k))
    (rest : Timeline Nat (Hold.Input K)) :
    fromIdle config gap a (tap k t ++ tap k (t+d) ++ rest) =
      (fromIdle config gap (t+d) rest).map (prepend ⟨t+d,k,.double⟩) := by
  have up := fun b => Hold.release_short config k (Nat.le_refl b)
    (Nat.lt_add_of_pos_right (config k).positive)
  cases h : gap k with
  | none => simp [h,latency] at lt
  | some n =>
    simp [h,latency] at lt
    have before : t+d < t+n+1 := by omega
    simp [fromIdle,tap,System.runFrom,step_eq,Hold.press_idle config k le,
      Hold.press_idle config k (Nat.le_add_right t d),up,finish,process,collect,h,
      before,Nat.not_le_of_gt before]
    cases (system config gap).runFrom (⟨t+d,[]⟩,[]) rest <;> rfl

theorem fromIdle_separate (k : K) {a t d : Nat} (le : a ≤ t) (late : latency (gap k) ≤ d)
    (rest : Timeline Nat (Hold.Input K)) :
    fromIdle config gap a (tap k t ++ tap k (t+d) ++ rest) =
      (fromIdle config gap t (tap k (t+d) ++ rest)).map (prepend ⟨t+latency (gap k),k,.single⟩) := by
  have up := fun b => Hold.release_short config k (Nat.le_refl b)
    (Nat.lt_add_of_pos_right (config k).positive)
  have after : ∀ n, gap k = some n → t+n+1 ≤ t+d := by
    intro n eq
    simp [eq,latency] at late
    omega
  cases h : gap k with
  | none =>
    simp [fromIdle,tap,System.runFrom,step_eq,Hold.press_idle config k le,
      Hold.press_idle config k (Nat.le_add_right t d),up,finish,process,collect,h,
      latency]
    cases (system config gap).runFrom (⟨t+d,[]⟩,[]) rest <;> rfl
  | some n =>
    simp [fromIdle,tap,System.runFrom,step_eq,Hold.press_idle config k le,
      Hold.press_idle config k (Nat.le_add_right t d),up,finish,process,collect,h,
      after n h,Nat.not_lt_of_ge (after n h),latency]
    cases (system config gap).runFrom (⟨t+d,[]⟩,[⟨t+d+n+1,k⟩]) rest <;> rfl

theorem fromIdle_last (k : K) {a t : Nat} (le : a ≤ t) :
    fromIdle config gap a (tap k t ++ [⟨t+latency (gap k),.tick⟩]) = some ⟨(⟨t+latency (gap k),[]⟩,[]),[⟨t+latency (gap k),k,.single⟩]⟩ := by
  have up := Hold.release_short config k (Nat.le_refl t)
    (Nat.lt_add_of_pos_right (config k).positive)
  cases h : gap k <;>
    simp [fromIdle,tap,System.runFrom,step_eq,Hold.press_idle config k le,up,
      idleTick config (Nat.le_add_right ..),idleTick config (Nat.le_refl _),
      finish,process,collect,h,latency,Nat.add_assoc]

theorem fromIdle_tick (a d : Nat) :
    fromIdle config gap a [⟨a+d,.tick⟩] = some ⟨(⟨a+d,[]⟩,[]),[]⟩ := by
  simp [fromIdle,System.runFrom,step_eq,idleTick config (Nat.le_add_right ..),finish,process]

/-- Read gesture kinds from an idle controller at tick a. -/
def gestures (a : Nat) (xs : Timeline Nat (Hold.Input K)) :=
  (fromIdle config gap a xs).map fun out =>
    out.signals.map fun e => e.event.2

theorem gestures_pair (k : K) {a t d : Nat} (le : a ≤ t) (lt : d < latency (gap k))
    (rest : Timeline Nat (Hold.Input K)) :
    gestures config gap a (tap k t ++ tap k (t+d) ++ rest) =
      (gestures config gap (t+d) rest).map (.double :: ·) := by
  simp [-List.append_assoc,gestures,fromIdle_pair config gap k le lt rest,Option.map_map,Function.comp_def,prepend]

theorem gestures_separate (k : K) {a t d : Nat} (le : a ≤ t) (late : latency (gap k) ≤ d)
    (rest : Timeline Nat (Hold.Input K)) :
    gestures config gap a (tap k t ++ tap k (t+d) ++ rest) =
      (gestures config gap t (tap k (t+d) ++ rest)).map (.single :: ·) := by
  simp [-List.append_assoc,gestures,fromIdle_separate config gap k le late rest,Option.map_map,Function.comp_def,prepend]

theorem gestures_last (k : K) {a t : Nat} (le : a ≤ t) :
    gestures config gap a (tap k t ++ [⟨t+latency (gap k),.tick⟩]) = some [.single] := by
  simp [gestures,fromIdle_last config gap k le]

theorem gestures_tick (a d : Nat) :
    gestures config gap a [⟨a+d,.tick⟩] = some [] := by
  simp [gestures,fromIdle_tick config gap a d]

/-- A down event at start followed by a release at stop. -/
def press (k : K) (start stop : Nat) : Timeline Nat (Hold.Input K) :=
  [⟨start,.key ⟨k,true⟩⟩,⟨stop,.key ⟨k,false⟩⟩]

/-- At most one tap of the key is waiting for a partner. -/
def Pending (k : K) (ps : Timeline Nat K) : Prop :=
  ps = [] ∨ ∃ t, ps = [⟨t,k⟩]

theorem run_short (k : K) {a start stop : Nat} (le : a ≤ start) (ordered : start ≤ stop)
    (short : stop < start + (config k).delay) {ps : Timeline Nat K} (pending : Pending k ps)
    {left right : Timeline Nat (Hold.Input K)}
    (tail : ∀ qs, Pending k qs →
      (system config gap).runFrom (⟨stop,[]⟩,qs) left =
      (system config gap).runFrom (⟨stop,[]⟩,qs) right) :
    (system config gap).runFrom (⟨a,[]⟩,ps) (press k start stop ++ left) =
      (system config gap).runFrom (⟨a,[]⟩,ps) (tap k stop ++ right) := by
  have down := Hold.press_idle config k le
  have instant := Hold.press_idle config k (Nat.le_trans le ordered)
  have up := Hold.release_short config k ordered short
  have zero := Hold.release_short config k (Nat.le_refl stop)
    (Nat.lt_add_of_pos_right (config k).positive)
  have empty := tail [] (.inl rfl)
  have one := fun t => tail [⟨t,k⟩] (.inr ⟨t,rfl⟩)
  rcases pending with rfl | ⟨t,rfl⟩
  · cases h : gap k <;>
      simp [press,tap,System.runFrom,step_eq,down,instant,up,zero,finish,process,collect,h,
        empty,one]
  · by_cases early : t ≤ start
    · have done := Nat.le_trans early ordered
      cases h : gap k <;>
        simp [press,tap,System.runFrom,step_eq,down,instant,up,zero,finish,process,collect,h,
          early,done,Nat.not_lt_of_ge early,Nat.not_lt_of_ge done,empty,one]
    · by_cases done : t ≤ stop
      · cases h : gap k <;>
          simp [press,tap,System.runFrom,step_eq,down,instant,up,zero,finish,process,collect,h,
            early,done,Nat.lt_of_not_ge early,Nat.not_lt_of_ge done,empty,one,Timed.noLater]
        · cases (system config gap).runFrom (⟨stop,[]⟩,[]) right <;> rfl
        · rename_i n
          cases (system config gap).runFrom (⟨stop,[]⟩,[⟨stop+n+1,k⟩]) right <;> rfl
      · cases h : gap k <;>
          simp [press,tap,System.runFrom,step_eq,down,instant,up,zero,finish,process,collect,h,
            early,done,Nat.lt_of_not_ge early,Nat.lt_of_not_ge done,empty,one]

private theorem run_ordered (s : State K) (xs : Timeline Nat (Hold.Input K))
    (ordered : xs.Pairwise fun a b => a.atTime ≤ b.atTime)
    (start : ∀ i ∈ xs, s.1.now ≤ i.atTime) :
    ((system config gap).runFrom s xs).isSome := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨le,ord⟩ := List.pairwise_cons.mp ordered
    obtain ⟨out,ok⟩ := Option.isSome_iff_exists.mp
      ((step_isSome config gap s i).mpr (start i (by simp)))
    have now : out.state.1.now = i.atTime := by
      rw [step_eq] at ok
      obtain ⟨raw,hr,rfl⟩ := Option.map_eq_some_iff.mp ok
      have eq := Hold.step_now config hr
      unfold finish
      split <;> exact eq
    obtain ⟨tail,run⟩ := Option.isSome_iff_exists.mp
      (ih out.state ord (fun j m => now ▸ le j m))
    simp [System.runFrom,ok,run]

theorem replay_ordered (xs : Timeline Nat (Hold.Input K))
    (ordered : xs.Pairwise fun a b => a.atTime ≤ b.atTime) :
    ((system config gap).replay xs).isSome :=
  run_ordered config gap _ xs ordered (fun _ _ => Nat.zero_le _)

section Isolation

private def selectPending (k : K) (ps : Timeline Nat K) :=
  ps.filter fun p => p.event == k

private def selectBatch (k : K) (b : Batch K) : Batch K :=
  ⟨selectPending k b.state,b.signals.filter (Hold.onKey k)⟩

private theorem erase_other (k j : K) (ne : j ≠ k) (ps : Timeline Nat K) :
    selectPending k (ps.eraseP fun p => p.event == j) = selectPending k ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.eraseP_cons]
    by_cases eq : p.event = j
    · simp [selectPending,eq,ne]
    · simp [selectPending,eq] at ih ⊢
      simp only [List.filter_cons,ih]

private theorem collect_select (k : K) (b : Batch K) (e : Timed Nat (K × Hold.Gesture)) :
    selectBatch k (collect gap b e) =
      if Hold.onKey k e then collect gap (selectBatch k b) e else selectBatch k b := by
  obtain ⟨t,j,g⟩ := e
  cases g with
  | hold | again => by_cases eq : j = k <;> simp [collect,selectBatch,Hold.onKey,eq]
  | tap =>
    cases h : gap j with
    | none =>
      by_cases eq : j = k
      · subst j; simp [collect,selectBatch,Hold.onKey,h]
      · simp [collect,selectBatch,Hold.onKey,eq,h]
    | some n =>
      by_cases eq : j = k
      · subst j
        simp [collect,selectBatch,Hold.onKey,h,selectPending,List.any_filter,
          List.eraseP_filter]
        split <;> simp [Hold.onKey]
      · simp [collect,selectBatch,Hold.onKey,h,eq]
        split
        · simp [erase_other k j eq,Hold.onKey,eq]
        · simp [selectPending,eq]

private theorem fold_select (k : K) (b : Batch K) (es : Timeline Nat (K × Hold.Gesture)) :
    selectBatch k (es.foldl (collect gap) b) =
      (es.filter (Hold.onKey k)).foldl (collect gap) (selectBatch k b) := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih,collect_select,List.filter_cons]
    split <;> rfl

private theorem fold_times (b : Batch K) (es : Timeline Nat (K × Hold.Gesture)) :
    ((es.foldl (collect gap) b).signals.reverse.map Timed.atTime).Sublist
      (b.signals.reverse.map Timed.atTime ++ es.map Timed.atTime) := by
  induction es generalizing b with
  | nil => simp
  | cons e es ih =>
    have step : ((collect gap b e).signals.reverse.map Timed.atTime).Sublist
        (b.signals.reverse.map Timed.atTime ++ [e.atTime]) := by
      obtain ⟨t,j,g⟩ := e
      cases g with
      | hold | again => simp [collect]
      | tap =>
        cases h : gap j with
        | none => simp [collect,h]
        | some n => simp [collect,h]; split <;> simp
    exact (ih _).trans (by simpa using step.append_right (es.map Timed.atTime))

private theorem sorted_select (k : K) (ps : Timeline Nat K) :
    (selectPending k ps).mergeSort Timed.noLater = selectPending k (ps.mergeSort Timed.noLater) :=
  (Timed.filter_sort _ ps).symm

private theorem filter_pending (k : K) (ps : Timeline Nat K) (f : Timed Nat K → Bool) :
    (selectPending k ps).filter f = selectPending k (ps.filter f) := by
  simp [selectPending,List.filter_filter,Bool.and_comm]

private theorem process_select (k : K) (ps : Timeline Nat K) (t : Nat)
    (es : Timeline Nat (K × Hold.Gesture))
    (ordered : es.Pairwise fun a b => a.atTime ≤ b.atTime) :
    process gap (selectPending k ps) t (es.filter (Hold.onKey k)) =
      selectBatch k (process gap ps t es) := by
  let waiting := ps.filter fun p => t < p.atTime
  let expired := (ps.filter fun p => p.atTime ≤ t).mergeSort Timed.noLater
  let batch : Batch K := ⟨waiting,[]⟩
  let out := es.foldl (collect gap) batch
  let single := fun p : Timed Nat K => (⟨p.atTime,p.event,.single⟩ : Output K)
  have left : (expired.map single).Pairwise (fun x y => x.atTime ≤ y.atTime) := by
    rw [List.pairwise_map]
    exact Timed.sort_ordered _
  have right : out.signals.reverse.Pairwise (fun x y => x.atTime ≤ y.atTime) := by
    have sub : (out.signals.reverse.map Timed.atTime).Sublist (es.map Timed.atTime) :=
      fold_times gap batch es
    have sorted : (es.map Timed.atTime).Pairwise (· ≤ ·) := List.pairwise_map.mpr ordered
    exact List.pairwise_map.mp (sorted.sublist sub)
  have fold := fold_select gap k batch es
  unfold process
  dsimp only
  rw [filter_pending,filter_pending,sorted_select]
  have projected : (es.filter (Hold.onKey k)).foldl (collect gap)
      ⟨selectPending k waiting,[]⟩ = selectBatch k out := fold.symm
  rw [projected]
  have merge := Timed.filter_merge (Hold.onKey k) left right
  rw [List.filter_map,List.filter_reverse] at merge
  exact congrArg (Change.mk (selectPending k out.state)) merge.symm

/-- Keep the clock, held entries and pending single deadlines for one key. -/
def isolateState (k : K) (s : State K) : State K :=
  (Hold.isolateState k s.1,s.2.filter fun p => p.event == k)

theorem isolate_step (k : K) (s : State K) (i : Timed Nat (Hold.Input K)) :
    (system config gap).step (isolateState k s) (Hold.isolateInput k i) =
      ((system config gap).step s i).map fun c =>
        ⟨isolateState k c.state,c.signals.filter (Hold.onKey k)⟩ := by
  rw [step_eq,step_eq]
  change ((Hold.system config).step (Hold.isolateState k s.1) _).map _ = _
  rw [Hold.isolate_step]
  cases h : (Hold.system config).step s.1 i with
  | none => rfl
  | some c =>
    have eq := process_select gap k s.2 i.atTime c.signals (Hold.step_ordered config h)
    obtain ⟨t,ev⟩ := i
    cases ev with
    | cancel => rfl
    | tick =>
      simp only [Hold.isolateInput,Option.map_some,finish,isolateState]
      unfold selectPending at eq
      rw [eq]
      rfl
    | key e =>
      simp only [Hold.isolateInput]
      split <;>
        simp only [Option.map_some,finish,isolateState] <;>
        unfold selectPending at eq <;> rw [eq] <;> rfl

/-- Other keys can be replaced by clock ticks without changing any selected
event, held entry or pending deadline, including across cancellations. -/
theorem isolate_run (k : K) (s : State K) (xs : Timeline Nat (Hold.Input K)) :
    (system config gap).runFrom (isolateState k s) (xs.map (Hold.isolateInput k)) =
      ((system config gap).runFrom s xs).map fun c =>
        ⟨isolateState k c.state,c.signals.filter (Hold.onKey k)⟩ :=
  (system config gap).runFrom_project (system config gap) (isolateState k)
    (Hold.isolateInput k) (Hold.onKey k) (isolate_step config gap k) s xs

theorem isolate_replay (k : K) (xs : Timeline Nat (Hold.Input K)) :
    (system config gap).replay (xs.map (Hold.isolateInput k)) =
      ((system config gap).replay xs).map fun c =>
        ⟨isolateState k c.state,c.signals.filter (Hold.onKey k)⟩ :=
  isolate_run config gap k (system config gap).initial xs

end Isolation

private theorem collect_tail (b : Batch K) (tail : List (Output K))
    (events : Timeline Nat (K × Hold.Gesture)) :
    events.foldl (collect gap) ⟨b.state,b.signals ++ tail⟩ =
      let out := events.foldl (collect gap) b
      ⟨out.state,out.signals ++ tail⟩ := by
  induction events generalizing b with
  | nil => rfl
  | cons e es ih =>
    have eq : collect gap ⟨b.state,b.signals ++ tail⟩ e =
        let out := collect gap b e
        ⟨out.state,out.signals ++ tail⟩ := by
      obtain ⟨t,k,g⟩ := e
      cases g with
      | hold | again => rfl
      | tap => unfold collect; dsimp only; split <;> try rfl
               split <;> rfl
    rw [List.foldl_cons,eq]
    exact ih _

private theorem collect_due (ps : Timeline Nat K) (xs : Timeline Nat (K × Hold.Gesture))
    (noTap : ∀ x ∈ xs, x.event.2 ≠ .tap) :
    xs.foldl (collect gap) ⟨ps,[]⟩ =
      ⟨ps,(xs.foldl (collect gap) ⟨[],[]⟩).signals⟩ := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨ne,rest⟩ := List.forall_mem_cons.mp noTap
    obtain ⟨t,k,g⟩ := e
    have aux (v : Gesture) (qs : Timeline Nat K) :=
      collect_tail gap (⟨qs,[]⟩ : Batch K) [⟨t,k,v⟩] xs
    cases g with
    | tap => contradiction
    | hold =>
      rw [List.foldl_cons,List.foldl_cons,show collect gap ⟨ps,[]⟩ ⟨t,k,.hold⟩ =
        ⟨ps,[] ++ [⟨t,k,.hold⟩]⟩ from rfl,aux,ih rest]
      simp [collect] at aux ⊢
      rw [aux]
    | again =>
      rw [List.foldl_cons,List.foldl_cons,show collect gap ⟨ps,[]⟩ ⟨t,k,.again⟩ =
        ⟨ps,[] ++ [⟨t,k,.again⟩]⟩ from rfl,aux,ih rest]
      simp [collect] at aux ⊢
      rw [aux]

private theorem process_cut (ps : Timeline Nat K) {b c : Nat} (bc : b ≤ c)
    (xs ys : Timeline Nat (K × Hold.Gesture))
    (noTap : ∀ x ∈ xs, x.event.2 ≠ .tap)
    (before : ∀ x ∈ xs, x.atTime ≤ b) (after : ∀ y ∈ ys, b ≤ y.atTime) :
    process gap ps c (xs ++ ys) =
      let first := process gap ps b xs
      let last := process gap first.state c ys
      ⟨last.state,first.signals ++ last.signals⟩ := by
  let early := ps.filter fun p => p.atTime ≤ b
  let between := (ps.filter fun p => b < p.atTime).filter fun p => p.atTime ≤ c
  let waiting := ps.filter fun p => c < p.atTime
  let single := fun p : Timed Nat K => (⟨p.atTime,p.event,.single⟩ : Output K)
  let xout := (xs.foldl (collect gap) ⟨[],[]⟩).signals
  let yout := (ys.foldl (collect gap) ⟨waiting,[]⟩).signals
  have expired : (ps.filter fun p => p.atTime ≤ c).mergeSort Timed.noLater =
      early.mergeSort Timed.noLater ++ between.mergeSort Timed.noLater := by
    rw [Timed.sort_split b]
    unfold early between
    simp only [List.filter_filter]
    congr 2 <;> apply List.filter_congr <;> intro p _ <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
  have pending : ((ps.filter fun p => b < p.atTime).filter fun p => c < p.atTime) =
      waiting := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro p _
    apply Bool.eq_iff_iff.mpr <;> simp
    omega
  have merge : ((early.mergeSort Timed.noLater).map single ++
      (between.mergeSort Timed.noLater).map single).merge (xout.reverse ++ yout.reverse)
        Timed.noLater =
      ((early.mergeSort Timed.noLater).map single).merge xout.reverse Timed.noLater ++
      ((between.mergeSort Timed.noLater).map single).merge yout.reverse Timed.noLater := by
    apply Timed.merge_cut (t := b)
    · intro x m
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_mergeSort.mp h)).2
    · intro x m
      have sub : (xout.reverse.map Timed.atTime).Sublist (xs.map Timed.atTime) :=
        fold_times gap ⟨[],[]⟩ xs
      obtain ⟨p,h,eq⟩ := List.mem_map.mp (sub.subset (List.mem_map_of_mem m))
      exact eq ▸ before p h
    · intro y m
      obtain ⟨p,h,rfl⟩ := List.mem_map.mp m
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp (List.mem_mergeSort.mp h)).1).2
    · intro y m
      have sub : (yout.reverse.map Timed.atTime).Sublist (ys.map Timed.atTime) :=
        fold_times gap ⟨waiting,[]⟩ ys
      obtain ⟨p,h,eq⟩ := List.mem_map.mp (sub.subset (List.mem_map_of_mem m))
      exact eq ▸ after p h
  have tail : ys.foldl (collect gap) ⟨waiting,xout⟩ =
      ⟨(ys.foldl (collect gap) ⟨waiting,[]⟩).state,yout ++ xout⟩ :=
    collect_tail gap ⟨waiting,[]⟩ xout ys
  unfold process
  dsimp only
  rw [expired,List.map_append,List.foldl_append,collect_due gap _ xs noTap,
    collect_due gap (ps.filter fun p => b < p.atTime) xs noTap]
  dsimp only
  unfold waiting xout at tail
  rw [pending,tail,List.reverse_append]
  exact congrArg (Change.mk _) merge

/-- An intermediate tick before a non-cancelling update changes neither
the final state nor the timestamped signal sequence of the entire run. -/
theorem skip_tick (s : State K) {b : Nat} {i : Timed Nat (Hold.Input K)}
    (ab : s.1.now ≤ b) (bc : b ≤ i.atTime) (keep : i.event ≠ .cancel)
    (rest : Timeline Nat (Hold.Input K)) :
    (system config gap).runFrom s (⟨b,.tick⟩ :: i :: rest) =
      (system config gap).runFrom s (i :: rest) := by
  obtain ⟨out,h1,h2,after⟩ := Hold.after_tick config s.1 ab bc keep
  have split := process_cut gap s.2 bc _ out.signals (Hold.due_not_tap config s.1.now b s.1.held)
    (fun _ m => (Hold.due_bounds config m).2) after
  have tick : (Hold.system config).step s.1 ⟨b,.tick⟩ =
      some ⟨⟨b,s.1.held⟩,Hold.due config s.1.now b s.1.held⟩ := by
    simp [Hold.system,Nat.not_lt_of_ge ab]
  let first := process gap s.2 b (Hold.due config s.1.now b s.1.held)
  let last := process gap first.state i.atTime out.signals
  have finish_eq (ps : Timeline Nat K) (c : Change (Hold.State K) (Timed Nat (K × Hold.Gesture))) :
      finish gap ps i c =
        ⟨(c.state,(process gap ps i.atTime c.signals).state),
          (process gap ps i.atTime c.signals).signals⟩ := by
    unfold finish
    split <;> first | contradiction | rfl
  have firstStep : (system config gap).step s ⟨b,.tick⟩ =
      some ⟨(⟨b,s.1.held⟩,first.state),first.signals⟩ := by rw [step_eq,tick]; rfl
  have next : (system config gap).step (⟨b,s.1.held⟩,first.state) i =
      some ⟨(out.state,last.state),last.signals⟩ := by
    simp only [step_eq,h1,Option.map_some,finish_eq]
    rfl
  have both : (system config gap).step s i =
      some ⟨(out.state,last.state),first.signals ++ last.signals⟩ := by
    simp only [step_eq,h2,Option.map_some,finish_eq,split]
    rfl
  cases tail : (system config gap).runFrom (out.state,last.state) rest <;>
    simp [System.runFrom,firstStep,next,both,tail]

private def canSkip (now : Nat) (i : Timed Nat (Hold.Input K))
    (rest : Timeline Nat (Hold.Input K)) : Bool :=
  match i.event,rest with
  | .tick,j :: _ => now ≤ i.atTime && i.atTime ≤ j.atTime && j.event != .cancel
  | _,_ => false

/-- Remove intermediate ticks while keeping a final tick, the last tick
before cancellation and any update needed to detect a backward timestamp. -/
def compactFrom (now : Nat) : Timeline Nat (Hold.Input K) → Timeline Nat (Hold.Input K)
  | [] => []
  | i :: rest =>
    if canSkip now i rest then compactFrom now rest
    else i :: compactFrom i.atTime rest

private theorem step_now {s : State K} {i : Timed Nat (Hold.Input K)}
    {out : Change (State K) (Output K)}
    (ok : (system config gap).step s i = some out) : out.state.1.now = i.atTime := by
  rw [step_eq] at ok
  obtain ⟨raw,hr,rfl⟩ := Option.map_eq_some_iff.mp ok
  unfold finish
  split <;> exact Hold.step_now config hr

theorem compactFrom_eq (s : State K) (xs : Timeline Nat (Hold.Input K)) :
    (system config gap).runFrom s (compactFrom s.1.now xs) =
      (system config gap).runFrom s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [compactFrom]
    split
    · rename_i remove
      rw [ih]
      obtain ⟨t,ev⟩ := i
      cases ev <;> cases xs <;> simp [canSkip] at remove
      exact (skip_tick config gap s remove.1.1 remove.1.2 remove.2 _).symm
    · rw [System.runFrom,System.runFrom]
      cases eq : (system config gap).step s i with
      | none => rfl
      | some out =>
        have tail := ih out.state
        rw [step_now config gap eq] at tail
        simp only [Option.bind_eq_bind,Option.bind_some,tail]

/-- Compact a recording for replay from the initial state. -/
def compact (xs : Timeline Nat (Hold.Input K)) := compactFrom 0 xs

theorem replay_compact (xs : Timeline Nat (Hold.Input K)) :
    (system config gap).replay (compact xs) = (system config gap).replay xs :=
  compactFrom_eq config gap (system config gap).initial xs

theorem compactFrom_sublist (now : Nat) (xs : Timeline Nat (Hold.Input K)) :
    (compactFrom now xs).Sublist xs := by
  induction xs generalizing now with
  | nil => exact List.Sublist.refl _
  | cons i xs ih =>
    rw [compactFrom]
    split
    · exact (ih now).cons i
    · exact (ih i.atTime).cons_cons i

/-- Count key changes and cancellations independently of clock updates. -/
def nonTick (i : Timed Nat (Hold.Input K)) : Bool :=
  match i.event with
  | .tick => false
  | _ => true

theorem idle_tick {a b : Nat} (le : a ≤ b) :
    (system config gap).step (⟨a,[]⟩,[]) ⟨b,.tick⟩ = some ⟨(⟨b,[]⟩,[]),[]⟩ := by
  simp [step_eq,idleTick config le,finish,process]

/-- Inserting ticks into a chronological recording without cancellation
preserves all events if the original run ends idle. Trailing ticks may
advance the final clock. -/
theorem insert_ticks {xs ys : Timeline Nat (Hold.Input K)} (sub : xs.Sublist ys)
    (count : xs.countP nonTick = ys.countP nonTick)
    (ordered : ys.Pairwise fun x y => x.atTime ≤ y.atTime)
    (keep : ∀ i ∈ ys, i.event ≠ .cancel)
    {s : State K} (start : ∀ i ∈ ys, s.1.now ≤ i.atTime)
    {t : Nat} {signals : List (Output K)}
    (run : (system config gap).runFrom s xs = some ⟨(⟨t,[]⟩,[]),signals⟩) :
    ∃ u, (system config gap).runFrom s ys = some ⟨(⟨u,[]⟩,[]),signals⟩ := by
  induction sub generalizing s signals with
  | slnil => exact ⟨t,run⟩
  | @cons xs ys i sub ih =>
    have le := sub.countP_le (p := nonTick)
    rw [List.countP_cons] at count
    have zero : nonTick i = false := by split at count <;> simp_all only <;> omega
    obtain ⟨a,ev⟩ := i
    cases ev <;> simp [nonTick] at zero
    obtain ⟨ab,rest⟩ := List.forall_mem_cons.mp start
    obtain ⟨bc,ord⟩ := List.pairwise_cons.mp ordered
    obtain ⟨_,safe⟩ := List.forall_mem_cons.mp keep
    have eq : xs.countP nonTick = ys.countP nonTick := by simpa [nonTick] using count
    cases ys with
    | nil =>
      have empty : xs = [] := by simpa using sub
      subst xs
      simp [System.runFrom] at run
      obtain ⟨rfl,rfl⟩ := run
      exact ⟨a,by simp [System.runFrom,idle_tick config gap ab]⟩
    | cons j js =>
      rw [skip_tick config gap s ab (bc j (by simp)) (safe j (by simp))]
      exact ih eq ord safe rest run
  | @cons_cons xs ys i sub ih =>
    obtain ⟨bc,ord⟩ := List.pairwise_cons.mp ordered
    have eq : xs.countP nonTick = ys.countP nonTick := by simpa [List.countP_cons] using count
    rw [System.runFrom] at run
    cases h : (system config gap).step s i <;> rw [h] at run
    · cases run
    rename_i out
    have later : ∀ j ∈ ys, out.state.1.now ≤ j.atTime := by
      rw [step_now config gap h]
      exact bc
    cases r : (system config gap).runFrom out.state xs with
    | none => simp [r] at run
    | some tail =>
      obtain ⟨state,events⟩ := tail
      simp [r] at run
      obtain ⟨rfl,rfl⟩ := run
      obtain ⟨u,done⟩ := ih eq ord (List.forall_mem_cons.mp keep).2 later r
      exact ⟨u,by simp [System.runFrom,h,done]⟩

/-- Starting an idle controller earlier has no effect on a nonempty
recording whose first input is at or after the requested start. -/
theorem fromIdle_start {a : Nat} {xs : Timeline Nat (Hold.Input K)}
    (nonempty : xs ≠ []) (start : ∀ i ∈ xs, a ≤ i.atTime) :
    (system config gap).replay xs = fromIdle config gap a xs := by
  cases xs with
  | nil => contradiction
  | cons i rest =>
    have le := start i (by simp)
    by_cases cancel : i.event = .cancel
    · obtain ⟨t,ev⟩ := i
      cases ev <;> try contradiction
      simp [System.replay,initial_eq,fromIdle,System.runFrom,DoubleTap.cancel config gap (⟨a,[]⟩,[]) le,
        DoubleTap.cancel config gap (⟨0,[]⟩,[]) (Nat.zero_le t)]
    · unfold System.replay fromIdle
      rw [initial_eq,← skip_tick config gap _ (Nat.zero_le a) le cancel]
      rw [System.runFrom,idle_tick config gap (Nat.zero_le a)]
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases (system config gap).runFrom (⟨a,[]⟩,[]) (i :: rest) <;> rfl

end Gamelib.DoubleTap
