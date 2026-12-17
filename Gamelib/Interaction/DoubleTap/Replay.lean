import Gamelib.Core.Foundation.Sum
import Gamelib.Interaction.DoubleTap.Basic

/-! Count recognized taps and replay presses from an idle controller. -/

namespace Gamelib.DoubleTap

variable {K : Type} [DecidableEq K] (config : K → Hold) (gap : K → Option Nat)

open Internal

omit [DecidableEq K] in
/-- Count the original taps represented by the emitted gestures. -/
def taps (events : List (Output K)) :=
  sumBy (fun e => match e.event.2 with
    | .single => 1
    | .double => 2
    | _ => 0) events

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
    unfold taps sumBy
    rw [((List.merge_perm_append Timed.noLater).map _).sum_nat,List.map_append,List.sum_append,
      List.map_reverse,List.sum_reverse]
  change out.state.length + taps (singles.merge out.signals.reverse Timed.noLater) = _
  rw [sum,count]
  omega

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

private theorem idleTick {a t : Nat} (le : a ≤ t) :
    (Hold.system config).step ⟨a,[]⟩ ⟨t,.tick⟩ = some ⟨⟨t,[]⟩,[]⟩ := by
  simp [Hold.system,Hold.due,Nat.not_lt_of_ge le]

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
  Hold.tap k t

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
    simp [fromIdle,tap,Hold.tap,Hold.press,System.runFrom,step_eq,Hold.press_idle config k le,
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
    simp [fromIdle,tap,Hold.tap,Hold.press,System.runFrom,step_eq,Hold.press_idle config k le,
      Hold.press_idle config k (Nat.le_add_right t d),up,finish,process,collect,h,
      latency]
    cases (system config gap).runFrom (⟨t+d,[]⟩,[]) rest <;> rfl
  | some n =>
    simp [fromIdle,tap,Hold.tap,Hold.press,System.runFrom,step_eq,Hold.press_idle config k le,
      Hold.press_idle config k (Nat.le_add_right t d),up,finish,process,collect,h,
      after n h,Nat.not_lt_of_ge (after n h),latency]
    cases (system config gap).runFrom (⟨t+d,[]⟩,[⟨t+d+n+1,k⟩]) rest <;> rfl

theorem fromIdle_last (k : K) {a t : Nat} (le : a ≤ t) :
    fromIdle config gap a (tap k t ++ [⟨t+latency (gap k),.tick⟩]) = some ⟨(⟨t+latency (gap k),[]⟩,[]),[⟨t+latency (gap k),k,.single⟩]⟩ := by
  have up := Hold.release_short config k (Nat.le_refl t)
    (Nat.lt_add_of_pos_right (config k).positive)
  cases h : gap k <;>
    simp [fromIdle,tap,Hold.tap,Hold.press,System.runFrom,step_eq,Hold.press_idle config k le,up,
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
  Hold.press k start stop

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
      simp [press,tap,Hold.tap,Hold.press,System.runFrom,step_eq,down,instant,up,zero,finish,process,collect,h,
        empty,one]
  · by_cases early : t ≤ start
    · have done := Nat.le_trans early ordered
      cases h : gap k <;>
        simp [press,tap,Hold.tap,Hold.press,System.runFrom,step_eq,down,instant,up,zero,finish,process,collect,h,
          early,done,Nat.not_lt_of_ge early,Nat.not_lt_of_ge done,empty,one]
    · by_cases done : t ≤ stop
      · cases h : gap k <;>
          simp [press,tap,Hold.tap,Hold.press,System.runFrom,step_eq,down,instant,up,zero,finish,process,collect,h,
            early,done,Nat.lt_of_not_ge early,Nat.not_lt_of_ge done,empty,one,Timed.noLater]
        · cases (system config gap).runFrom (⟨stop,[]⟩,[]) right <;> rfl
        · rename_i n
          cases (system config gap).runFrom (⟨stop,[]⟩,[⟨stop+n+1,k⟩]) right <;> rfl
      · cases h : gap k <;>
          simp [press,tap,Hold.tap,Hold.press,System.runFrom,step_eq,down,instant,up,zero,finish,process,collect,h,
            early,done,Nat.lt_of_not_ge early,Nat.lt_of_not_ge done,empty,one]

end Gamelib.DoubleTap
