import Gamelib.Core.Grouping
import Std.Data.TreeMap
import Gamelib.Time.Capacity

namespace Gamelib

/-- A pool of interchangeable voices. Higher scores take precedence. -/
structure VoicePool (Task : Type) where
  limit : Nat
  priority : Task → Nat

namespace VoicePool

/-- A repeated clip gets a new identity at each zero-based booking index. -/
structure Voice (T : Type) where
  index : Nat
  task : T
  slot : Window
  deriving Repr

structure Frame (T : Type) where
  tick : Nat
  playing : List (Voice T)
  lost : List (Voice T)
  deriving Repr

variable {I T : Type}

def Frame.started (f : Frame T) := f.playing.filter fun v => v.slot.start == f.tick
def Frame.rejected (f : Frame T) := f.lost.filter fun v => v.slot.start == f.tick
def Frame.interrupted (f : Frame T) := f.lost.filter fun v => v.slot.start < f.tick

variable (pool : VoicePool T)

private def ahead (a b : Voice T) := decide (pool.priority b.task ≤ pool.priority a.task)

private def batches (vs : List (Voice T)) := groupByKey (fun v => v.slot.start) vs

private def arrivals (vs : List (Voice T)) (t : Nat) :=
  vs.filter fun v => v.slot.start == t

private theorem lookup_batches (vs : List (Voice T)) :
    (fun t => (batches vs).getD t []) = arrivals vs := by
  funext t
  exact groupByKey_lookup (fun v => v.slot.start) vs t

/-- Distinct start ticks in ascending order. -/
def times (vs : List (Voice T)) := (batches vs).keys

private theorem mem_times (vs : List (Voice T)) (t : Nat) :
    t ∈ times vs ↔ ∃ v ∈ vs, v.slot.start = t := by
  rw [times,Std.TreeMap.mem_keys,batches,mem_groupByKey]

private theorem times_sorted (vs : List (Voice T)) : (times vs).Pairwise (· < ·) :=
  (Std.TreeMap.ordered_keys (t := batches vs)).imp fun h => Nat.compare_eq_lt.mp h

private def decideBatch (starts : Nat → List (Voice T)) (active : List (Voice T)) (t : Nat) : Frame T :=
  let current := active.filter fun v => v.slot.active t
  let incoming := starts t
  let ranked := (current ++ incoming).mergeSort pool.ahead
  ⟨t,ranked.take pool.limit,ranked.drop pool.limit⟩

private def run (starts : Nat → List (Voice T)) (active : List (Voice T)) : List Nat → List (Frame T)
  | [] => []
  | t :: ts =>
    let frame := pool.decideBatch starts active t
    frame :: run starts frame.playing ts

private def firstFrom (starts : Nat → List (Voice T)) (active : List (Voice T)) : List Nat → Option (Frame T)
  | [] => none
  | t :: ts =>
    let frame := pool.decideBatch starts active t
    if frame.lost.isEmpty then firstFrom starts frame.playing ts else some frame

private theorem firstFrom_eq (vs : Nat → List (Voice T)) (active : List (Voice T)) (ts : List Nat) :
    pool.firstFrom vs active ts = (pool.run vs active ts).find? (fun f => !f.lost.isEmpty) := by
  induction ts generalizing active with
  | nil => rfl
  | cons t ts ih =>
    cases h : (pool.decideBatch vs active t).lost.isEmpty <;> simp [firstFrom,run,h,ih]

variable [DecidableEq I] (bus : I) (bookings : List (Booking I T))

def requests : List (Voice T) :=
  (bookings.zipIdx.filter fun x => x.1.owner == bus).map fun (b,i) => ⟨i,b.task,b.slot⟩

private theorem unique : (requests bus bookings).Nodup := by
  have nd : (bookings.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  rw [List.Nodup,List.pairwise_map] at nd
  unfold requests
  rw [List.Nodup,List.pairwise_map]
  exact (nd.filter _).imp fun h eq => h (congrArg Voice.index eq)

/-- A bus schedule indexed once for comparisons across pool sizes and priorities. -/
structure Prepared (Task : Type) where
  private mk ::
  private ticks : List Nat
  private starts : Nat → List (Voice Task)

private def index (vs : List (Voice T)) : Prepared T :=
  match vs with
  | [] => ⟨[],fun _ => []⟩
  | v :: rest =>
    if rest.all (fun w => w.slot.start == v.slot.start) then
      ⟨[v.slot.start],fun t => if t == v.slot.start then vs else []⟩
    else
      let table := batches vs
      ⟨table.keys,fun t => table.getD t []⟩

private theorem single_tick (v : Voice T) (rest : List (Voice T))
    (same : rest.all (fun w => w.slot.start == v.slot.start)) :
    times (v :: rest) = [v.slot.start] := by
  have all (t) (m : t ∈ times (v :: rest)) : t = v.slot.start := by
    obtain ⟨w,h,rfl⟩ := (mem_times ..).mp m
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact beq_iff_eq.mp (List.all_eq_true.mp same w h)
  have mem := (mem_times (v :: rest) v.slot.start).mpr ⟨v,by simp,rfl⟩
  have sort := times_sorted (v :: rest)
  cases eq : times (v :: rest) with
  | nil => simp_all
  | cons a tail =>
    cases tail with
    | nil => simp_all
    | cons b tail => simp_all

private theorem index_eq (vs : List (Voice T)) :
    index vs = ⟨times vs,arrivals vs⟩ := by
  cases vs with
  | nil => rfl
  | cons v rest =>
    unfold index
    dsimp only
    split
    · rename_i same
      rw [single_tick v rest same]
      congr 1
      funext t
      by_cases h : t = v.slot.start
      · subst t
        simp [arrivals,List.filter_eq_self.mpr (List.all_eq_true.mp same)]
      · have empty : rest.filter (fun w => w.slot.start == t) = [] := by
          rw [List.filter_eq_nil_iff]
          intro w m
          simp [beq_iff_eq.mp (List.all_eq_true.mp same w m),Ne.symm h]
        simp [arrivals,empty,h,Ne.symm h]
    · rw [lookup_batches]
      rfl

def prepare : Prepared T := index (requests bus bookings)

/-- Start batches in tick order, preserving booking order within each tick. -/
def Prepared.arrivalsAtTicks (schedule : Prepared T) :=
  schedule.ticks.map fun t => (t,schedule.starts t)

theorem prepared_arrival {t : Nat} {batch : List (Voice T)}
    (mem : (t,batch) ∈ (prepare bus bookings).arrivalsAtTicks)
    {v : Voice T} (start : v ∈ batch) :
    v ∈ requests bus bookings ∧ v.slot.start = t := by
  unfold prepare at mem
  rw [index_eq] at mem
  obtain ⟨u,_,eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  simpa [arrivals] using start

def Prepared.frames (schedule : Prepared T) (pool : VoicePool T) :=
  pool.run schedule.starts [] schedule.ticks

def Prepared.firstLoss (schedule : Prepared T) (pool : VoicePool T) :=
  pool.firstFrom schedule.starts [] schedule.ticks

theorem Prepared.firstLoss_eq (schedule : Prepared T) (pool : VoicePool T) :
    schedule.firstLoss pool = (schedule.frames pool).find? (fun f => !f.lost.isEmpty) :=
  pool.firstFrom_eq ..

/-- Process starts in chronological batches. Equal scores favor incumbents,
then input order. Expired and interrupted voices never compete again. -/
def frames := (prepare bus bookings).frames pool

private theorem frames_eq :
    pool.frames bus bookings =
      pool.run (arrivals (requests bus bookings)) [] (times (requests bus bookings)) := by
  unfold frames Prepared.frames prepare
  rw [index_eq]

/-- Query a previously computed trace after starts and expirations at the given tick. -/
def snapshot (trace : List (Frame T)) (tick : Nat) :=
  let f := trace.findRev? fun x => x.tick ≤ tick
  (f.map Frame.playing).getD [] |>.filter fun v => v.slot.active tick

def playingAt (tick : Nat) := snapshot (pool.frames bus bookings) tick

private def lastActive (trace : List (Frame T)) (tick : Nat) (active : List (Voice T)) :=
  ((trace.findRev? fun f => f.tick ≤ tick).map Frame.playing).getD active

private theorem last_cons (trace : List (Frame T)) (f : Frame T) (t : Nat) (active : List (Voice T)) :
    lastActive (f :: trace) t active =
      lastActive trace t (if f.tick ≤ t then f.playing else active) := by
  simp only [lastActive,List.findRev?_eq_find?_reverse,List.reverse_cons,List.find?_append]
  cases trace.reverse.find? (fun x => decide (x.tick ≤ t)) <;> simp
  split <;> simp_all

/-- Every voice still active or newly scheduled at a tick occurs exactly once
in the next playing and lost lists together. -/
inductive Follows (vs : List (Voice T)) :
    List (Voice T) → List Nat → List (Frame T) → Prop where
  | nil {active} : Follows vs active [] []
  | cons {active t ts playing lost rest}
      (account : (playing ++ lost).Perm
        ((active.filter fun v => v.slot.active t) ++ (vs.filter fun v => v.slot.start == t)))
      (tail : Follows vs playing ts rest) :
      Follows vs active (t :: ts) (⟨t,playing,lost⟩ :: rest)

theorem prepared_ticks :
    (prepare bus bookings).arrivalsAtTicks =
      (times (requests bus bookings)).map (fun t =>
        (t,(requests bus bookings).filter fun v => v.slot.start == t)) := by
  unfold prepare
  rw [index_eq]
  rfl

namespace Follows
variable {vs active : List (Voice T)} {ts : List Nat} {trace : List (Frame T)}
    (path : Follows vs active ts trace)
include path

theorem ticks : trace.map Frame.tick = ts := by
  induction path with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem origin {f : Frame T} (seen : f ∈ trace) {v : Voice T}
    (mem : v ∈ f.playing ++ f.lost) : v ∈ active ∨ v.slot.start ∈ ts := by
  induction path with
  | nil => contradiction
  | cons account _ ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · have := account.mem_iff.mp mem
      simp at this
      grind
    · rcases ih later with old | new
      · have := account.mem_iff.mp (List.mem_append_left _ old)
        simp at this
        grind
      · exact .inr (List.mem_cons_of_mem _ new)

theorem source (initial : active ⊆ vs) (f : Frame T) (seen : f ∈ trace) :
    ∀ v ∈ f.playing ++ f.lost, v ∈ vs ∧ v.slot.active f.tick := by
  induction path with
  | nil => contradiction
  | @cons active t ts playing lost rest account tail ih =>
    have here (v) (mem : v ∈ playing ++ lost) : v ∈ vs ∧ v.slot.active t := by
      rcases List.mem_append.mp (account.mem_iff.mp mem) with old | new
      · exact ⟨initial (List.mem_filter.mp old).1,(List.mem_filter.mp old).2⟩
      · obtain ⟨m,eq⟩ := List.mem_filter.mp new
        exact ⟨m,by simp [Window.active,← beq_iff_eq.mp eq,v.slot.ordered]⟩
    rcases List.mem_cons.mp seen with rfl | later
    · exact here
    · exact ih (fun v m => (here v (List.mem_append_left _ m)).1) later

private theorem distinct (nd : vs.Nodup) (live : active.Nodup)
    (early : ∀ v ∈ active, ∀ t ∈ ts, v.slot.start < t) (order : ts.Pairwise (· < ·)) :
    (∀ f ∈ trace, (f.playing ++ f.lost).Nodup) ∧
    trace.Pairwise (fun f g => f.tick < g.tick ∧ ∀ v ∈ f.lost, v ∉ g.playing ++ g.lost) := by
  induction path with
  | nil => simp
  | @cons active t ts playing lost rest account tail ih =>
    obtain ⟨later,sorted⟩ := List.pairwise_cons.mp order
    have unique : (playing ++ lost).Nodup := by
      apply account.symm.nodup
      refine List.nodup_append.mpr ⟨live.filter _,nd.filter _,?_⟩
      rintro x h y m rfl
      have lt := early x (List.mem_filter.mp h).1 t (by simp)
      have eq := beq_iff_eq.mp (List.mem_filter.mp m).2
      omega
    have start (v) (m : v ∈ playing ++ lost) : v.slot.start ≤ t := by
      have := account.mem_iff.mp m
      simp [Window.active] at this
      grind
    have split := List.nodup_append.mp unique
    obtain ⟨valid,ordered⟩ := ih split.1
      (fun v m u h => Nat.lt_of_le_of_lt (start v (List.mem_append_left _ m)) (later u h)) sorted
    refine ⟨List.forall_mem_cons.mpr ⟨unique,valid⟩,List.pairwise_cons.mpr ⟨?_,ordered⟩⟩
    intro g mg
    have next : g.tick ∈ ts := tail.ticks ▸ List.mem_map_of_mem mg
    refine ⟨later _ next,?_⟩
    intro v gone again
    rcases tail.origin mg again with old | new
    · exact split.2.2 v old v gone rfl
    · exact Nat.not_lt_of_ge (start v (List.mem_append_right _ gone)) (later _ new)

private theorem survives (tick : Nat)
    (order : ts.Pairwise (· < ·)) (v : Voice T) (m : v ∈ vs) (live : v.slot.active tick)
    (pending : v ∈ active ∧ (∀ t ∈ ts, v.slot.start ≤ t) ∨ v.slot.start ∈ ts)
    (safe : ∀ f ∈ trace, f.tick ≤ tick → v ∉ f.lost) :
    v ∈ lastActive trace tick active := by
  simp [Window.active] at live
  induction path with
  | nil => simpa [lastActive] using pending
  | @cons active t ts playing lost rest account tail ih =>
    obtain ⟨later,order⟩ := List.pairwise_cons.mp order
    rw [List.forall_mem_cons] at safe
    rw [last_cons]
    let f : Frame T := ⟨t,playing,lost⟩
    have eq : f.tick = t := rfl
    by_cases past : t ≤ tick
    · rw [ite_eq_left (show f.tick ≤ tick from past)]
      apply ih order _ safe.2
      by_cases future : v.slot.start ∈ ts
      · exact .inr future
      have contender : v ∈ f.playing ++ f.lost := by
        apply account.mem_iff.mpr
        rw [List.mem_append]
        rcases pending with ⟨a,early⟩ | arrives
        · have := early t (by simp)
          exact .inl (List.mem_filter.mpr ⟨a,by simp [Window.active]; omega⟩)
        · have := (List.mem_cons.mp arrives).resolve_right future
          exact .inr (List.mem_filter.mpr ⟨m,beq_iff_eq.mpr this⟩)
      refine .inl ⟨(List.mem_append.mp contender).resolve_right (safe.1 past),?_⟩
      intro u hu
      have := later u hu
      simp only [List.mem_cons] at pending
      grind
    · have old : v ∈ active := by
        rcases pending with a | incoming
        · exact a.1
        · rcases List.mem_cons.mp incoming with same | tail
          · omega
          · have := later _ tail
            omega
      rw [ite_eq_right (show ¬f.tick ≤ tick from past)]
      have none : rest.findRev? (fun x => x.tick ≤ tick) = none := by
        rw [List.findRev?_eq_find?_reverse,List.find?_eq_none]
        intro g mg
        have mem : g.tick ∈ ts := by
          rw [← tail.ticks]
          exact List.mem_map.mpr ⟨g,List.mem_reverse.mp mg,rfl⟩
        have := later _ mem
        simp; omega
      unfold lastActive
      rw [none]
      exact old

end Follows

private theorem follows_run (vs active : List (Voice T)) (ts : List Nat) :
    Follows vs active ts (pool.run (arrivals vs) active ts) := by
  induction ts generalizing active with
  | nil => exact .nil
  | cons t ts ih =>
    rw [run]
    refine .cons ?_ (ih _)
    rw [List.take_append_drop]
    exact List.mergeSort_perm ..

theorem follows_frames :
    Follows (requests bus bookings) [] (times (requests bus bookings)) (pool.frames bus bookings) := by
  rw [frames_eq]
  exact pool.follows_run ..

theorem frame_ticks :
    (pool.frames bus bookings).map Frame.tick = times (requests bus bookings) := by
  exact (pool.follows_frames bus bookings).ticks

theorem mem_ticks (t : Nat) :
    t ∈ (pool.frames bus bookings).map Frame.tick ↔
      ∃ b ∈ bookings, b.owner = bus ∧ b.slot.start = t := by
  rw [frame_ticks]
  have mem (b : Booking I T) : (∃ i, (b,i) ∈ bookings.zipIdx) ↔ b ∈ bookings := by
    have h := List.zipIdx_map_fst 0 bookings
    conv => rhs; rw [← h]
    simp only [List.mem_map,Prod.exists,exists_and_right,exists_eq_right]
  rw [mem_times,← List.mem_map (f := fun v : Voice T => v.slot.start)]
  simp [requests,mem,and_assoc]

/-- A frame accounts for every arrival exactly once. A loss implies a full pool. -/
def Frame.Valid (pool : VoicePool T) (vs : List (Voice T)) (f : Frame T) : Prop :=
  f.playing.length ≤ pool.limit ∧
  (f.lost ≠ [] → f.playing.length = pool.limit) ∧
  (f.playing ++ f.lost).Nodup ∧
  (∀ v ∈ f.playing ++ f.lost, v ∈ vs ∧ v.slot.active f.tick) ∧
  (∀ v ∈ vs, v.slot.start = f.tick → v ∈ f.playing ++ f.lost) ∧
  ∀ a ∈ f.playing, ∀ b ∈ f.lost, pool.priority b.task ≤ pool.priority a.task

private theorem run_spec (vs active : List (Voice T)) (ts : List Nat)
    (nd : vs.Nodup) (live : active.Nodup) (source : active ⊆ vs)
    (early : ∀ v ∈ active, ∀ t ∈ ts, v.slot.start < t)
    (order : ts.Pairwise (· < ·)) :
    ∀ f ∈ pool.run (arrivals vs) active ts, f.Valid pool vs := by
  induction ts generalizing active with
  | nil => simp [run]
  | cons t ts ih =>
    obtain ⟨later,sorted⟩ := List.pairwise_cons.mp order
    let current := active.filter fun v => v.slot.active t
    let incoming := vs.filter fun v => v.slot.start == t
    let ranked := (current ++ incoming).mergeSort pool.ahead
    have distinct : ranked.Nodup := by
      apply (List.mergeSort_perm _ _).symm.nodup
      refine List.nodup_append.mpr ⟨live.filter _,nd.filter _,?_⟩
      rintro x h y m rfl
      have lt := early x (List.mem_filter.mp h).1 t (by simp)
      have eq := beq_iff_eq.mp (List.mem_filter.mp m).2
      omega
    have present (v) (h : v ∈ ranked) : v ∈ vs ∧ v.slot.active t := by
      rw [List.mem_mergeSort,List.mem_append] at h
      rcases h with old | new
      · obtain ⟨a,b⟩ := List.mem_filter.mp old
        exact ⟨source a,b⟩
      · obtain ⟨a,b⟩ := List.mem_filter.mp new
        exact ⟨a,by simp [Window.active,← beq_iff_eq.mp b,v.slot.ordered]⟩
    have starts (v) (h : v ∈ ranked) : v.slot.start ≤ t :=
      (show v.slot.start ≤ t ∧ t < v.slot.stop by simpa [Window.active] using (present v h).2).1
    have rank : ranked.Pairwise (fun a b => pool.ahead a b) :=
      List.pairwise_mergeSort (le := pool.ahead) (by unfold ahead; intros; simp_all only [decide_eq_true_eq]; omega)
        (by unfold ahead; intros; simp; omega) (current ++ incoming)
    have valid := ih (ranked.take pool.limit)
      ((List.take_sublist _ _).nodup distinct)
      (fun _ m => (present _ (List.mem_of_mem_take m)).1)
      (fun _ m _ h => Nat.lt_of_le_of_lt (starts _ (List.mem_of_mem_take m)) (later _ h)) sorted
    rw [run]
    dsimp only [decideBatch,arrivals]
    intro f m
    rcases List.mem_cons.mp m with rfl | h
    · refine ⟨by simp; omega,?_,by rw [List.take_append_drop]; exact distinct,?_,?_,?_⟩
      · simp
        omega
      · rw [List.take_append_drop]
        exact present
      · intro v m eq
        rw [List.take_append_drop,List.mem_mergeSort]
        exact List.mem_append_right _ (List.mem_filter.mpr ⟨m,beq_iff_eq.mpr eq⟩)
      · exact fun _ a _ b => of_decide_eq_true (rank.rel_of_mem_take_of_mem_drop a b)
    · exact valid f h

theorem frames_valid (f : Frame T) (h : f ∈ pool.frames bus bookings) :
    f.Valid pool (requests bus bookings) :=
  by
    rw [frames_eq] at h
    exact (pool.run_spec _ [] _ (unique bus bookings) (by simp) (by simp) (by simp)
      (times_sorted _)) f h

theorem no_resumption :
    (pool.frames bus bookings).Pairwise (fun f g =>
      f.tick < g.tick ∧ ∀ v ∈ f.lost, v ∉ g.playing ++ g.lost) :=
  ((pool.follows_frames bus bookings).distinct (unique bus bookings) (by simp) (by simp)
    (times_sorted _)).2

theorem playingAt_bound (tick : Nat) : (pool.playingAt bus bookings tick).length ≤ pool.limit := by
  unfold playingAt snapshot
  rw [List.findRev?_eq_find?_reverse]
  cases h : List.find? _ _ with
  | none => simp
  | some f =>
    have m := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
    exact Nat.le_trans (List.length_filter_le _ _) (pool.frames_valid bus bookings f m).1

/-- Every booking consumes one voice. Use the same demand model for bus sizing. -/
def capacity : Capacity T := {limit := pool.limit}

private theorem earliest (vs : List (Voice T)) {t : Nat}
    (hit : (vs.map (·.slot.start)).min? = some t) : (times vs).head? = some t := by
  have sorted := (times_sorted vs).imp (S := fun a b => min a b = a)
    (fun lt => Nat.min_eq_left (Nat.le_of_lt lt))
  rw [← List.min?_eq_head? sorted,List.min?_eq_some_iff]
  simpa only [mem_times,List.mem_map] using List.min?_eq_some_iff.mp hit

/-- Stop at the first loss. Try the earliest batch before indexing later starts. -/
def firstLoss :=
  let vs := requests bus bookings
  match (vs.map (·.slot.start)).min? with
  | none => none
  | some t =>
    let f := pool.decideBatch (arrivals vs) [] t
    if f.lost.isEmpty then (index vs).firstLoss pool else some f

theorem firstLoss_eq :
    pool.firstLoss bus bookings = (pool.frames bus bookings).find? (fun f => !f.lost.isEmpty) := by
  unfold firstLoss
  dsimp only
  split
  · rename_i empty
    have no : requests bus bookings = [] := by simpa using List.min?_eq_none_iff.mp empty
    rw [frames_eq,no]
    rfl
  · rename_i t hit
    split
    · exact (prepare bus bookings).firstLoss_eq pool
    · rename_i lost
      obtain ⟨ts,eq⟩ := List.head?_eq_some_iff.mp (earliest _ hit)
      rw [frames_eq,eq,run]
      simp [lost]

theorem prepared_firstLoss :
    (prepare bus bookings).firstLoss pool = pool.firstLoss bus bookings := by
  rw [firstLoss_eq,Prepared.firstLoss_eq]
  rfl

private theorem unit_load (xs : List T) : pool.capacity.load xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Capacity.load,capacity] at ih ⊢; omega

private theorem demand (tick : Nat) :
    pool.capacity.loadAt bus bookings tick =
      ((requests bus bookings).filter (fun v => v.slot.active tick)).length := by
  rw [Capacity.loadAt,unit_load,Capacity.activeAt,List.length_map]
  unfold requests
  rw [List.filter_map,List.length_map,List.filter_filter]
  conv => lhs; rw [← List.zipIdx_map_fst 0 bookings,List.filter_map,List.length_map]
  simp [Function.comp_def,Bool.and_comm]

private theorem run_bound (vs active : List (Voice T)) (ts : List Nat) (tick : Nat)
    (unique : vs.Nodup) (size : active.length ≤ pool.limit)
    (order : ts.Pairwise (· < ·))
    (early : ∀ v ∈ active, ∀ t ∈ ts, v.slot.start < t)
    (pending : ∀ v ∈ vs, v.slot.active tick → v ∈ active ∨ v.slot.start ∈ ts)
    (safe : ∀ f ∈ pool.run (arrivals vs) active ts, f.tick ≤ tick → f.lost = []) :
    (vs.filter (fun v => v.slot.active tick)).length ≤ pool.limit := by
  induction ts generalizing active with
  | nil =>
    apply Nat.le_trans _ size
    apply List.Nodup.length_le_of_subset (unique.filter _)
    intro v h
    obtain ⟨m,live⟩ := List.mem_filter.mp h
    simpa using pending v m live
  | cons t ts ih =>
    obtain ⟨after,sorted⟩ := List.pairwise_cons.mp order
    by_cases reached : t ≤ tick
    · rw [run,List.forall_mem_cons] at safe
      dsimp only [decideBatch,arrivals] at safe
      obtain ⟨batch,later⟩ := safe
      have empty := batch reached
      refine ih _ (by simp only [List.length_take]; exact Nat.min_le_left ..) sorted ?_ ?_ later
      · intro v m u h
        have mem := List.mem_of_mem_take m
        rw [List.mem_mergeSort,List.mem_append] at mem
        rcases mem with old | new
        · exact early v (List.mem_filter.mp old).1 u (List.mem_cons_of_mem _ h)
        · rw [beq_iff_eq.mp (List.mem_filter.mp new).2]
          exact after u h
      intro v m live
      have promote := List.take_append_drop pool.limit
        (((active.filter (fun v => v.slot.active t)) ++
          vs.filter (fun v => v.slot.start == t)).mergeSort pool.ahead)
      rw [empty,List.append_nil] at promote
      rw [promote,List.mem_mergeSort,List.mem_append]
      rcases pending v m live with old | upcoming
      · left; left
        refine List.mem_filter.mpr ⟨old,?_⟩
        have started : v.slot.start ≤ t :=
          Nat.le_of_lt (early v old t (by simp))
        simp [Window.active] at live ⊢
        omega
      · rcases List.mem_cons.mp upcoming with eq | rest
        · exact .inl (.inr (List.mem_filter.mpr ⟨m,beq_iff_eq.mpr eq⟩))
        · exact .inr rest
    · apply Nat.le_trans _ size
      apply List.Nodup.length_le_of_subset (unique.filter _)
      intro v h
      obtain ⟨m,live⟩ := List.mem_filter.mp h
      rcases pending v m live with old | upcoming
      · exact old
      · simp [Window.active] at live
        rcases List.mem_cons.mp upcoming with eq | rest
        · omega
        · have := after _ rest
          omega

theorem demand_before_loss (tick : Nat)
    (safe : ∀ f ∈ pool.frames bus bookings, f.tick ≤ tick → f.lost = []) :
    pool.capacity.loadAt bus bookings tick ≤ pool.limit := by
  rw [pool.demand]
  rw [frames_eq] at safe
  apply pool.run_bound _ [] _ tick (unique bus bookings) (by simp) (times_sorted _)
    (by simp) _ safe
  intro v m _
  exact .inr ((mem_times ..).mpr ⟨v,m,rfl⟩)

theorem loss_overload {f : Frame T} (mem : f ∈ pool.frames bus bookings) (lost : f.lost ≠ []) :
    pool.limit < pool.capacity.loadAt bus bookings f.tick := by
  obtain ⟨_,full,nd,live,_⟩ := pool.frames_valid bus bookings f mem
  rw [pool.demand]
  have le := nd.length_le_of_subset (l₂ := (requests bus bookings).filter
    (fun v => v.slot.active f.tick)) fun v m => List.mem_filter.mpr (live v m)
  rw [List.length_append,full lost] at le
  have : f.lost.length ≠ 0 := by simpa using lost
  omega

/-- The first loss occurs at the earliest tick when the original demand exceeds
the limit. Later overloads can include voices that have already been dropped. -/
theorem firstLoss_spec {f : Frame T} (hit : pool.firstLoss bus bookings = some f) :
    f ∈ pool.frames bus bookings ∧ f.lost ≠ [] ∧
    pool.limit < pool.capacity.loadAt bus bookings f.tick ∧
    ∀ t, t < f.tick → pool.capacity.loadAt bus bookings t ≤ pool.limit := by
  rw [firstLoss_eq] at hit
  have mem := List.mem_of_find?_eq_some hit
  have lost : f.lost ≠ [] := by simpa using List.find?_some hit
  refine ⟨mem,lost,pool.loss_overload bus bookings mem lost,?_⟩
  obtain ⟨_,before,after,eq,clean⟩ := List.find?_eq_some_iff_append.mp hit
  have order := pool.no_resumption bus bookings
  rw [eq,List.pairwise_append] at order
  have later := (List.pairwise_cons.mp order.2.1).1
  intro t lt
  apply pool.demand_before_loss
  intro g m le
  rw [eq] at m
  rcases List.mem_append.mp m with early | rest
  · simpa using clean g early
  · rcases List.mem_cons.mp rest with rfl | tail
    · omega
    · have := (later g tail).1
      omega

/-- Peak demand is the minimum number of voices that preserves every booking. -/
theorem firstLoss_none_iff :
    pool.firstLoss bus bookings = none ↔ pool.capacity.peak bus bookings ≤ pool.limit := by
  constructor
  · intro none
    rw [firstLoss_eq] at none
    apply pool.demand_before_loss
    intro f m _
    simpa using List.find?_eq_none.mp none f m
  · intro bound
    cases h : pool.firstLoss bus bookings with
    | none => rfl
    | some f =>
      have over := (pool.firstLoss_spec bus bookings h).2.2.1
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans
        (pool.capacity.peak_spec bus bookings f.tick).1 bound) over)

/-- Size a bus before deciding on a priority function. -/
def required : Nat := ({limit := 0} : Capacity T).peak bus bookings

/-- Survivors and losses at a tick are distinct active requests, so their
combined count never exceeds peak demand. -/
theorem Follows.frame_le_required {trace : List (Frame T)}
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace)
    {f : Frame T} (mem : f ∈ trace) :
    (f.playing ++ f.lost).length ≤ required bus bookings := by
  have nd := (path.distinct (unique bus bookings) (by simp) (by simp) (times_sorted _)).1 f mem
  let base : VoicePool T := ⟨0,fun _ => 0⟩
  have le := (base.capacity.peak_spec bus bookings f.tick).1
  rw [base.demand] at le
  apply Nat.le_trans _ le
  exact nd.length_le_of_subset fun v m => List.mem_filter.mpr (path.source (by simp) f mem v m)

theorem required_iff (limit : Nat) (priority : T → Nat) :
    required bus bookings ≤ limit ↔
      (VoicePool.mk limit priority).firstLoss bus bookings = none :=
  ((VoicePool.mk limit priority).firstLoss_none_iff bus bookings).symm

-- Index cuts by the original booking occurrence. A rejected voice ends at its start.
private def cuts (trace : List (Frame T)) : Std.TreeMap Nat Nat :=
  trace.foldr (fun f later => f.lost.foldl (fun m v => m.insert v.index f.tick) later) ∅

private theorem lookup_cuts (trace : List (Frame T)) (i : Nat) :
    (cuts trace)[i]? =
      (trace.find? (fun f => f.lost.any (fun v => v.index == i))).map Frame.tick := by
  have batch (vs : List (Voice T)) (t : Nat) (m : Std.TreeMap Nat Nat) :
      (vs.foldl (fun acc v => acc.insert v.index t) m)[i]? =
        if vs.any (fun v => v.index == i) then some t else m[i]? := by
    induction vs generalizing m with
    | nil => rfl
    | cons v vs ih =>
      rw [List.foldl_cons,ih,Std.TreeMap.getElem?_insert]
      simp only [List.any_cons,Bool.or_eq_true,beq_iff_eq,Nat.compare_eq_eq]
      grind
  induction trace with
  | nil => rfl
  | cons f fs ih =>
    unfold cuts at ih ⊢
    rw [List.foldr_cons,batch,List.find?_cons]
    cases h : f.lost.any (fun v => v.index == i) <;> simp [ih]

private def playedDurations (vs : List (Voice T)) (trace : List (Frame T)) :=
  let ends := cuts trace
  vs.map fun v => (v,(ends[v.index]?).getD v.slot.stop - v.slot.start)

/-- Durations in booking order on the selected bus. Zero means the voice was rejected. -/
def durations : List (Voice T × Nat) :=
  playedDurations (requests bus bookings) (pool.frames bus bookings)

/-- Cache booking order and start batches for duration queries across pools. -/
def prepareDurations : VoicePool T → List (Voice T × Nat) :=
  let vs := requests bus bookings
  let schedule := index vs
  fun candidate => playedDurations vs (schedule.frames candidate)

theorem prepareDurations_eq :
    prepareDurations bus bookings pool = pool.durations bus bookings := rfl

private theorem index_unique {v w : Voice T} (a : v ∈ requests bus bookings)
    (b : w ∈ requests bus bookings) (same : v.index = w.index) : v = w := by
  obtain ⟨⟨x,i⟩,m,rfl⟩ := List.mem_map.mp a
  obtain ⟨⟨y,j⟩,n,rfl⟩ := List.mem_map.mp b
  change i = j at same
  subst j
  have hx := (List.mem_zipIdx (List.mem_filter.mp m).1).2.2
  have hy := (List.mem_zipIdx (List.mem_filter.mp n).1).2.2
  rw [hx,hy]

/-- Match losses to original booking indices, falling back to the scheduled stop. -/
def traceDurations (trace : List (Frame T)) :=
  playedDurations (requests bus bookings) trace

theorem traceDurations_order (trace : List (Frame T)) :
    (traceDurations bus bookings trace).map Prod.fst = requests bus bookings := by
  simp [traceDurations,playedDurations,List.map_map,Function.comp_def]

section Trace
variable (trace : List (Frame T))
  (valid : ∀ f ∈ trace, ∀ v ∈ f.lost, v ∈ requests bus bookings ∧ v.slot.active f.tick)
include valid

private theorem cut_iff (v : Voice T) (m : v ∈ requests bus bookings) (f : Frame T)
    (h : f ∈ trace) :
    f.lost.any (fun w => w.index == v.index) ↔ v ∈ f.lost := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w,mem,eq⟩
    have src := valid f h w mem
    exact (index_unique bus bookings src.1 m (beq_iff_eq.mp eq)) ▸ mem
  · exact fun lost => ⟨v,lost,by simp⟩

/-- A duration ends at the scheduled stop or at the first frame that drops the voice. -/
theorem traceDuration_spec {v : Voice T} {n : Nat} (m : (v,n) ∈ traceDurations bus bookings trace) :
    v ∈ requests bus bookings ∧ n ≤ v.slot.stop - v.slot.start ∧
    ((n = v.slot.stop - v.slot.start ∧ ∀ f ∈ trace, v ∉ f.lost) ∨
      ∃ f ∈ trace, v ∈ f.lost ∧ f.tick = v.slot.start + n ∧ f.tick < v.slot.stop) := by
  obtain ⟨w,mem,eq⟩ := List.mem_map.mp m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  rw [lookup_cuts]
  refine ⟨mem,?_⟩
  cases h : trace.find? (fun f => f.lost.any (fun v => v.index == w.index)) with
  | none =>
    refine ⟨Nat.le_refl _,.inl ⟨rfl,?_⟩⟩
    intro f seen lost
    exact List.find?_eq_none.mp h f seen ((cut_iff bus bookings trace valid w mem f seen).mpr lost)
  | some f =>
    have seen := List.mem_of_find?_eq_some h
    have found := List.find?_some h
    have lost := (cut_iff bus bookings trace valid w mem f seen).mp found
    have live := (valid f seen w lost).2
    simp [Window.active] at live
    simp only [Option.map_some,Option.getD_some]
    exact ⟨by omega,.inr ⟨f,seen,lost,by omega,live.2⟩⟩


end Trace

/-- A duration ends at the scheduled stop or at the unique frame that drops the voice. -/
theorem duration_spec {v : Voice T} {n : Nat} (m : (v,n) ∈ pool.durations bus bookings) :
    v ∈ requests bus bookings ∧ n ≤ v.slot.stop - v.slot.start ∧
    ((n = v.slot.stop - v.slot.start ∧ ∀ f ∈ pool.frames bus bookings, v ∉ f.lost) ∨
      ∃ f ∈ pool.frames bus bookings, v ∈ f.lost ∧ f.tick = v.slot.start + n ∧ f.tick < v.slot.stop) :=
  traceDuration_spec bus bookings _ (fun f h w lost =>
    (pool.frames_valid bus bookings f h).2.2.2.1 w (List.mem_append_right _ lost)) m

section PlaybackTrace
variable {trace : List (Frame T)}
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace)
include path

theorem Follows.snapshot_iff (v : Voice T) (m : v ∈ requests bus bookings) (tick : Nat) :
    v ∈ snapshot trace tick ↔ v.slot.active tick ∧
      ∀ f ∈ trace, f.tick ≤ tick → v ∉ f.lost := by
  obtain ⟨distinct,order⟩ := path.distinct (unique bus bookings) (by simp) (by simp) (times_sorted _)
  constructor
  · intro h
    obtain ⟨playing,live⟩ := List.mem_filter.mp h
    refine ⟨live,?_⟩
    rw [List.findRev?_eq_find?_reverse] at playing
    cases hit : trace.reverse.find? (fun x => x.tick ≤ tick) with
    | none => simp [hit] at playing
    | some g =>
      simp [hit] at playing
      have gm := List.mem_reverse.mp (List.mem_of_find?_eq_some hit)
      obtain ⟨_,after,before,eq,late⟩ := List.find?_eq_some_iff_append.mp hit
      have seq := congrArg List.reverse eq
      simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,
        List.singleton_append] at seq
      rw [seq,List.pairwise_append] at order
      intro f fm le lost
      rw [seq] at fm
      rcases List.mem_append.mp fm with old | rest
      · exact (order.2.2 f old g (by simp)).2 v lost (List.mem_append_left _ playing)
      · rcases List.mem_cons.mp rest with rfl | tail
        · have nd := distinct _ gm
          exact (List.nodup_append.mp nd).2.2 _ playing _ lost rfl
        · have := late f (List.mem_reverse.mp tail)
          simp at this
          omega
  · rintro ⟨live,safe⟩
    exact List.mem_filter.mpr ⟨path.survives tick (times_sorted _) v m live
      (.inr ((mem_times ..).mpr ⟨v,m,rfl⟩)) safe,live⟩

/-- Each reported duration describes the exact half-open playback interval. -/
theorem Follows.duration_iff
    {v : Voice T} {n : Nat} (m : (v,n) ∈ traceDurations bus bookings trace)
    (tick : Nat) :
    v ∈ snapshot trace tick ↔ v.slot.start ≤ tick ∧ tick < v.slot.start + n := by
  obtain ⟨mem,_,outcome⟩ := traceDuration_spec bus bookings trace
    (fun f h w lost => path.source (by simp) f h w (List.mem_append_right _ lost)) m
  rw [path.snapshot_iff bus bookings v mem]
  simp only [Window.active,Bool.and_eq_true,decide_eq_true_eq]
  rcases outcome with ⟨rfl,full⟩ | ⟨f,seen,lost,stop,bound⟩
  · have := v.slot.ordered
    exact ⟨fun h => by omega,fun h => ⟨by omega,fun g mg _ => full g mg⟩⟩
  · constructor
    · rintro ⟨live,safe⟩
      have : ¬f.tick ≤ tick := fun le => safe f seen le lost
      omega
    · intro live
      refine ⟨by omega,?_⟩
      intro g mg le gone
      let r := fun a b : Frame T => v ∈ a.lost → v ∈ b.lost → a.tick = b.tick
      have order := (path.distinct (unique bus bookings) (by simp) (by simp) (times_sorted _)).2
      have fw : trace.Pairwise r := order.imp fun h x y =>
        False.elim (h.2 v x (List.mem_append_right _ y))
      have bw : trace.Pairwise (flip r) := order.imp fun h y x =>
        False.elim (h.2 v x (List.mem_append_right _ y))
      have eq := List.Pairwise.forall_of_forall_of_flip (fun _ _ _ _ => rfl)
        fw bw seen mg lost gone
      omega

end PlaybackTrace

theorem playingAt_iff (v : Voice T) (m : v ∈ requests bus bookings) (tick : Nat) :
    v ∈ pool.playingAt bus bookings tick ↔ v.slot.active tick ∧
      ∀ f ∈ pool.frames bus bookings, f.tick ≤ tick → v ∉ f.lost :=
  (pool.follows_frames bus bookings).snapshot_iff bus bookings v m tick

/-- Each reported duration describes the exact half-open playback interval. -/
theorem duration_iff {v : Voice T} {n : Nat} (m : (v,n) ∈ pool.durations bus bookings)
    (tick : Nat) :
    v ∈ pool.playingAt bus bookings tick ↔ v.slot.start ≤ tick ∧ tick < v.slot.start + n :=
  (pool.follows_frames bus bookings).duration_iff bus bookings m tick

theorem durations_order :
    (pool.durations bus bookings).map Prod.fst = requests bus bookings := by
  simp [durations,playedDurations,List.map_map,Function.comp_def]

variable (need : Voice T → Nat)

/-- Each booking plays continuously from its start for the requested number of ticks. -/
def Meets : Prop :=
  ∀ v ∈ requests bus bookings, ∀ tick, v.slot.start ≤ tick → tick < v.slot.start + need v →
    v ∈ pool.playingAt bus bookings tick

/-- Return the occurrences that fell short, paired with their actual durations. -/
def shortfalls :=
  (pool.durations bus bookings).filter fun (v,n) => n < need v

theorem Follows.shortfalls_empty_iff {trace : List (Frame T)}
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace) :
    ((traceDurations bus bookings trace).filter fun (v,n) => n < need v) = [] ↔
      ∀ v ∈ requests bus bookings, ∀ t, v.slot.start ≤ t → t < v.slot.start + need v →
        v ∈ snapshot trace t := by
  rw [List.filter_eq_nil_iff]
  constructor
  · intro ok v m t lo hi
    rw [← traceDurations_order bus bookings trace] at m
    obtain ⟨⟨w,n⟩,seen,eq⟩ := List.mem_map.mp m
    change w = v at eq
    subst w
    have bound := ok _ seen
    simp at bound
    exact (path.duration_iff bus bookings seen t).mpr ⟨lo,by omega⟩
  · rintro ok ⟨v,n⟩ m
    simp
    have src : v ∈ requests bus bookings := by
      rw [← traceDurations_order bus bookings trace]
      exact List.mem_map.mpr ⟨_,m,rfl⟩
    apply Nat.le_of_not_gt
    intro tooShort
    have heard := ok v src (v.slot.start+n) (by omega) (by omega)
    have := (path.duration_iff bus bookings m _).mp heard
    omega

theorem shortfalls_empty_iff : pool.shortfalls bus bookings need = [] ↔
    pool.Meets bus bookings need :=
  (pool.follows_frames bus bookings).shortfalls_empty_iff bus bookings need

private def Fits := ∀ v ∈ requests bus bookings, need v ≤ v.slot.stop - v.slot.start

private theorem fits_of_meets (ok : pool.Meets bus bookings need) : Fits bus bookings need := by
  intro v m
  apply Nat.le_of_not_gt
  intro long
  have ordered := v.slot.ordered
  have heard := ok v m v.slot.stop (by omega) (by omega)
  have := (pool.playingAt_iff bus bookings v m _).mp heard
  simp [Window.active] at this

-- Only early losses can violate a feasible prefix requirement.
private def protectedFrames (trace : List (Frame T)) :=
  trace.all fun f => f.lost.all fun v => v.slot.start + need v ≤ f.tick

private theorem protected_iff (fits : Fits bus bookings need) :
    protectedFrames need (pool.frames bus bookings) ↔ pool.Meets bus bookings need := by
  simp only [protectedFrames,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro ok v m t lo hi
    have duration := fits v m
    have := v.slot.ordered
    apply (pool.playingAt_iff bus bookings v m t).mpr
    refine ⟨by simp [Window.active]; omega,?_⟩
    intro f seen le lost
    have bound := ok f seen v lost
    omega
  · intro ok f seen v lost
    have src := (pool.frames_valid bus bookings f seen).2.2.2.1 v
      (List.mem_append_right _ lost)
    apply Nat.le_of_not_gt
    intro early
    have lo : v.slot.start ≤ f.tick := (show v.slot.start ≤ f.tick ∧ f.tick < v.slot.stop by simpa [Window.active] using src.2).1
    have heard := ok v src.1 f.tick lo early
    exact ((pool.playingAt_iff bus bookings v src.1 f.tick).mp heard).2 f seen (Nat.le_refl _) lost

private theorem meets_peak (priority : T → Nat) (fits : Fits bus bookings need) :
    (VoicePool.mk (required bus bookings) priority).Meets bus bookings need := by
  have safe := (required_iff bus bookings _ priority).mp (Nat.le_refl _)
  rw [firstLoss_eq,List.find?_eq_none] at safe
  apply (protected_iff _ bus bookings need fits).mp
  apply List.all_eq_true.mpr
  intro f m
  have empty : f.lost = [] := by simpa using safe f m
  simp [empty]

private theorem full_bound (priority : T → Nat) (fits : Fits bus bookings need)
    (full : (requests bus bookings).all (fun v => v.slot.stop - v.slot.start ≤ need v))
    (k : Nat) (ok : (VoicePool.mk k priority).Meets bus bookings need) :
    required bus bookings ≤ k := by
  let p := VoicePool.mk k priority
  rw [required_iff bus bookings k priority,firstLoss_eq,List.find?_eq_none]
  intro f m
  have protectedAll := (protected_iff p bus bookings need fits).mpr ok
  have all := List.all_eq_true.mp protectedAll f m
  have empty : f.lost = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v lost
    obtain ⟨mem,active⟩ := (p.frames_valid bus bookings f m).2.2.2.1 v (List.mem_append_right _ lost)
    have long := List.all_eq_true.mp full v mem
    have enough := List.all_eq_true.mp all v lost
    simp [Window.active] at active long enough
    omega
  simp [empty]

/-- Find the fewest voices for a fixed priority policy and per-occurrence minimums.
An error identifies the first request longer than its booking. -/
def minimumFor (priority : T → Nat) : Except (Voice T) Nat :=
  let vs := requests bus bookings
  match vs.find? (fun v => v.slot.stop - v.slot.start < need v) with
  | some v => .error v
  | none =>
    if vs.all (fun v => v.slot.stop - v.slot.start ≤ need v) then .ok (required bus bookings) else
    let schedule := index vs
    let peak := required bus bookings
    let passes := fun n => protectedFrames need (schedule.frames ⟨n,priority⟩)
    .ok (((List.range peak).find? passes).getD peak)

theorem minimumFor_spec (priority : T → Nat) :
    match minimumFor bus bookings need priority with
    | .error v => v ∈ requests bus bookings ∧ v.slot.stop - v.slot.start < need v ∧
        ∀ n, ¬ (VoicePool.mk n priority).Meets bus bookings need
    | .ok n => (VoicePool.mk n priority).Meets bus bookings need ∧
        ∀ k, (VoicePool.mk k priority).Meets bus bookings need → n ≤ k := by
  unfold minimumFor
  dsimp only
  cases found : (requests bus bookings).find? (fun v => v.slot.stop - v.slot.start < need v) with
  | some v =>
    have wrong := List.find?_some found
    have bad := of_decide_eq_true wrong
    have mem := List.mem_of_find?_eq_some found
    exact ⟨mem,bad,fun n ok => Nat.not_lt_of_ge (fits_of_meets _ _ _ _ ok v mem) bad⟩
  | none =>
    have fits : Fits bus bookings need := by
      intro v m
      simpa using List.find?_eq_none.mp found v m
    by_cases full : (requests bus bookings).all (fun v => v.slot.stop - v.slot.start ≤ need v)
    · simp only [full,ite_true]
      exact ⟨meets_peak bus bookings need priority fits,full_bound bus bookings need priority fits full⟩
    simp only [full]
    let passes := fun n => protectedFrames need ((prepare bus bookings).frames ⟨n,priority⟩)
    have pass (n) : passes n ↔ (VoicePool.mk n priority).Meets bus bookings need :=
      protected_iff _ _ _ _ fits
    change (VoicePool.mk (((List.range (required bus bookings)).find? passes).getD
      (required bus bookings)) priority).Meets bus bookings need ∧
        ∀ k, (VoicePool.mk k priority).Meets bus bookings need →
          ((List.range (required bus bookings)).find? passes).getD (required bus bookings) ≤ k
    cases h : (List.range (required bus bookings)).find? passes with
    | none =>
      refine ⟨meets_peak bus bookings need priority fits,fun k ok => ?_⟩
      exact Nat.le_of_not_gt fun lt =>
        List.find?_eq_none.mp h k (List.mem_range.mpr lt) ((pass k).mpr ok)
    | some n =>
      have bound := List.mem_range.mp (List.mem_of_find?_eq_some h)
      obtain ⟨hit,before,after,eq,miss⟩ := List.find?_eq_some_iff_append.mp h
      refine ⟨(pass n).mp hit,fun k ok => ?_⟩
      change n ≤ k
      apply Nat.le_of_not_gt
      intro lt
      have mem := List.mem_range.mpr (Nat.lt_trans lt bound)
      have order := List.pairwise_lt_range (n := required bus bookings)
      rw [eq] at mem order
      rcases List.mem_append.mp mem with earlier | rest
      · have no := miss k earlier
        simp [(pass k).mpr ok] at no
      · rcases List.mem_cons.mp rest with same | later
        · omega
        · have := (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 k later
          omega

variable (weight : Voice T → Nat)

private def lossScore (need weight : Voice T → Nat) (played : List (Voice T × Nat)) :=
  ((played.filter fun (v,n) => n < need v).map fun (v,n) => weight v * (need v - n)).sum

/-- Charge for each missing tick of requested playback. A weight of zero
exempts an occurrence from the score without removing it from the bus. -/
def shortfallCost : Nat :=
  lossScore need weight (pool.durations bus bookings)

theorem shortfallCost_eq :
    pool.shortfallCost bus bookings need weight =
      ((pool.shortfalls bus bookings need).map fun (v,n) => weight v * (need v - n)).sum := rfl

theorem shortfallCost_zero_iff (positive : ∀ v ∈ requests bus bookings, 0 < weight v) :
    pool.shortfallCost bus bookings need weight = 0 ↔ pool.Meets bus bookings need := by
  rw [shortfallCost_eq,← shortfalls_empty_iff]
  cases h : pool.shortfalls bus bookings need with
  | nil => simp
  | cons x xs =>
    obtain ⟨v,n⟩ := x
    have mem : (v,n) ∈ pool.shortfalls bus bookings need := by rw [h]; simp
    obtain ⟨played,lt⟩ := List.mem_filter.mp mem
    have pos := positive v (pool.duration_spec bus bookings played).1
    have missing : n < need v := of_decide_eq_true lt
    have fee := Nat.mul_pos pos (Nat.sub_pos_of_lt missing)
    simp only [List.map_cons,List.sum_cons]
    exact iff_of_false (by omega) (by simp)

variable {P : Type} (limit : Nat) (policies : List P) (priority : P → T → Nat)

/-- Compare named priority policies at a fixed voice limit. Index starts once,
score each policy once and take the first minimum in input order. -/
def bestPriority : Option (P × Nat) :=
  let play := prepareDurations bus bookings
  (policies.map fun p =>
    (p,lossScore need weight (play ⟨limit,priority p⟩))).minOn? Prod.snd

theorem bestPriority_spec :
    let score := fun p => (VoicePool.mk limit (priority p)).shortfallCost bus bookings need weight
    match bestPriority bus bookings need weight limit policies priority with
    | none => policies = []
    | some (p,total) => p ∈ policies ∧ total = score p ∧ ∀ q ∈ policies, total ≤ score q := by
  intro score
  let entries := policies.map fun p => (p,score p)
  change match entries.minOn? Prod.snd with
    | none => policies = []
    | some (p,total) => p ∈ policies ∧ total = score p ∧ ∀ q ∈ policies, total ≤ score q
  rw [List.minOn?_eq_ite]
  by_cases h : entries ≠ []
  · rw [dite_eq_left h]
    have m : entries.minOn Prod.snd h ∈ entries := List.minOn_mem
    obtain ⟨p,mem,eq⟩ := List.mem_map.mp m
    rw [← eq]
    refine ⟨mem,rfl,?_⟩
    intro q mq
    have best := List.apply_minOn_le_of_mem (f := Prod.snd)
      (show (q,score q) ∈ entries from List.mem_map_of_mem mq)
    rw [← eq] at best
    exact best
  · rw [dite_eq_right h]
    simpa [entries] using h

theorem traceDurations_full {trace : List (Frame T)} (clean : ∀ f ∈ trace, f.lost = []) :
    traceDurations bus bookings trace =
      (requests bus bookings).map fun v => (v,v.slot.stop - v.slot.start) := by
  unfold traceDurations playedDurations
  apply List.map_congr_left
  intro v _
  have miss : trace.find? (fun f => f.lost.any (fun w => w.index == v.index)) = none :=
    List.find?_eq_none.mpr fun f mem => by simp [clean f mem]
  simp [lookup_cuts,miss]

/-- Once every request fits, all higher limits give the same durations. -/
theorem durations_full (enough : required bus bookings ≤ pool.limit) :
    pool.durations bus bookings =
      (requests bus bookings).map fun v => (v,v.slot.stop - v.slot.start) := by
  have no := (pool.firstLoss_none_iff bus bookings).mpr enough
  rw [firstLoss_eq] at no
  apply traceDurations_full bus bookings (trace := pool.frames bus bookings)
  intro f mem
  simpa using List.find?_eq_none.mp no f mem

variable (policy : T → Nat) (test : List (Voice T × Nat) → Bool)

/-- Find the first passing size even for a nonmonotone duration check.
Above peak demand the duration list cannot change. -/
def leastForDurations : Option Nat :=
  let play := prepareDurations bus bookings
  (List.range (required bus bookings + 1)).find? fun k => test (play ⟨k,policy⟩)

/-- A check that stabilizes at peak demand can be decided by testing
capacities through the peak, even if it fails again after a success. -/
theorem leastThroughPeak (peak : Nat) (passes : Nat → Bool)
    (stable : ∀ k, peak ≤ k → passes peak = passes k) :
    match (List.range (peak + 1)).find? passes with
    | none => ∀ k, ¬ passes k
    | some n => passes n ∧ ∀ k, passes k → n ≤ k := by
  cases h : (List.range (peak + 1)).find? passes with
  | none =>
    intro k ok
    have miss := List.find?_eq_none.mp h (min k peak) (List.mem_range.mpr (by omega))
    apply miss
    by_cases small : k ≤ peak
    · rwa [Nat.min_eq_left small]
    rw [Nat.min_eq_right (by omega)]
    rwa [stable k (by omega)]
  | some n =>
    have bound := List.mem_range.mp (List.mem_of_find?_eq_some h)
    obtain ⟨hit,before,after,eq,miss⟩ := List.find?_eq_some_iff_append.mp h
    refine ⟨hit,fun k ok => ?_⟩
    apply Nat.le_of_not_gt
    intro lt
    have mem := List.mem_range.mpr (Nat.lt_trans lt bound)
    have sorted := List.pairwise_lt_range (n := peak + 1)
    rw [eq,List.mem_append] at mem
    rw [eq] at sorted
    rcases mem with earlier | rest
    · have := miss k earlier; simp [ok] at this
    rcases List.mem_cons.mp rest with same | later
    · omega
    · have := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 k later
      omega

theorem leastForDurations_spec :
    let passes := fun k => test ((VoicePool.mk k policy).durations bus bookings)
    match leastForDurations bus bookings policy test with
    | none => ∀ k, ¬ passes k
    | some n => passes n ∧ ∀ k, passes k → n ≤ k := by
  intro passes
  apply leastThroughPeak (required bus bookings) passes
  intro k le
  unfold passes
  rw [durations_full _ _ _ (Nat.le_refl _),durations_full _ _ _ le]

end VoicePool
end Gamelib
