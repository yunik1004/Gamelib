import Gamelib.Time.Voices.Accounting
import Gamelib.Core.Grouping.Ordered
import Std.Data.TreeMap

/-! Schedule voices by priority and locate the first loss. -/

namespace Gamelib.VoicePool

variable {I T : Type}

variable (pool : VoicePool T)

private def ahead (a b : Voice T) := decide (pool.priority b.task ≤ pool.priority a.task)

private def arrivals (vs : List (Voice T)) (t : Nat) :=
  vs.filter fun v => v.slot.start == t

private theorem lookup_batches (vs : List (Voice T)) :
    (fun t => (startBatches vs).getD t []) = arrivals vs := by
  funext t
  exact groupByKey_lookup (fun v => v.slot.start) vs t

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

/-- A bus schedule indexed once for comparisons across pool sizes and priorities. -/
structure Prepared (Task : Type) where
  private mk ::
  private ticks : List Nat
  private starts : Nat → List (Voice Task)

/-- Group an existing request list by start tick. Preserve input order within a tick. -/
def prepareRequests (vs : List (Voice T)) : Prepared T :=
  match vs with
  | [] => ⟨[],fun _ => []⟩
  | v :: rest =>
    if rest.all (fun w => w.slot.start == v.slot.start) then
      ⟨[v.slot.start],fun t => if t == v.slot.start then vs else []⟩
    else
      let table := startBatches vs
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
    prepareRequests vs = ⟨times vs,arrivals vs⟩ := by
  cases vs with
  | nil => rfl
  | cons v rest =>
    unfold prepareRequests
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

def prepare : Prepared T := prepareRequests (requests bus bookings)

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

def playingAt (tick : Nat) := snapshot (pool.frames bus bookings) tick

/-- Schedule once and retain the result for repeated playback queries. -/
def playbackIndex : PlaybackIndex T := indexTrace (pool.frames bus bookings)

@[simp] theorem playbackIndex_snapshot (tick : Nat) :
    (pool.playbackIndex bus bookings).snapshot tick = pool.playingAt bus bookings tick :=
  indexTrace_snapshot ..

theorem prepared_ticks :
    (prepare bus bookings).arrivalsAtTicks =
      (times (requests bus bookings)).map (fun t =>
        (t,(requests bus bookings).filter fun v => v.slot.start == t)) := by
  unfold prepare
  rw [index_eq]
  rfl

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
    exact (pool.run_spec _ [] _ (requests_nodup bus bookings) (by simp) (by simp) (by simp)
      (times_sorted _)) f h

theorem no_resumption :
    (pool.frames bus bookings).Pairwise (fun f g =>
      f.tick < g.tick ∧ ∀ v ∈ f.lost, v ∉ g.playing ++ g.lost) :=
  ((pool.follows_frames bus bookings).distinct (requests_nodup bus bookings) (by simp) (by simp)
    (times_sorted _)).2

theorem playingAt_bound (tick : Nat) : (pool.playingAt bus bookings tick).length ≤ pool.limit := by
  unfold playingAt snapshot
  rw [List.findRev?_eq_find?_reverse]
  cases h : List.find? _ _ with
  | none => simp
  | some f =>
    have m := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
    exact Nat.le_trans (List.length_filter_le _ _) (pool.frames_valid bus bookings f m).1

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
    if f.lost.isEmpty then (prepareRequests vs).firstLoss pool else some f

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

end Gamelib.VoicePool
