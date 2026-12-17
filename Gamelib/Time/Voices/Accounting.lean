import Gamelib.Time.Voices.Trace
import Gamelib.Core.Grouping.Ordered
import Std.Data.TreeMap

/-! Track arrivals, survivors and losses independently of the priority policy. -/

namespace Gamelib.VoicePool

variable {I T : Type}

/-- Group voices by start tick in input order within each group. -/
def startBatches (vs : List (Voice T)) := groupByKey (fun v => v.slot.start) vs

/-- Distinct start ticks in ascending order. -/
def times (vs : List (Voice T)) := (startBatches vs).keys

theorem mem_times (vs : List (Voice T)) (t : Nat) :
    t ∈ times vs ↔ ∃ v ∈ vs, v.slot.start = t := by
  rw [times,Std.TreeMap.mem_keys,startBatches,mem_groupByKey]

theorem times_sorted (vs : List (Voice T)) : (times vs).Pairwise (· < ·) :=
  (Std.TreeMap.ordered_keys (t := startBatches vs)).imp fun h => Nat.compare_eq_lt.mp h

variable [DecidableEq I] (bus : I) (bookings : List (Booking I T))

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

theorem distinct (nd : vs.Nodup) (live : active.Nodup)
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

section PlaybackTrace
variable {trace : List (Frame T)}
    (path : Follows (requests bus bookings) [] (times (requests bus bookings)) trace)
include path

/-- A snapshot contains each surviving request at most once. -/
theorem Follows.snapshot_valid (tick : Nat) :
    (snapshot trace tick).Nodup ∧ snapshot trace tick ⊆ requests bus bookings := by
  unfold snapshot
  rw [List.findRev?_eq_find?_reverse]
  cases hit : trace.reverse.find? (fun x => x.tick ≤ tick) with
  | none => simp
  | some f =>
    have mem := List.mem_reverse.mp (List.mem_of_find?_eq_some hit)
    have nd := (path.distinct (requests_nodup bus bookings) (by simp) (by simp)
      (times_sorted _)).1 f mem
    have unique := nd.sublist (List.sublist_append_left _ _)
    refine ⟨unique.filter _,?_⟩
    intro v seen
    exact (path.source (by simp) f mem v
      (List.mem_append_left _ (List.mem_filter.mp seen).1)).1

theorem Follows.snapshot_iff (v : Voice T) (m : v ∈ requests bus bookings) (tick : Nat) :
    v ∈ snapshot trace tick ↔ v.slot.active tick ∧
      ∀ f ∈ trace, f.tick ≤ tick → v ∉ f.lost := by
  obtain ⟨distinct,order⟩ := path.distinct (requests_nodup bus bookings) (by simp) (by simp) (times_sorted _)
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

end PlaybackTrace

/-- Compare decisions at every tick, ignoring order within each of the two lists.
Repeated occurrences retain their booking indices and multiplicity. -/
def SameAllocation : List (Frame T) → List (Frame T) → Prop
  | [], [] => True
  | e :: es, f :: fs => e.tick = f.tick ∧ e.playing.Perm f.playing ∧
      e.lost.Perm f.lost ∧ SameAllocation es fs
  | _, _ => False

private theorem transfer {vs active other : List (Voice T)} {ts : List Nat}
    {reference trace : List (Frame T)} (path : Follows vs active ts reference)
    (prev : active.Perm other) (same : SameAllocation reference trace) :
    Follows vs other ts trace := by
  induction path generalizing other trace with
  | nil =>
    cases trace with
    | nil => exact .nil
    | cons => contradiction
  | @cons active t ts playing lost rest account tail ih =>
    cases trace with
    | nil => contradiction
    | cons f fs =>
      obtain ⟨tick,now,dropped⟩ := f
      obtain ⟨rfl,kept,removed,next⟩ := same
      apply Follows.cons _ (ih kept next)
      exact (kept.append removed).symm.trans (account.trans
        ((prev.filter _).append (List.Perm.refl _)))

theorem SameAllocation.follows {vs active : List (Voice T)} {ts : List Nat}
    {reference trace : List (Frame T)} (same : SameAllocation reference trace)
    (path : Follows vs active ts reference) : Follows vs active ts trace :=
  transfer path (List.Perm.refl _) same

private theorem lastPlaying {reference trace : List (Frame T)}
    (same : SameAllocation reference trace) (tick : Nat) {xs ys : List (Voice T)}
    (prev : xs.Perm ys) :
    (lastActive reference tick xs).Perm (lastActive trace tick ys) := by
  induction reference generalizing trace xs ys with
  | nil =>
    cases trace with
    | nil => exact prev
    | cons => contradiction
  | cons e es ih =>
    cases trace with
    | nil => contradiction
    | cons f fs =>
      obtain ⟨eq,kept,_,next⟩ := same
      rw [last_cons,last_cons,eq]
      exact ih next (by split <;> assumption)

/-- Reordering the lists in a recording preserves the voices heard at every tick. -/
theorem SameAllocation.snapshot_perm {reference trace : List (Frame T)}
    (same : SameAllocation reference trace) (tick : Nat) :
    (snapshot reference tick).Perm (snapshot trace tick) :=
  (lastPlaying same tick (List.Perm.refl [])).filter _

end Gamelib.VoicePool
