import Std.Data.HashMap
import Gamelib.Presentation.Animation
import Gamelib.Time.Tracks

namespace Gamelib.Animation.Clip
variable {P E : Type} (c : Clip P)

/-- Validate every local marker once. On failure report all out-of-range entries. -/
def markers (xs : Timeline Nat E) :
    Except (Timeline Nat E) (Timeline (Fin c.duration) E) :=
  if h : ∀ x ∈ xs, x.atTime < c.duration then
    .ok (xs.attach.map fun x => ⟨⟨x.val.atTime,h x.val x.property⟩,x.val.event⟩)
  else .error (xs.filter fun x => c.duration ≤ x.atTime)

theorem markers_spec (xs : Timeline Nat E) :
    match c.markers xs with
    | .ok ms => (∀ x ∈ xs, x.atTime < c.duration) ∧
        ms.map (fun x => Timed.mk x.atTime.val x.event) = xs
    | .error bad => bad ≠ [] ∧ bad = xs.filter fun x => c.duration ≤ x.atTime := by
  unfold markers
  by_cases h : ∀ x ∈ xs, x.atTime < c.duration
  · rw [dite_eq_left h]
    exact ⟨h,by simp [List.map_map,Function.comp_def]⟩
  · rw [dite_eq_right h]
    refine ⟨fun empty => h ?_,rfl⟩
    simpa [List.filter_eq_nil_iff] using empty

end Gamelib.Animation.Clip

namespace Gamelib.Animation.Layer
variable {J E : Type} (l : Layer J)

private def endTick :=
  let stop := min l.slot.stop (l.cut.getD l.slot.stop)
  if l.looping then stop else min stop (l.slot.start+l.clip.duration)

private theorem at_marker (t : Nat) (k : Fin l.clip.duration) :
    l.localTick t = some k ↔ t < l.endTick ∧
      ∃ i : Nat, t = l.slot.start + k.val + i*l.clip.duration := by
  let d := l.clip.duration
  have small := k.isLt
  have phase : (∃ i : Nat, t = l.slot.start + k.val + i*d) ↔
      l.slot.start ≤ t ∧ (t-l.slot.start)%d = k.val := by
    constructor
    · rintro ⟨i,rfl⟩
      rw [Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt small]
      exact ⟨by omega,rfl⟩
    · rintro ⟨le,h⟩
      refine ⟨(t-l.slot.start)/d,?_⟩
      have eq := Nat.mod_add_div (t-l.slot.start) d
      rw [Nat.mul_comm d] at eq
      omega
  rw [phase]
  have once (h : t < l.slot.start + d) : (t-l.slot.start)%d = t-l.slot.start :=
    Nat.mod_eq_of_lt (by have := l.clip.positive; unfold d at *; omega)
  simp only [localTick,endTick,Window.active,Bool.and_eq_true,decide_eq_true_eq]
  cases l.cut <;> cases l.looping <;>
    simp [Fin.ext_iff] <;> grind

private theorem before_due (c : Cycle) (t i : Nat) (eq : t = c.due i) : c.before t = i := by
  have hi := c.lt_before i t
  have lo := c.lt_before (i-1) t
  have prior : i ≠ 0 → c.due (i-1) < t := by
    intro ne
    simpa [Nat.sub_add_cancel (show 1 ≤ i by omega),eq] using c.later (i-1)
  omega

open scoped Classical in
private theorem filter_due (c : Cycle) (w : Window) (t : Nat) :
    ((c.indices w).filter fun i => c.due i == t) =
      if w.active t ∧ ∃ i, t = c.due i then [c.before t] else [] := by
  split
  · rename_i h
    obtain ⟨on,i,eq⟩ := h
    rw [before_due c t i eq]
    have mem := (c.mem_indices w i).mpr (eq ▸ on)
    have unique : (c.indices w).Nodup := List.nodup_range'
    generalize c.indices w = xs at mem unique ⊢
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
      rw [List.filter_cons]
      split
      · rename_i hit
        have same : a = i := (before_due c t a (eq_of_beq hit).symm).symm.trans (before_due c t i eq)
        subst a
        rw [List.filter_eq_nil_iff.mpr]
        intro b m test
        have same : b = i := (before_due c t b (eq_of_beq test).symm).symm.trans (before_due c t i eq)
        exact fresh (same ▸ m)
      · apply ih _ rest
        simp at *
        grind
  · apply List.filter_eq_nil_iff.mpr
    intro i mem hit
    have := (c.mem_indices w i).mp mem
    simp at hit
    grind

private def emit (start stop : Nat) (m : Timed (Fin l.clip.duration) E) : Timeline Nat E :=
  let last := min stop l.endTick
  if h : start < last then
    let c : Cycle := ⟨l.slot.start + m.atTime.val,l.clip.duration,l.clip.positive⟩
    (c.indices ⟨start,last,h⟩).map fun i => ⟨c.due i,m.event⟩
  else []

private theorem emit_at (start stop t : Nat) (m : Timed (Fin l.clip.duration) E) :
    (l.emit start stop m).filter (·.atTime == t) =
      if start ≤ t ∧ t < stop ∧ l.localTick t = some m.atTime then [⟨t,m.event⟩] else [] := by
  classical
  simp only [at_marker]
  unfold emit
  dsimp only
  split
  · rename_i h
    let c : Cycle := ⟨l.slot.start + m.atTime.val,l.clip.duration,l.clip.positive⟩
    let w : Window := ⟨start,min stop l.endTick,h⟩
    rw [List.filter_map]
    simp only [Function.comp_def,filter_due]
    have eq : (w.active t ∧ ∃ i, t = c.due i) ↔
        start ≤ t ∧ t < stop ∧ t < l.endTick ∧
          ∃ i, t = l.slot.start + m.atTime.val + i*l.clip.duration := by
      simp [w,Window.active,c,Cycle.due,and_assoc,
        show t < min stop l.endTick ↔ t < stop ∧ t < l.endTick by omega]
    split
    · rename_i yes
      rw [ite_eq_left (eq.mp yes)]
      obtain ⟨_,i,hit⟩ := yes
      have due : c.due (c.before t) = t := by
        rw [before_due c t i hit]
        exact hit.symm
      exact congrArg (fun x => [Timed.mk x m.event]) due
    · rename_i no
      rw [ite_eq_right (mt eq.mpr no)]
      rfl
  · simp only [List.filter_nil]
    rw [ite_eq_right (by intro bad; omega)]

/-- Emit markers in [start, stop) in global tick order. Ties retain declaration
order. A cut suppresses its own tick. Pose masks and weight do not gate events. -/
def events (markers : Timeline (Fin l.clip.duration) E) (start stop : Nat) : Timeline Nat E :=
  (markers.flatMap (l.emit start stop)).mergeSort Timed.noLater

theorem events_ordered (markers : Timeline (Fin l.clip.duration) E) (start stop : Nat) :
    (l.events markers start stop).Pairwise (fun a b => a.atTime ≤ b.atTime) :=
  Timed.sort_ordered _

private theorem sorted_at {M : Type} (markers : Timeline M E)
    (emitOne : Timed M E → Timeline Nat E) (start stop t : Nat) (hit : M → Bool)
    (spec : ∀ m, (emitOne m).filter (·.atTime == t) =
      if start ≤ t ∧ t < stop ∧ hit m.atTime then [⟨t,m.event⟩] else []) :
    ((markers.flatMap emitOne).mergeSort Timed.noLater).filter (·.atTime == t) =
      if start ≤ t ∧ t < stop then
        (markers.filter fun m => hit m.atTime).map fun m => ⟨t,m.event⟩
      else [] := by
  rw [Timed.filter_sort,List.filter_flatMap]
  simp only [spec]
  have eq :
      (markers.flatMap fun m => if start ≤ t ∧ t < stop ∧ hit m.atTime
        then [Timed.mk t m.event] else []) =
        if start ≤ t ∧ t < stop then
          (markers.filter fun m => hit m.atTime).map fun m => ⟨t,m.event⟩
        else [] := by
    induction markers with
    | nil => simp
    | cons m ms ih =>
      rw [List.flatMap_cons,ih,List.filter_cons]
      split <;> split <;> simp_all <;> grind
  rw [eq]
  split
  · apply List.mergeSort_of_pairwise
    rw [List.pairwise_map]
    exact List.pairwise_of_forall_mem_list fun _ _ _ _ => by simp [Timed.noLater]
  · simp

theorem events_at (markers : Timeline (Fin l.clip.duration) E) (start stop t : Nat) :
    (l.events markers start stop).filter (·.atTime == t) =
      if start ≤ t ∧ t < stop then
        (markers.filter fun m => l.localTick t == some m.atTime).map fun m => ⟨t,m.event⟩
      else [] := by
  apply sorted_at markers (l.emit start stop) start stop t (fun k => l.localTick t == some k)
  intro m
  simp only [emit_at,beq_iff_eq]

theorem events_inside (markers : Timeline (Fin l.clip.duration) E) (start stop : Nat)
    (x : Timed Nat E) (m : x ∈ l.events markers start stop) :
    start ≤ x.atTime ∧ x.atTime < stop := by
  have atX : x ∈ (l.events markers start stop).filter (·.atTime == x.atTime) := by simp [m]
  rw [events_at] at atX
  split at atX
  · assumption
  · contradiction

/-- Adjacent playback updates neither lose nor repeat boundary markers. -/
theorem events_append (markers : Timeline (Fin l.clip.duration) E) (a b c : Nat)
    (ab : a ≤ b) (bc : b ≤ c) :
    l.events markers a b ++ l.events markers b c = l.events markers a c := by
  refine Timed.ordered_ext _ _ (List.pairwise_append.mpr ⟨l.events_ordered ..,
    l.events_ordered ..,?_⟩) (l.events_ordered ..) ?_
  · intro x mx y my
    exact Nat.le_trans (Nat.le_of_lt (l.events_inside _ _ _ _ mx).2) (l.events_inside _ _ _ _ my).1
  · intro t
    rw [List.filter_append,events_at,events_at,events_at]
    split <;> split <;> split <;> simp <;> omega

end Gamelib.Animation.Layer

namespace Gamelib.Animation

/-- A layer and its local markers for one group of mutually exclusive cues. -/
structure MarkerTrack (J E : Type) where
  layer : Layer J
  markers : Timeline (Fin layer.clip.duration) E

namespace MarkerTrack
variable {J E : Type}

def strength (x : MarkerTrack J E) (t : Nat) : Rat :=
  if (x.layer.localTick t).isSome then
    x.layer.weight * x.layer.fade.gain x.layer.slot t
  else 0

-- Specification for the single-pass scan.
private def reference (xs : List (MarkerTrack J E)) (t : Nat) : Option Nat := do
  let scores := xs.map (·.strength t)
  let peak ← scores.max?
  if 0 < peak then scores.findIdx? (· == peak) else none

private theorem reference_spec (xs : List (MarkerTrack J E)) (t : Nat) :
    match reference xs t with
    | none => ∀ x ∈ xs, x.strength t ≤ 0
    | some i => ∃ h : i < xs.length, 0 < xs[i].strength t ∧
        (∀ x ∈ xs, x.strength t ≤ xs[i].strength t) ∧
        ∀ j (lt : j < i), xs[j].strength t < xs[i].strength t := by
  unfold reference
  dsimp only
  cases h : (xs.map (·.strength t)).max? with
  | none =>
    have := List.max?_eq_none_iff.mp h
    simp at this
    simp [this]
  | some peak =>
    obtain ⟨m,top⟩ := List.max?_eq_some_iff.mp h
    have le (x) (mem : x ∈ xs) : x.strength t ≤ peak := top _ (List.mem_map_of_mem mem)
    simp only [Option.bind_eq_bind,Option.bind_some]
    by_cases pos : 0 < peak
    · rw [ite_eq_left pos]
      cases pick : (xs.map (·.strength t)).findIdx? (· == peak) with
      | none =>
        have := List.findIdx?_eq_none_iff.mp pick _ m
        simp at this
      | some i =>
        obtain ⟨bound,hit,before⟩ := List.findIdx?_eq_some_iff_getElem.mp pick
        simp only [beq_iff_eq,List.getElem_map] at hit before
        refine ⟨by simpa using bound,?_,?_,?_⟩
        · rwa [hit]
        · rw [hit]; exact le
        · intro j lt
          rw [hit]
          have valid : i < xs.length := by simpa using bound
          have := le xs[j] (List.getElem_mem ..)
          have := before j lt
          grind
    · rw [ite_eq_right pos]
      exact fun x mem => Rat.le_trans (le x mem) (Rat.not_lt.mp pos)

theorem strength_le_one (x : MarkerTrack J E) (t : Nat) : x.strength t ≤ 1 := by
  unfold strength
  split
  · have := Rat.mul_le_mul_of_nonneg_left (x.layer.fade.gain_bounds x.layer.slot t).2
      x.layer.valid.1
    rw [Rat.mul_one] at this
    exact Rat.le_trans this x.layer.valid.2
  · decide

private def scan (t : Nat) (i : Nat) (best : Option Nat) (score : Rat) :
    List (MarkerTrack J E) → Option Nat
  | [] => best
  | x :: xs =>
    let s := x.strength t
    if score < s then
      if s = 1 then some i else scan t (i+1) (some i) s xs
    else scan t (i+1) best score xs

private theorem scan_keep (t i : Nat) (best : Option Nat) (score : Rat)
    (xs : List (MarkerTrack J E)) (top : ∀ x ∈ xs, x.strength t ≤ score) :
    scan t i best score xs = best := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at top
    simp [scan,Rat.not_lt.mpr top.1,ih _ top.2]

private theorem scan_hit (t i : Nat) (best : Option Nat) (score : Rat)
    (xs : List (MarkerTrack J E)) (j : Nat) (bound : j < xs.length)
    (better : score < xs[j].strength t)
    (top : ∀ x ∈ xs, x.strength t ≤ xs[j].strength t)
    (first : ∀ k (lt : k < j), xs[k].strength t < xs[j].strength t) :
    scan t i best score xs = some (i+j) := by
  induction xs generalizing i best score j with
  | nil => simp at bound
  | cons x xs ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero,List.forall_mem_cons] at better top
      simp only [scan,ite_eq_left better,Nat.add_zero]
      split
      · rfl
      · exact scan_keep _ _ _ _ _ top.2
    | succ j =>
      have h : j < xs.length := by simpa using bound
      have earlier : x.strength t < xs[j].strength t := first 0 (by omega)
      have ne : x.strength t ≠ 1 := by have := xs[j].strength_le_one t; grind
      have tail (k) (lt : k < j) : xs[k].strength t < xs[j].strength t :=
        first (k+1) (by omega)
      have high : ∀ y ∈ xs, y.strength t ≤ xs[j].strength t :=
        fun y m => top y (by simp [m])
      rw [show i+j.succ = i+1+j by omega,scan]
      split
      · exact ih _ _ _ j h earlier high tail
      · exact ih _ _ _ j h better high tail

/-- Index of the first strongest active track. Silent tracks cannot win. -/
def leader (xs : List (MarkerTrack J E)) (t : Nat) : Option Nat :=
  scan t 0 none 0 xs

private theorem leader_eq (xs : List (MarkerTrack J E)) (t : Nat) :
    leader xs t = reference xs t := by
  have spec := reference_spec xs t
  unfold leader
  cases h : reference xs t with
  | none =>
    rw [h] at spec
    exact scan_keep _ _ _ _ _ spec
  | some j =>
    rw [h] at spec
    obtain ⟨bound,pos,top,first⟩ := spec
    simpa using scan_hit t 0 none 0 xs j bound pos top first

theorem leader_spec (xs : List (MarkerTrack J E)) (t : Nat) :
    match leader xs t with
    | none => ∀ x ∈ xs, x.strength t ≤ 0
    | some i => ∃ h : i < xs.length, 0 < xs[i].strength t ∧
        (∀ x ∈ xs, x.strength t ≤ xs[i].strength t) ∧
        ∀ j (lt : j < i), xs[j].strength t < xs[i].strength t := by
  rw [leader_eq]
  exact reference_spec xs t

private theorem select_one {A B : Type} (xs : List A) (f : A → List B) (i : Option Nat) :
    (xs.zipIdx.flatMap fun (x,j) => if i = some j then f x else []) =
      ((i.bind (xs[·]?)).map f).getD [] := by
  induction xs generalizing i with
  | nil => cases i <;> simp
  | cons x xs ih =>
    rw [List.zipIdx_cons,List.zipIdx_succ,List.flatMap_cons,List.flatMap_map]
    cases i with
    | none => simp
    | some i =>
      cases i with
      | zero => simp
      | succ i => simpa using ih (some i)

private def candidates (x : MarkerTrack J E) (start stop : Nat) : Timeline Nat E :=
  if x.layer.weight = 0 then [] else x.markers.flatMap (x.layer.emit start stop)

private structure Batch (E : Type) where
  cache : Std.HashMap Nat (Option Nat) := ∅
  output : Timeline Nat E := []

private def Batch.valid (b : Batch E) (pick : Nat → Option Nat) :=
  ∀ t i, b.cache[t]? = some i → pick t = i

private def Batch.push (pick : Nat → Option Nat) (i : Nat) (b : Batch E) (m : Timed Nat E) :=
  let (chosen,cache) := match b.cache[m.atTime]? with
    | some chosen => (chosen,b.cache)
    | none =>
      let chosen := pick m.atTime
      (chosen,b.cache.insert m.atTime chosen)
  Batch.mk cache (if chosen == some i then m :: b.output else b.output)

private theorem Batch.push_spec (pick : Nat → Option Nat) (i : Nat) (b : Batch E)
    (m : Timed Nat E) (ok : b.valid pick) :
    (push pick i b m).valid pick ∧
    (push pick i b m).output =
      if pick m.atTime == some i then m :: b.output else b.output := by
  unfold push
  cases h : b.cache[m.atTime]? with
  | some chosen =>
    rw [ok _ _ h]
    exact ⟨ok,rfl⟩
  | none =>
    refine ⟨?_,rfl⟩
    intro t j hit
    simp only [Std.HashMap.getElem?_insert] at hit
    split at hit
    · rename_i eq
      rw [← eq_of_beq eq]
      exact Option.some.inj hit
    · exact ok _ _ hit

private theorem Batch.collect_spec (pick : Nat → Option Nat) (i : Nat) (b : Batch E)
    (ms : Timeline Nat E) (ok : b.valid pick) :
    let result := ms.foldl (push pick i) b
    result.valid pick ∧ result.output.reverse =
      b.output.reverse ++ ms.filter (fun m => pick m.atTime == some i) := by
  induction ms generalizing b with
  | nil => simp [ok]
  | cons m ms ih =>
    obtain ⟨valid,out⟩ := push_spec pick i b m ok
    obtain ⟨valid',out'⟩ := ih _ valid
    refine ⟨valid',?_⟩
    rw [List.foldl_cons,out',out,List.filter_cons]
    split <;> simp_all

private def collect (pick : Nat → Option Nat) (start stop : Nat) (b : Batch E)
    (row : MarkerTrack J E × Nat) :=
  (row.1.candidates start stop).foldl (Batch.push pick row.2) b

private theorem collect_eq (pick : Nat → Option Nat) (start stop : Nat)
    (rows : List (MarkerTrack J E × Nat)) (b : Batch E) (ok : b.valid pick) :
    (rows.foldl (collect pick start stop) b).output.reverse =
      b.output.reverse ++ rows.flatMap fun (x,i) =>
        (x.candidates start stop).filter fun m => pick m.atTime == some i := by
  induction rows generalizing b with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨valid,out⟩ := Batch.collect_spec pick row.2 b (row.1.candidates start stop) ok
    rw [List.foldl_cons,ih (collect pick start stop b row) valid,List.flatMap_cons]
    simp only [collect,out,List.append_assoc]

/-- At each tick only the leading track emits. The lead depends on playback,
even when the strongest track has no marker on that tick. -/
def events (xs : List (MarkerTrack J E)) (start stop : Nat) : Timeline Nat E :=
  match xs with
  | [] => []
  | [x] =>
    ((x.candidates start stop).filter fun m =>
      leader [x] m.atTime == some 0).mergeSort Timed.noLater
  | _ => (xs.zipIdx.foldl (collect (leader xs) start stop) {}).output.reverse.mergeSort Timed.noLater

private theorem events_eq (xs : List (MarkerTrack J E)) (start stop : Nat) :
    events xs start stop =
  (xs.zipIdx.flatMap fun (x,i) =>
    (x.candidates start stop).filter fun m =>
      leader xs m.atTime == some i).mergeSort Timed.noLater := by
  match xs with
  | [] => simp [events]
  | [x] => simp [events,List.zipIdx_cons]
  | x :: y :: ys =>
    simp only [events]
    rw [collect_eq _ _ _ _ _ (by simp [Batch.valid])]
    rfl

theorem events_ordered (xs : List (MarkerTrack J E)) (start stop : Nat) :
    (events xs start stop).Pairwise (fun a b => a.atTime ≤ b.atTime) :=
  by rw [events_eq]; exact Timed.sort_ordered _

theorem events_at (xs : List (MarkerTrack J E)) (start stop t : Nat) :
    (events xs start stop).filter (·.atTime == t) =
      (((leader xs t).bind (xs[·]?)).map fun x =>
        (x.layer.events x.markers start stop).filter (·.atTime == t)).getD [] := by
  have gate (ys : Timeline Nat E) (i : Nat) :
      ((ys.filter fun m => leader xs m.atTime == some i).filter (·.atTime == t)) =
        if leader xs t = some i then ys.filter (·.atTime == t) else [] := by
    rw [List.filter_filter]
    split
    · apply List.filter_congr
      intro m _
      simp
      grind
    · apply List.filter_eq_nil_iff.mpr
      simp
      grind
  rw [events_eq,Timed.filter_sort,List.filter_flatMap]
  simp only [gate]
  rw [select_one xs (fun x => (x.candidates start stop).filter (·.atTime == t))]
  have spec := leader_spec xs t
  cases h : leader xs t with
  | none => simp
  | some i =>
    rw [h] at spec
    obtain ⟨bound,pos,_⟩ := spec
    have nz : xs[i].layer.weight ≠ 0 := by
      intro zero
      simp [strength,zero,Rat.zero_mul] at pos
    simp only [Option.bind_some,List.getElem?_eq_getElem bound,Option.map_some,Option.getD_some,
      candidates,ite_eq_right nz]
    rw [Layer.events,Timed.filter_sort]

theorem events_inside (xs : List (MarkerTrack J E)) (start stop : Nat) (x : Timed Nat E)
    (m : x ∈ events xs start stop) : start ≤ x.atTime ∧ x.atTime < stop := by
  rw [events_eq] at m
  obtain ⟨⟨y,i⟩,_,hit⟩ := List.mem_flatMap.mp (List.mem_mergeSort.mp m)
  have mem := (List.mem_filter.mp hit).1
  dsimp only [candidates] at mem
  split at mem
  · contradiction
  · exact Layer.events_inside _ _ _ _ _ (List.mem_mergeSort.mpr mem)

theorem events_append (xs : List (MarkerTrack J E)) (a b c : Nat)
    (ab : a ≤ b) (bc : b ≤ c) :
    events xs a b ++ events xs b c = events xs a c := by
  refine Timed.ordered_ext _ _ (List.pairwise_append.mpr ⟨events_ordered ..,
    events_ordered ..,?_⟩) (events_ordered ..) ?_
  · intro x mx y my
    exact Nat.le_trans (Nat.le_of_lt (events_inside _ _ _ _ mx).2) (events_inside _ _ _ _ my).1
  · intro t
    rw [List.filter_append,events_at,events_at,events_at]
    cases (leader xs t).bind (xs[·]?) with
    | none => rfl
    | some x =>
      simp only [Option.map_some,Option.getD_some,← List.filter_append,Layer.events_append _ _ a b c ab bc]

end MarkerTrack
end Gamelib.Animation

namespace Gamelib.Window
open Animation.Layer
variable {E : Type} (w : Window)

private def repeats (k : Nat) : Cycle :=
  ⟨k,w.stop - w.start,Nat.sub_pos_of_lt w.ordered⟩

private theorem repeat_iff {k : Nat} (lo : w.start ≤ k) (hi : k < w.stop) (t : Nat) :
    (∃ i, t = (w.repeats k).due i) ↔ w.loopTick t = k := by
  simp only [repeats,Cycle.due,loopTick]
  constructor
  · rintro ⟨i,rfl⟩
    rw [ite_eq_right (by omega),show k + i * (w.stop - w.start) - w.start =
      k - w.start + i * (w.stop - w.start) by omega,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · intro h
    split at h
    · omega
    refine ⟨(t-w.start)/(w.stop-w.start),?_⟩
    have eq := Nat.mod_add_div (t-w.start) (w.stop-w.start)
    rw [Nat.mul_comm (w.stop-w.start)] at eq
    omega

private def emitLoop (a b : Nat) (m : Timed Nat E) : Timeline Nat E :=
  if m.atTime < w.start then
    if a ≤ m.atTime ∧ m.atTime < b then [m] else []
  else if h : m.atTime < w.stop ∧ a < b then
    let c := w.repeats m.atTime
    (c.indices ⟨a,b,h.2⟩).map fun i => ⟨c.due i,m.event⟩
  else []

private theorem emitLoop_at (a b t : Nat) (m : Timed Nat E) :
    (w.emitLoop a b m).filter (·.atTime == t) =
      if a ≤ t ∧ t < b ∧ w.loopTick t = m.atTime then [⟨t,m.event⟩] else [] := by
  classical
  unfold emitLoop
  split
  · have eq : w.loopTick t = m.atTime ↔ m.atTime = t := by
      unfold loopTick
      split <;> omega
    simp only [eq]
    cases m
    split <;> simp_all <;> grind
  split
  · rename_i lo h
    rw [List.filter_map]
    simp only [Function.comp_def,filter_due]
    split
    · rename_i yes
      obtain ⟨on,i,hit⟩ := yes
      have phase := (w.repeat_iff (Nat.le_of_not_gt lo) h.1 t).mp ⟨i,hit⟩
      simp [active] at on
      rw [ite_eq_left ⟨on.1,on.2,phase⟩,before_due _ _ _ hit]
      simp [← hit]
    · rename_i no
      rw [ite_eq_right (by
        rintro ⟨left,right,phase⟩
        exact no ⟨by simp [active,left,right],
          (w.repeat_iff (Nat.le_of_not_gt lo) h.1 t).mpr phase⟩)]
      rfl
  · have := w.loopTick_lt t
    rw [ite_eq_right (by omega)]
    rfl

/-- Read unwrapped local ticks in [a,b). Intro markers fire once. Markers
at or beyond the exclusive loop end never fire. Ties retain input order. -/
def loopEvents (markers : Timeline Nat E) (a b : Nat) : Timeline Nat E :=
  (markers.flatMap (w.emitLoop a b)).mergeSort Timed.noLater

/-- Count occurrences of one local marker in elapsed ticks [a,b) without listing repeats. -/
def loopCount (k a b : Nat) : Nat :=
  if k < w.start then
    if a ≤ k ∧ k < b then 1 else 0
  else if k < w.stop ∧ a < b then
    (w.repeats k).before b - (w.repeats k).before a
  else 0

theorem loopEvents_length (markers : Timeline Nat E) (a b : Nat) :
    (w.loopEvents markers a b).length =
      (markers.map fun m => w.loopCount m.atTime a b).sum := by
  rw [loopEvents, List.length_mergeSort, List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  unfold emitLoop loopCount
  split <;> split <;> simp [Cycle.indices]

theorem loopEvents_ordered (markers : Timeline Nat E) (a b : Nat) :
    (w.loopEvents markers a b).Pairwise (fun x y => x.atTime ≤ y.atTime) :=
  Timed.sort_ordered _

theorem loopEvents_at (markers : Timeline Nat E) (a b t : Nat) :
    (w.loopEvents markers a b).filter (·.atTime == t) =
      if a ≤ t ∧ t < b then
        (markers.filter fun m => w.loopTick t == m.atTime).map fun m => ⟨t,m.event⟩
      else [] := by
  apply sorted_at markers (w.emitLoop a b) a b t (fun k => w.loopTick t == k)
  intro m
  simp only [emitLoop_at,beq_iff_eq]

theorem loopEvents_inside (markers : Timeline Nat E) (start stop : Nat)
    (x : Timed Nat E) (m : x ∈ w.loopEvents markers start stop) :
    start ≤ x.atTime ∧ x.atTime < stop := by
  have atX : x ∈ (w.loopEvents markers start stop).filter (·.atTime == x.atTime) := by simp [m]
  rw [loopEvents_at] at atX
  split at atX
  · assumption
  · contradiction

/-- Adjacent playback updates neither lose nor repeat boundary markers. -/
theorem loopEvents_append (markers : Timeline Nat E) (a b c : Nat)
    (ab : a ≤ b) (bc : b ≤ c) :
    w.loopEvents markers a b ++ w.loopEvents markers b c = w.loopEvents markers a c := by
  refine Timed.ordered_ext _ _ (List.pairwise_append.mpr ⟨w.loopEvents_ordered ..,
    w.loopEvents_ordered ..,?_⟩) (w.loopEvents_ordered ..) ?_
  · intro x mx y my
    exact Nat.le_trans (Nat.le_of_lt (w.loopEvents_inside _ _ _ _ mx).2) (w.loopEvents_inside _ _ _ _ my).1
  · intro t
    rw [List.filter_append,loopEvents_at,loopEvents_at,loopEvents_at]
    split <;> split <;> split <;> simp <;> omega

/-- An additive measurement can visit each marker separately, without merging repeats. -/
theorem loopEvents_sum (markers : Timeline Nat E) (a b : Nat) (f : Nat → E → Nat) :
    ((w.loopEvents markers a b).map fun x => f x.atTime x.event).sum =
    (markers.map fun m =>
      ((w.loopEvents [m] a b).map fun x => f x.atTime m.event).sum).sum := by
  have unsort (ms : Timeline Nat E) (g : Timed Nat E → Nat) :
      ((w.loopEvents ms a b).map g).sum =
        ((ms.flatMap (w.emitLoop a b)).map g).sum :=
    ((List.mergeSort_perm _ Timed.noLater).map g).sum_nat
  rw [unsort]
  induction markers with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]
    rw [unsort]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply congrArg (· + _)
    apply congrArg List.sum
    apply List.map_congr_left
    intro x mem
    unfold emitLoop at mem
    split at mem <;> split at mem <;> simp at mem
    · subst x
      rfl
    · obtain ⟨_,_,rfl⟩ := mem
      rfl

/-- Reduce one marker's total to an intro cue or a periodic sequence. -/
theorem loopEvents_single_sum (m : Timed Nat E) (t : Nat) (f : Nat → Nat) :
    ((w.loopEvents [m] 0 (t+1)).map fun x => f x.atTime).sum =
      if m.atTime < w.start then
        if m.atTime ≤ t then f m.atTime else 0
      else if m.atTime < w.stop then
        let c : Cycle := ⟨m.atTime,w.stop-w.start,Nat.sub_pos_of_lt w.ordered⟩
        ((List.range (c.before (t+1))).map fun i => f (c.due i)).sum
      else 0 := by
  unfold loopEvents
  rw [((List.mergeSort_perm _ Timed.noLater).map (fun x => f x.atTime)).sum_nat]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, emitLoop]
  by_cases introCue : m.atTime < w.start
  · by_cases due : m.atTime ≤ t <;> simp [introCue, Nat.lt_succ_iff, due]
  · by_cases inside : m.atTime < w.stop
    · have zero (c : Cycle) : c.before 0 = 0 := rfl
      simp [introCue, inside, Cycle.indices, zero, List.range_eq_range', Function.comp_def, repeats]
    · simp [introCue, inside]

end Gamelib.Window
