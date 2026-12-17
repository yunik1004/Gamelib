import Gamelib.Time.Spacetime.Order
import Std.Data.HashMap
import Gamelib.Presentation.Animation
import Gamelib.Presentation.Markers.Layer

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
  if x.layer.weight = 0 then [] else x.markers.flatMap (x.layer.markerEvents · start stop)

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
