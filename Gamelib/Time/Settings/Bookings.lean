import Gamelib.Time.Spacetime.Order
import Gamelib.Time.Schedule.Booking
import Gamelib.Time.Partition
import Gamelib.Time.Settings.Index

/-! Filter sustained tasks at setting boundaries while preserving booking order. -/

namespace Gamelib.Booking

variable {S I T : Type}

variable (initial : S) (changes : Timeline Nat S) (keep : S → I → T → Bool)

/-- Split active holds at setting changes. Time keeps advancing while a hold is hidden. -/
def selectBy (plan : List (Booking I T)) : List (Booking I T) :=
  let cuts := changes.map (·.atTime)
  let state := Timed.valueAt initial changes
  plan.flatMap fun b =>
    ((b.slot.partition cuts).filter fun s => keep (state s.start) b.owner b.task).map
      fun s => { b with slot := s }

/-- Selecting consecutive batches separately preserves the exact fragment order. -/
theorem selectBy_append (xs ys : List (Booking I T)) :
    selectBy initial changes keep (xs ++ ys) =
      selectBy initial changes keep xs ++ selectBy initial changes keep ys := by
  simp only [selectBy,List.flatMap_append]

private theorem one [DecidableEq I] (owner : I) (b : Booking I T) (t : Nat) :
    Capacity.activeAt owner (selectBy initial changes keep [b]) t =
      (Capacity.activeAt owner [b] t).filter (keep (Timed.valueAt initial changes t) owner) := by
  let parts := b.slot.partition (changes.map (·.atTime))
  have eq : (parts.filter fun s =>
        (b.owner == owner && s.active t) &&
        keep (Timed.valueAt initial changes s.start) b.owner b.task) =
      (parts.filter fun s => (b.owner == owner && keep (Timed.valueAt initial changes t) b.owner b.task) && s.active t) := by
    apply List.filter_congr
    intro s m
    cases on : s.active t with
    | false => simp
    | true =>
      have stable := Timed.valueAt_stable initial changes (t := t) (u := s.start)
        (fun c hc => Window.partition_stable m on c.atTime (List.mem_map_of_mem hc))
      simp [stable,Bool.and_comm]
  simp only [Capacity.activeAt,selectBy,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.filter_map,List.filter_filter,Function.comp_def,List.map_map]
  rw [eq,← List.filter_filter]
  have count : (parts.filter (·.active t)).length = if b.slot.active t then 1 else 0 :=
    Window.partition_count ..
  cases h : b.slot.active t <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] at count
  · rw [List.length_eq_zero_iff.mp count]; simp [h]
  · obtain ⟨s,hs⟩ := List.length_eq_one_iff.mp count
    rw [hs]
    by_cases same : b.owner = owner <;> simp [same,List.filter_cons,h] <;> split <;> rfl

theorem activeAt_selectBy [DecidableEq I] (owner : I) (plan : List (Booking I T)) (t : Nat) :
    Capacity.activeAt owner (selectBy initial changes keep plan) t =
      (Capacity.activeAt owner plan t).filter (keep (Timed.valueAt initial changes t) owner) := by
  induction plan with
  | nil => simp [selectBy,Capacity.activeAt]
  | cons b bs ih =>
    have add (xs ys : List (Booking I T)) :
        Capacity.activeAt owner (xs ++ ys) t =
          Capacity.activeAt owner xs t ++ Capacity.activeAt owner ys t := by
      simp [Capacity.activeAt]
    rw [show b :: bs = [b] ++ bs from rfl,selectBy_append,
      add,add,List.filter_append,one,ih]

private def readThrough (state : S) (xs : Timeline Nat S) (t : Nat) :=
  (((xs.filter (·.atTime ≤ t)).getLast?).map (·.event)).getD state

private theorem read_head (x : Timed Nat S) (xs : Timeline Nat S) (t : Nat)
    (due : x.atTime ≤ t) :
    readThrough initial (x :: xs) t = readThrough x.event xs t := by
  simp only [readThrough,List.filter_cons,decide_eq_true due,ite_true,List.getLast?_cons]
  cases (xs.filter (·.atTime ≤ t)).getLast? <;> rfl

private theorem read_before (t : Nat) (future : ∀ x ∈ changes, t < x.atTime) :
    readThrough initial changes t = initial := by
  unfold readThrough
  rw [List.filter_eq_nil_iff.mpr (by simpa using future)]
  rfl

private def selectParts (b : Booking I T) :=
  ((b.slot.partition (changes.map (·.atTime))).filter fun s =>
    keep (readThrough initial changes s.start) b.owner b.task).map fun s => { b with slot := s }

private theorem advance (x : Timed Nat S) (b : Booking I T) (due : x.atTime ≤ b.slot.start) :
    (((b.slot.partition (changes.map (·.atTime))).filter fun s =>
      keep (readThrough initial (x :: changes) s.start) b.owner b.task).map
        fun s => { b with slot := s }) = selectParts x.event changes keep b := by
  unfold selectParts
  congr 1
  apply List.filter_congr
  intro s m
  rw [read_head initial x changes _ (Nat.le_trans due (Window.partition_start m))]

/-- Process equal-time assignments before emitting the next nonempty hold. -/
private def scan (state : S) (b : Booking I T) : Timeline Nat S → List (Booking I T)
  | [] => if keep state b.owner b.task then [b] else []
  | x :: xs =>
    if h : b.slot.start < x.atTime then
      if e : x.atTime < b.slot.stop then
        let rest := scan x.event { b with slot := ⟨x.atTime,b.slot.stop,e⟩ } xs
        if keep state b.owner b.task then
          { b with slot := ⟨b.slot.start,x.atTime,h⟩ } :: rest
        else rest
      else if keep state b.owner b.task then [b] else []
    else scan x.event b xs

private theorem scan_eq (b : Booking I T)
    (ordered : changes.Pairwise fun x y => x.atTime ≤ y.atTime) :
    scan keep initial b changes = selectParts initial changes keep b := by
  induction changes generalizing initial b with
  | nil =>
    have eq : b.slot.partition [] = [b.slot] := Window.partition_after _ _ (by simp)
    simp [scan,selectParts,eq,readThrough,List.filter_cons]
    split <;> rfl
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    have sorted : (x.atTime :: xs.map (·.atTime)).Pairwise (· ≤ ·) := by
      rw [← List.map_cons (f := Timed.atTime),List.pairwise_map]
      exact ordered
    rw [scan]
    unfold selectParts
    rw [List.map_cons]
    by_cases start : b.slot.start < x.atTime
    · have early := read_before initial (x :: xs) b.slot.start
        (List.forall_mem_cons.mpr ⟨start,fun y m => Nat.lt_of_lt_of_le start (first y m)⟩)
      rw [dite_eq_left start]
      by_cases stop : x.atTime < b.slot.stop
      · let next := { b with slot := ⟨x.atTime,b.slot.stop,stop⟩ }
        rw [dite_eq_left stop,Window.partition_cons _ _ _ sorted,dite_eq_left ⟨start,stop⟩,
          List.filter_cons]
        simp only [early,ih _ _ rest]
        have tail := advance initial xs keep x next (Nat.le_refl _)
        split <;> try rw [List.map_cons]
        all_goals exact (by rw [← tail])
      · have late : ∀ n ∈ x.atTime :: xs.map (·.atTime), b.slot.stop ≤ n := by
          simp only [List.forall_mem_cons,List.forall_mem_map]
          exact ⟨by omega,fun y m => Nat.le_trans (by omega) (first y m)⟩
        rw [dite_eq_right stop,Window.partition_after _ _ late,List.filter_cons,early]
        split <;> rfl
    · rw [dite_eq_right start,Window.partition_cons _ _ _ sorted,
        dite_eq_right (by omega),advance initial xs keep x b (by omega)]
      exact ih x.event b rest

private def sortedSelection (plan : List (Booking I T)) :=
  let sorted := changes.mergeSort Timed.noLater
  plan.flatMap fun b => scan keep initial b sorted

private theorem scan_suffix (b : Booking I T)
    (ordered : changes.Pairwise fun x y => x.atTime ≤ y.atTime) :
    scan keep (readThrough initial changes b.slot.start) b
      (changes.filter (b.slot.start < ·.atTime)) = scan keep initial b changes := by
  induction changes generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    by_cases due : x.atTime ≤ b.slot.start
    · rw [read_head initial x xs _ due,List.filter_cons,ite_eq_right (by simp [Nat.not_lt.mpr due]),
        ih x.event rest,scan,dite_eq_right (Nat.not_lt.mpr due)]
    · have late : ∀ y ∈ x :: xs, b.slot.start < y.atTime :=
        List.forall_mem_cons.mpr ⟨by omega,fun y m => by have := first y m; omega⟩
      rw [read_before _ _ _ late,List.filter_eq_self.mpr (by simpa using late)]

-- Accumulate fragments across bookings, then reverse once for the whole plan.
private def scanRev (acc : List (Booking I T)) (state : S) (b : Booking I T) :
    Timeline Nat S → List (Booking I T)
  | [] => if keep state b.owner b.task then b :: acc else acc
  | x :: xs =>
    if h : b.slot.start < x.atTime then
      if e : x.atTime < b.slot.stop then
        let next := if keep state b.owner b.task then
          { b with slot := ⟨b.slot.start,x.atTime,h⟩ } :: acc else acc
        scanRev next x.event { b with slot := ⟨x.atTime,b.slot.stop,e⟩ } xs
      else if keep state b.owner b.task then b :: acc else acc
    else scanRev acc x.event b xs

private theorem scanRev_eq (acc : List (Booking I T)) (b : Booking I T) :
    (scanRev keep acc initial b changes).reverse = acc.reverse ++ scan keep initial b changes := by
  induction changes generalizing acc initial b with
  | nil => simp only [scanRev,scan]; split <;> simp
  | cons x xs ih =>
    rw [scanRev,scan]
    split
    · split
      · rw [ih]
        split <;> simp
      · split <;> simp
    · exact ih _ _ _

private def collect (seek : Timed.SettingIndex S) (acc : List (Booking I T)) (b : Booking I T) :=
  let cursor := seek.lookup b.slot.start
  scanRev keep acc cursor.value b cursor.remaining

private theorem collect_eq (seek : Timed.SettingIndex S) (acc plan : List (Booking I T)) :
    (plan.foldl (collect keep seek) acc).reverse = acc.reverse ++ plan.flatMap fun b =>
      let cursor := seek.lookup b.slot.start
      scan keep cursor.value b cursor.remaining := by
  induction plan generalizing acc with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons,ih,List.flatMap_cons]
    simp only [collect,scanRev_eq,List.append_assoc]

end Gamelib.Booking

namespace Gamelib.Timed.SettingIndex

variable {S I T : Type}

/-- Reuse a setting index across booking lists and predicates. Each lookup must
supply the state at the requested tick and the chronological writes after it.
Use `Timed.prepare` to obtain this guarantee. -/
def selectBy (index : SettingIndex S) (keep : S → I → T → Bool) (plan : List (Booking I T)) :=
  (plan.foldl (Booking.collect keep index) []).reverse

theorem selectBy_append (index : SettingIndex S) (keep : S → I → T → Bool)
    (xs ys : List (Booking I T)) :
    index.selectBy keep (xs ++ ys) = index.selectBy keep xs ++ index.selectBy keep ys := by
  simp only [selectBy,Booking.collect_eq,List.reverse_nil,List.nil_append,List.flatMap_append]

end Gamelib.Timed.SettingIndex

namespace Gamelib.Booking

variable {S I T : Type} (initial : S) (changes : Timeline Nat S) (keep : S → I → T → Bool)

private def indexedSelection (plan : List (Booking I T)) :=
  (Timed.prepare initial changes).selectBy keep plan

private theorem indexed_eq (plan : List (Booking I T)) :
    indexedSelection initial changes keep plan = sortedSelection initial changes keep plan := by
  simp only [indexedSelection,Timed.SettingIndex.selectBy,collect_eq,List.reverse_nil,List.nil_append,sortedSelection]
  congr 1
  funext b
  simp only [Timed.prepare_eq]
  exact scan_suffix initial _ keep b (Timed.sort_ordered changes)

@[csimp] private theorem selectBy_fast : @selectBy = @indexedSelection := by
  funext S I T initial changes keep plan
  rw [indexed_eq]
  unfold sortedSelection selectBy
  simp only [scan_eq _ _ _ _ (Timed.sort_ordered changes),selectParts,Timed.valueAt,readThrough]
  have eq (w : Window) :
      w.partition ((changes.mergeSort Timed.noLater).map (·.atTime)) =
      w.partition (changes.map (·.atTime)) := by
    unfold Window.partition
    rw [List.map_mergeSort (s := fun a b : Nat => decide (a ≤ b)) (by intros; rfl)]
    rw [List.mergeSort_of_pairwise (List.pairwise_mergeSort (le := fun a b : Nat => a ≤ b)
      (by simp; intros; omega) (by simp; intros; omega) _)]
  simp only [eq]

end Gamelib.Booking

namespace Gamelib.Timed.SettingIndex

/-- Prepared selection preserves all split boundaries, duplicates and booking order. -/
theorem selectBy_prepare {S I T : Type} (initial : S) (changes : Timeline Nat S)
    (keep : S → I → T → Bool) (plan : List (Booking I T)) :
    (prepare initial changes).selectBy keep plan = Booking.selectBy initial changes keep plan := by
  rw [Booking.selectBy_fast]
  rfl

end Gamelib.Timed.SettingIndex
