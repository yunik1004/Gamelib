import Gamelib.Core.Foundation.Types
import Gamelib.Time.Spacetime.Order
import Gamelib.Time.Order
import Gamelib.Core.Threshold.Basic
import Gamelib.Interaction.Input

namespace Gamelib.KeyChange

/-- True when the key stays up throughout a closed interval. Include prior held state. -/
def quiet {K : Type} [DecidableEq K] (key : K) (span : Interval Nat)
    (events : Timeline Nat (KeyChange K)) (held : Bool := false) : Bool :=
  let relevant := TimeOrder.sort Timed.atTime
    (events.filter fun e => e.event.key == key && e.atTime ≤ span.last)
  let before := relevant.takeWhile (·.atTime < span.first)
  let down := (before.getLast?.map (·.event.down)).getD held
  !down && !(during span (fun e => e.down) relevant)

private def cut {E : Type} (xs : Array (Timed Nat E)) (t : Nat) :=
  Threshold.least (fun i => xs[i]?.all (t ≤ ·.atTime)) xs.size

private theorem cut_eq {E : Type} (xs : Timeline Nat E) (t : Nat)
    (ord : xs.Pairwise fun a b => a.atTime ≤ b.atTime) :
    cut xs.toArray t = xs.findIdx (fun x => !(x.atTime < t)) := by
  let test := fun (i : Nat) => xs[i]?.all (t ≤ ·.atTime)
  have mono : ∀ {i j}, test i → i ≤ j → test j := by
    intro i j yes le
    by_cases inside : j < xs.length
    · by_cases eq : i = j
      · exact eq ▸ yes
      have earlier := List.pairwise_iff_getElem.mp ord i j (by omega) inside (by omega)
      simp [test,List.getElem?_eq_getElem inside,
        List.getElem?_eq_getElem (show i < xs.length by omega)] at yes ⊢
      exact Nat.le_trans yes earlier
    · simp [test,List.getElem?_eq_none (Nat.le_of_not_lt inside)]
  obtain ⟨hit,least⟩ := Threshold.least_spec test (fun i => test i) (fun _ => Iff.rfl)
    mono xs.length (by simp [test])
  simp only [cut,List.size_toArray,List.getElem?_toArray]
  change Threshold.least test xs.length = _
  generalize Threshold.least test xs.length = i at *
  symm
  by_cases h : i < xs.length
  · rw [List.findIdx_eq h]
    refine ⟨by simpa [test,List.getElem?_eq_getElem h] using hit,?_⟩
    intro j lt
    have no : ¬test j := fun yes => Nat.not_le_of_lt lt (least j yes)
    simpa [test,List.getElem?_eq_getElem (show j < xs.length by omega)] using no
  · have le := least xs.length (by simp [test])
    have eq : i = xs.length := by omega
    rw [eq,List.findIdx_eq_length]
    intro x mem
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
    have no : ¬test j := fun yes => by have := least j yes; omega
    simpa [test,List.getElem?_eq_getElem hj] using no

variable {K : Type}
private abbrev Changes (K : Type) := Timeline Nat (KeyChange K)

private def previous (xs : Array (Timed Nat (KeyChange K))) (t : Nat) :=
  let i := cut xs t
  if i = 0 then none else xs[i-1]?

private theorem previous_eq (xs : Changes K) (t : Nat)
    (ord : xs.Pairwise fun a b => a.atTime ≤ b.atTime) :
    previous xs.toArray t = (xs.takeWhile (·.atTime < t)).getLast? := by
  rw [List.takeWhile_eq_take_findIdx_not,List.getLast?_eq_getElem?,List.getElem?_take,
    List.length_take,Nat.min_eq_left List.findIdx_le_length]
  simp only [previous,cut_eq xs t ord,List.getElem?_toArray]
  split <;> split <;> first | rfl | omega

private theorem prior_filter (xs : Changes K) (s : Interval Nat)
    (ord : xs.Pairwise fun a b => a.atTime ≤ b.atTime) :
    (xs.filter (·.atTime ≤ s.last)).takeWhile (·.atTime < s.first) =
      xs.takeWhile (·.atTime < s.first) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    by_cases h : x.atTime ≤ s.last
    · simp [h,List.takeWhile_cons,ih tail]
    · have empty : xs.filter (·.atTime ≤ s.last) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y m
        have := first y m
        simp; omega
      have := s.ordered
      simp [h,empty,show ¬x.atTime < s.first by omega]

private theorem down_eq (xs : Changes K) (s : Interval Nat)
    (ord : xs.Pairwise fun a b => a.atTime ≤ b.atTime) :
    ((xs.filter (·.event.down)).find? (fun x => !(x.atTime < s.first))).any
      (·.atTime ≤ s.last) =
      during s (·.down) (xs.filter (·.atTime ≤ s.last)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
    by_cases h : x.atTime ≤ s.last
    · have step := ih tail
      unfold during at *
      cases d : x.event.down <;> by_cases e : x.atTime < s.first <;>
        simp [d,h,e,Interval.contains,Nat.le_of_not_lt,Nat.not_le_of_lt] at step ⊢ <;> exact step
    · have empty : xs.filter (·.atTime ≤ s.last) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y m
        have := first y m
        simp; omega
      have step := ih tail
      rw [empty] at step
      have := s.ordered
      cases d : x.event.down <;>
        simp [h,d,empty,show ¬x.atTime < s.first by omega,during] at step ⊢ <;> exact step

/-- Changes and down events for one key, in stable timestamp order. -/
structure Index (K : Type) where
  private mk ::
  private all : Array (Timed Nat (KeyChange K))
  private downs : Array (Timed Nat (KeyChange K))

def index [DecidableEq K] (key : K) (events : Timeline Nat (KeyChange K)) : Index K :=
  let xs := TimeOrder.sort Timed.atTime (events.filter (·.event.key == key))
  ⟨xs.toArray,(xs.filter (·.event.down)).toArray⟩

/-- All reports for the indexed key, including repeated states in stable tick order. -/
def Index.events (idx : Index K) : Timeline Nat (KeyChange K) := idx.all.toList

theorem index_events [DecidableEq K] (key : K) (events : Timeline Nat (KeyChange K)) :
    (index key events).events = (events.mergeSort Timed.noLater).filter (·.event.key == key) := by
  rw [Timed.filter_sort]
  simp only [Index.events,index,List.toList_toArray]
  rfl

def Index.quiet (idx : Index K) (span : Interval Nat) (held : Bool := false) : Bool :=
  let down := ((previous idx.all span.first).map (·.event.down)).getD held
  !down && !(idx.downs[cut idx.downs span.first]?).any (·.atTime ≤ span.last)

theorem index_quiet [DecidableEq K] (key : K) (events : Timeline Nat (KeyChange K)) (s : Interval Nat)
    (held : Bool) : (index key events).quiet s held = quiet key s events held := by
  let xs := events.filter (·.event.key == key)
  have ord := Timed.sort_ordered xs
  have sorted := List.Pairwise.filter (fun e => e.event.down) ord
  have eq : (xs.mergeSort Timed.noLater).filter (·.atTime ≤ s.last) =
      (events.filter fun e => e.event.key == key && e.atTime ≤ s.last).mergeSort
        (fun a b => a.atTime ≤ b.atTime) := by
    rw [Timed.filter_sort,show xs = events.filter (·.event.key == key) from rfl,List.filter_filter]
    simp only [Bool.and_comm]
    rfl
  have order : TimeOrder.sort Timed.atTime xs = xs.mergeSort Timed.noLater := rfl
  simp only [Index.quiet,index]
  rw [order]
  simp only [quiet,TimeOrder.sort,← eq]
  rw [previous_eq _ _ ord, prior_filter _ _ ord, cut_eq _ _ sorted,
    List.getElem?_toArray, ← List.find?_eq_getElem?_findIdx, down_eq _ _ ord]

end Gamelib.KeyChange
