import Gamelib.Core.Foundation.Types
import Gamelib.Time.Spacetime.Order
import Gamelib.Interaction.Timing
import Gamelib.Interaction.Consumption

namespace Gamelib.InputCue

variable {K : Type}

/-- One tap per press in chart order. A later row cannot supply a strictly earlier
tap inside a preceding prompt's observation window on the same key. -/
def Matches : List (InputCue K) → Timeline Nat K → Prop
  | [], xs => xs = []
  | .rest .. :: cs, xs => Matches cs xs
  | .press _ :: _, [] => False
  | .press p :: cs, x :: xs =>
    x.event = p.key ∧ p.target.contains x.atTime ∧
    (∀ y ∈ xs, y.event = p.key → p.start ≤ y.atTime → x.atTime ≤ y.atTime) ∧ Matches cs xs

/-- An instantaneous tap must avoid every closed rest on its key. -/
def Fits (cs : List (InputCue K)) (xs : Timeline Nat K) : Prop :=
  Matches cs xs ∧ ∀ x ∈ xs, ∀ s, rest x.event s ∈ cs → ¬s.contains x.atTime

/-- Each tap releases immediately. At equal ticks the chart order breaks ties. -/
def tapTrace (xs : Timeline Nat K) : Timeline Nat (KeyChange K) :=
  xs.flatMap fun x => [⟨x.atTime,x.event,true⟩,⟨x.atTime,x.event,false⟩]

/-- Minimum distance between any two taps on the same key, in either time order. -/
def Spaced (gap : K → Nat) (xs : Timeline Nat K) : Prop :=
  xs.Pairwise fun x y => y.event = x.event →
    x.atTime + gap x.event ≤ y.atTime ∨ y.atTime + gap x.event ≤ x.atTime

variable (timing : K → Timing)

/-- A release at the first tick of a rest is too late. -/
def HeldFits (cs : List (InputCue K)) (xs : Timeline Nat K) : Prop :=
  Matches cs xs ∧ Spaced (fun k => (timing k).spacing) xs ∧
    ∀ x ∈ xs, ∀ s, rest x.event s ∈ cs →
      x.atTime + (timing x.event).hold < s.first ∨ s.last < x.atTime

/-- Sort starts before expanding each pair so a prior release precedes the
next key-down even when chart rows run in reverse time order. -/
def heldTrace (xs : Timeline Nat K) : Timeline Nat (KeyChange K) :=
  let pairs := (xs.mergeSort Timed.noLater).flatMap fun x =>
    [Timed.mk x.atTime (KeyChange.mk x.event true),
     Timed.mk (x.atTime + (timing x.event).hold) (KeyChange.mk x.event false)]
  pairs.mergeSort Timed.noLater

theorem heldTrace_ordered (xs : Timeline Nat K) :
    (heldTrace timing xs).Pairwise (fun x y => x.atTime ≤ y.atTime) :=
  Timed.sort_ordered _

theorem heldTrace_mem (xs : Timeline Nat K) (e : Timed Nat (KeyChange K)) :
    e ∈ heldTrace timing xs ↔ ∃ x ∈ xs,
      e = ⟨x.atTime,x.event,true⟩ ∨ e = ⟨x.atTime + (timing x.event).hold,x.event,false⟩ := by
  simp [heldTrace,List.mem_flatMap]

theorem HeldFits.relax {strict loose : K → Timing} {cs : List (InputCue K)} {xs : Timeline Nat K}
    (h : HeldFits strict cs xs)
    (duration : ∀ k, (loose k).hold ≤ (strict k).hold)
    (distance : ∀ k, (loose k).spacing ≤ (strict k).spacing) : HeldFits loose cs xs := by
  obtain ⟨valid,sep,safe⟩ := h
  refine ⟨valid,List.Pairwise.imp ?_ sep,?_⟩
  · intro x y h same
    have := distance x.event
    rcases h same with left | right
    · exact Or.inl (Nat.le_trans (Nat.add_le_add_left this _) left)
    · exact Or.inr (Nat.le_trans (Nat.add_le_add_left this _) right)
  · intro x m s row
    have := duration x.event
    have := safe x m s row
    omega

/-- Raise the minimum hold on every key while preserving stricter per-key settings. -/
def holdAtLeast (n : Nat) (k : K) : Timing :=
  { timing k with hold := max (timing k).hold n }

/-- Removing chart rows preserves the corresponding subsequence of taps. -/
theorem Matches.sublist {cs rows : List (InputCue K)} {xs : Timeline Nat K}
    (fit : Matches cs xs) (sub : rows.Sublist cs) :
    ∃ ys, ys.Sublist xs ∧ Matches rows ys := by
  induction sub generalizing xs with
  | slnil => exact ⟨xs,List.Sublist.refl _,fit⟩
  | cons c _ ih =>
    cases c with
    | rest => exact ih fit
    | press p =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨ys,h,ok⟩ := ih fit.2.2.2
        exact ⟨ys,h.cons _,ok⟩
  | cons_cons c _ ih =>
    cases c with
    | rest => exact ih fit
    | press p =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨ys,h,ok⟩ := ih fit.2.2.2
        exact ⟨x::ys,h.cons_cons _,fit.1,fit.2.1,fun y m => fit.2.2.1 y (h.subset m),ok⟩

theorem Fits.sublist {cs rows : List (InputCue K)} {xs : Timeline Nat K}
    (fit : Fits cs xs) (sub : rows.Sublist cs) :
    ∃ ys, ys.Sublist xs ∧ Fits rows ys := by
  obtain ⟨ys,h,ok⟩ := fit.1.sublist sub
  exact ⟨ys,h,ok,fun x m s row => fit.2 x (h.subset m) s (sub.subset row)⟩

theorem HeldFits.sublist {timing : K → Timing} {cs rows : List (InputCue K)}
    {xs : Timeline Nat K} (fit : HeldFits timing cs xs) (sub : rows.Sublist cs) :
    ∃ ys, ys.Sublist xs ∧ HeldFits timing rows ys := by
  obtain ⟨ys,h,ok⟩ := fit.1.sublist sub
  exact ⟨ys,h,ok,List.Pairwise.sublist h fit.2.1,
    fun x m s row => fit.2.2 x (h.subset m) s (sub.subset row)⟩

end Gamelib.InputCue
