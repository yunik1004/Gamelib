import Gamelib.Interaction.Stick
import Gamelib.Logic.Bands.Basic

namespace Gamelib.Analog.Stick

/-- One raw reading and the button that should be down after it.
Use a distinct ID per observation to locate conflicting requirements. -/
structure Observation (Id : Type) where
  id : Id
  raw : Int × Int
  expected : Option Heading
  deriving Repr, DecidableEq

variable {Id : Type} (s : Stick) (keys : List Heading) (gate : Heading → Gate)

private def threshold (raw : Int × Int) (best old : Heading) : Nat :=
  let f := Heading.score (s.offset raw)
  if old = best then 0
  else if old ∈ keys ∧ 0 < f old then max 1 (100 - 100 * f old / f best)
  else 101

private theorem threshold_iff (raw : Int × Int) (best old : Heading)
    (positive : 0 < Heading.score (s.offset raw) best) (m : Fin 101) :
    s.threshold keys raw best old ≤ m.val ↔ s.retain keys m raw best old := by
  by_cases eq : old = best
  · simp [threshold,retain,eq]
  by_cases ok : old ∈ keys ∧ 0 < Heading.score (s.offset raw) old
  · simp [threshold,retain,eq,ok.1,ok.2,← Nat.le_div_iff_mul_le positive]
    omega
  simp [threshold,retain,eq,ok]
  exact ⟨fun h => (Nat.not_le_of_gt m.isLt h).elim,
    fun h => (ok ⟨h.1.1.2,h.1.2⟩).elim⟩

/-- First margin that preserves the previous button, or 101 if none can.
Below that threshold the nearest heading must pass its press gate. -/
private def splitAt (raw : Int × Int) (best : Heading) (prev : Option Heading) : Nat :=
  match prev with
  | none => 101
  | some k => if (gate k).release < s.read raw then s.threshold keys raw best k else 101

private theorem splitAt_iff (raw : Int × Int) (best : Heading) (prev : Option Heading)
    (hit : s.heading keys raw = some best) (m : Fin 101) :
    s.splitAt keys gate raw best prev ≤ m.val ↔
      prev.any (fun k => s.retain keys m raw best k && (gate k).release < s.read raw) := by
  have spec := s.heading_spec keys raw
  rw [hit] at spec
  cases prev with
  | none => simp [splitAt]
  | some k =>
    by_cases held : (gate k).release < s.read raw
    · simp [splitAt,held,s.threshold_iff keys raw best k spec.2.2.1 m]
    · simp [splitAt,held]

/-- Exact range for one change. The stop is exclusive. An empty range
identifies a change that no margin can produce from the given state. -/
def limit (prev : Option Heading) (o : Observation Id) : Band Id :=
  match s.heading keys o.raw with
  | none => ⟨"",0,some (if o.expected = none then 101 else 0),o.id⟩
  | some best =>
    let cut := s.splitAt keys gate o.raw best prev
    let fresh := if (gate best).press ≤ s.read o.raw then some best else none
    ⟨"",if fresh = o.expected then 0 else cut,
      some (if prev = o.expected then 101 else cut),o.id⟩

theorem limit_iff (prev : Option Heading) (o : Observation Id) (m : Fin 101) :
    (s.limit keys gate prev o).accepts m.val ↔
      s.next keys gate m prev o.raw = o.expected := by
  rw [next_eq]
  unfold limit
  cases h : s.heading keys o.raw with
  | none =>
    cases eq : o.expected <;> simp [Band.accepts]
  | some best =>
    simp only [Option.bind_some,Band.accepts,Option.any_some,Bool.not_eq_true',
      Bool.and_eq_true,decide_eq_true_eq,decide_eq_false_iff_not,
      ← s.splitAt_iff keys gate o.raw best prev h m]
    generalize (if (gate best).press ≤ s.read o.raw then some best else none) = fresh
    by_cases a : fresh = o.expected <;> by_cases b : prev = o.expected <;>
      by_cases c : s.splitAt keys gate o.raw best prev ≤ m.val <;> simp [a,b,c] <;> omega

/-- Constrain every transition using the preceding requested button.
Start a separate list after each cancellation. -/
def limits : Option Heading → List (Observation Id) → List (Band Id)
  | _, [] => []
  | prev, o :: os => s.limit keys gate prev o :: limits o.expected os

/-- Replay raw readings in order. The first entry is the initial button. -/
def trace (m : Fin 101) (prev : Option Heading) (os : List (Observation Id)) :=
  (os.map Observation.raw).scanl (s.next keys gate m) prev

theorem limits_iff (m : Fin 101) (prev : Option Heading) (os : List (Observation Id)) :
    (∀ b ∈ s.limits keys gate prev os, b.accepts m.val) ↔
      s.trace keys gate m prev os = prev :: os.map Observation.expected := by
  induction os generalizing prev with
  | nil => simp [limits,trace,List.scanl]
  | cons o os ih =>
    simp only [limits,List.forall_mem_cons,limit_iff,ih,trace,List.map_cons,List.scanl_cons,
      List.cons.injEq,true_and]
    constructor
    · rintro ⟨eq,rest⟩
      rw [eq]
      exact rest
    · intro rest
      have eq : s.next keys gate m prev o.raw = o.expected := by
        cases os <;> simp [List.scanl] at rest <;> first | exact rest | exact rest.1
      exact ⟨eq,eq ▸ rest⟩

/-- Intersect any number of recordings. A missing result means no
percentage works. Use Band.conflict on the same rows to find the IDs. -/
def tune (rows : List (Band Id)) : Option (Band Unit) :=
  Band.common ⟨"margin",0,some 101,()⟩ rows

theorem tune_spec (rows : List (Band Id)) :
    match tune rows with
    | none => ∀ m : Fin 101, ¬ ∀ b ∈ rows, b.accepts m.val
    | some out => out.accepts out.first ∧
        ∀ n, out.accepts n ↔ n < 101 ∧ ∀ b ∈ rows, b.accepts n := by
  have spec := Band.common_spec (O := Unit) ⟨"margin",0,some 101,()⟩ rows
  unfold tune
  cases h : Band.common (O := Unit) ⟨"margin",0,some 101,()⟩ rows <;> rw [h] at spec
  · intro m ok
    exact spec m.val ⟨by simp [Band.accepts],ok⟩
  · exact ⟨spec.1,fun n => by simpa [Band.accepts] using spec.2.2.2 n⟩

/-- Select a usable margin with the smallest change from a current setting. -/
def closest (rows : List (Band Id)) (target : Fin 101) : Option (Fin 101) := do
  let range ← tune rows
  let n ← range.closest? target.val
  if h : n < 101 then some ⟨n,h⟩ else none

theorem closest_spec (rows : List (Band Id)) (target : Fin 101) :
    match closest rows target with
    | none => ∀ m : Fin 101, ¬ ∀ b ∈ rows, b.accepts m.val
    | some m => (∀ b ∈ rows, b.accepts m.val) ∧
        ∀ k : Fin 101, (∀ b ∈ rows, b.accepts k.val) → k ≠ m →
          (m.val - target.val) + (target.val - m.val) <
            (k.val - target.val) + (target.val - k.val) := by
  have spec := tune_spec rows
  unfold closest
  cases h : tune rows <;> rw [h] at spec
  · exact spec
  next range =>
    have near := range.closest?_spec target.val
    dsimp only [Bind.bind,Option.bind]
    cases eq : range.closest? target.val <;> rw [eq] at near
    · exact (near _ spec.1).elim
    next n =>
      have ok := (spec.2 n).mp near.1
      simp only [dite_eq_left ok.1]
      refine ⟨ok.2,fun k pass ne => near.2 k.val ((spec.2 _).mpr ⟨k.isLt,pass⟩) ?_⟩
      exact fun e => ne (Fin.ext e)

end Gamelib.Analog.Stick
