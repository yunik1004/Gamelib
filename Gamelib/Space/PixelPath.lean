import Gamelib.Space.PixelSlide
import Gamelib.Time.Settings.Sampling

namespace Gamelib

/-- First pair of key times that repeats or runs backward. -/
def PixelPath.issue (start : Nat) : Timeline Nat Point2 → Option (Nat × Nat)
  | [] => none
  | k::ks => if start < k.atTime then issue k.atTime ks else some (start,k.atTime)

/-- One anchor and zero or more later destinations, in absolute ticks. -/
structure PixelPath where
  first : Timed Nat Point2
  rest : Timeline Nat Point2
  valid : PixelPath.issue first.atTime rest = none := by first | rfl | decide

namespace PixelPath
variable (p : PixelPath)

def prepare (first : Timed Nat Point2) (rest : Timeline Nat Point2) :
    Except (Nat × Nat) PixelPath :=
  match h : issue first.atTime rest with
  | some pair => .error pair
  | none => .ok ⟨first,rest,h⟩

theorem issue_none (start : Nat) (ks : Timeline Nat Point2) :
    issue start ks = none ↔ (start :: ks.map Timed.atTime).Pairwise (· < ·) := by
  induction ks generalizing start with
  | nil => simp [issue]
  | cons k ks ih =>
    rw [issue,List.map_cons,List.pairwise_cons]
    split
    · rename_i lt
      rw [ih]
      refine ⟨fun tail => ⟨?_,tail⟩,And.right⟩
      intro t m
      rcases List.mem_cons.mp m with rfl | m
      · exact lt
      exact Nat.lt_trans lt ((List.pairwise_cons.mp tail).1 t m)
    · simp; grind

private def leg (a b : Timed Nat Point2) (h : a.atTime < b.atTime) : PixelSlide :=
  ⟨⟨a.atTime,b.atTime,h⟩,a.event,b.event⟩

private def sample (t : Nat) (a : Timed Nat Point2) : Timeline Nat Point2 → Point2
  | [] => a.event
  | b::bs =>
    if h : a.atTime < b.atTime then
      if t ≤ b.atTime then (leg a b h).position t else sample t b bs
    else a.event

private def times (a : Timed Nat Point2) : Timeline Nat Point2 → List Nat
  | [] => []
  | b::bs =>
    if h : a.atTime < b.atTime then (leg a b h).ticks ++ times b bs else []

def position (t : Nat) := sample t p.first p.rest
def ticks := times p.first p.rest

private theorem before (a : Timed Nat Point2) (ks : Timeline Nat Point2)
    {t : Nat} (le : t ≤ a.atTime) : sample t a ks = a.event := by
  cases ks with
  | nil => rfl
  | cons b bs =>
    rw [sample]
    split
    · rename_i h
      rw [ite_eq_left (by omega)]
      exact (leg a b h).position_before le
    · rfl

private theorem after (a : Timed Nat Point2) (ks : Timeline Nat Point2)
    {t : Nat} (mem : t ∈ times a ks) : a.atTime < t := by
  induction ks generalizing a with
  | nil => simp [times] at mem
  | cons b bs ih =>
    rw [times] at mem
    split at mem
    · rename_i h
      rcases List.mem_append.mp mem with m | m
      · exact ((leg a b h).tick_bounds m).1
      · exact Nat.lt_trans h (ih b m)
    · contradiction

private theorem ordered (a : Timed Nat Point2) (ks : Timeline Nat Point2) :
    (times a ks).Pairwise (· < ·) := by
  induction ks generalizing a with
  | nil => simp [times]
  | cons b bs ih =>
    rw [times]
    split
    · rename_i h
      rw [List.pairwise_append]
      refine ⟨(leg a b h).ticks_ordered,ih b,fun t mt u mu => ?_⟩
      exact Nat.lt_of_le_of_lt ((leg a b h).tick_bounds mt).2 (after b bs mu)
    · simp

theorem ticks_ordered : p.ticks.Pairwise (· < ·) := ordered _ _

private theorem sample_tail (a b : Timed Nat Point2) (bs : Timeline Nat Point2)
    (h : a.atTime < b.atTime) {t : Nat} (le : b.atTime ≤ t) :
    sample t a (b::bs) = sample t b bs := by
  rw [sample,dite_eq_left h]
  split
  · rename_i rev
    rw [before b bs rev]
    exact (leg a b h).position_after le
  · rfl

private theorem mem_times (a : Timed Nat Point2) (ks : Timeline Nat Point2) (t : Nat) :
    t ∈ times a ks ↔ sample t a ks ≠ sample (t-1) a ks := by
  induction ks generalizing a with
  | nil => simp [times,sample]
  | cons b bs ih =>
    rw [times]
    split
    · rename_i h
      rw [List.mem_append]
      by_cases le : t ≤ b.atTime
      · have no : t ∉ times b bs := fun m => Nat.not_lt_of_ge le (after b bs m)
        rw [sample,sample,dite_eq_left h,dite_eq_left h,ite_eq_left le,
          ite_eq_left (by omega),(leg a b h).mem_ticks]
        simp [no]
      · have no : t ∉ (leg a b h).ticks := fun m => le ((leg a b h).tick_bounds m).2
        rw [sample_tail a b bs h (by omega : b.atTime ≤ t),
          sample_tail a b bs h (by omega : b.atTime ≤ t-1),ih]
        simp [no]
    · rename_i bad
      simp [sample,bad]

theorem mem_ticks (t : Nat) : t ∈ p.ticks ↔ p.position t ≠ p.position (t-1) :=
  mem_times _ _ _

private theorem lower {b k : Timed Nat Point2} {bs : Timeline Nat Point2}
    (valid : issue b.atTime bs = none) (m : k ∈ b::bs) : b.atTime ≤ k.atTime := by
  rcases List.mem_cons.mp m with rfl | tail
  · exact Nat.le_refl _
  exact Nat.le_of_lt ((List.pairwise_cons.mp ((issue_none ..).mp valid)).1 _
    (List.mem_map_of_mem tail))

private theorem key (a : Timed Nat Point2) (ks : Timeline Nat Point2)
    (valid : issue a.atTime ks = none) (k : Timed Nat Point2) (mem : k ∈ a::ks) :
    sample k.atTime a ks = k.event := by
  induction ks generalizing a with
  | nil => obtain rfl := List.mem_singleton.mp mem; rfl
  | cons b bs ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact before _ _ (Nat.le_refl _)
    rw [issue] at valid
    split at valid
    · rename_i h
      rw [sample_tail a b bs h (lower valid m)]
      exact ih b valid m
    · contradiction

theorem at_key (k : Timed Nat Point2) (mem : k ∈ p.first::p.rest) :
    p.position k.atTime = k.event := key _ _ p.valid _ mem

/-- Hold the first point before the path starts. -/
theorem position_before {t : Nat} (le : t ≤ p.first.atTime) :
    p.position t = p.first.event := before _ _ le

private theorem hold (a : Timed Nat Point2) (ks : Timeline Nat Point2)
    (valid : issue a.atTime ks = none) (last : Timed Nat Point2)
    (endKey : (a::ks).getLast? = some last) (t : Nat) (le : last.atTime ≤ t) :
    sample t a ks = last.event := by
  induction ks generalizing a with
  | nil => simp at endKey; subst last; rfl
  | cons b bs ih =>
    rw [issue] at valid
    split at valid
    · rename_i h
      have tail : (b::bs).getLast? = some last := by simpa using endKey
      have bound := lower valid (List.mem_of_getLast? tail)
      rw [sample_tail a b bs h (Nat.le_trans bound le)]
      exact ih b valid tail
    · contradiction

theorem position_after {last : Timed Nat Point2} {t : Nat}
    (endKey : (p.first::p.rest).getLast? = some last) (le : last.atTime ≤ t) :
    p.position t = last.event := hold _ _ p.valid _ endKey _ le

def changes {A : Type} (render : Point2 → A) : Timeline Nat A :=
  p.ticks.map fun t => ⟨t,render (p.position t)⟩

-- Render one leg at a time. Keep the output in reverse order until the
-- last key so long paths use constant stack space.
private def collectLegs {A : Type} (emit : PixelSlide → List A) (a : Timed Nat Point2)
    (acc : List A) : Timeline Nat Point2 → List A
  | [] => acc.reverse
  | b::bs =>
    if h : a.atTime < b.atTime then
      collectLegs emit b ((emit (leg a b h)).reverseAux acc) bs
    else acc.reverse

private def collectTicks := collectLegs PixelSlide.ticks p.first [] p.rest

@[csimp] private theorem ticks_fast : ticks = collectTicks := by
  have go (a : Timed Nat Point2) (acc : List Nat) (ks : Timeline Nat Point2) :
      collectLegs PixelSlide.ticks a acc ks = acc.reverse ++ times a ks := by
    induction ks generalizing a acc with
    | nil => simp [collectLegs,times]
    | cons b bs ih =>
      rw [collectLegs,times]
      split <;> simp [ih,List.reverseAux_eq]
  funext path
  exact (go path.first [] path.rest).symm

private def compile (path : PixelPath) {A : Type} (render : Point2 → A) :=
  collectLegs (fun s => s.changes render) path.first [] path.rest

@[csimp] private theorem changes_fast : @changes = @compile := by
  funext path A render
  have go (a : Timed Nat Point2) (acc : Timeline Nat A) (ks : Timeline Nat Point2) :
      collectLegs (fun s => s.changes render) a acc ks =
        acc.reverse ++ (times a ks).map (fun t => Timed.mk t (render (sample t a ks))) := by
    induction ks generalizing a acc with
    | nil => simp [collectLegs,times]
    | cons b bs ih =>
      rw [collectLegs,times]
      split
      · rename_i h
        rw [ih,List.reverseAux_eq,List.reverse_append,List.reverse_reverse,
          List.append_assoc,List.map_append,PixelSlide.changes]
        apply congrArg (acc.reverse ++ ·)
        congr 1
        · apply List.map_congr_left
          intro t m
          have le : t ≤ b.atTime := ((leg a b h).tick_bounds m).2
          rw [sample,dite_eq_left h,ite_eq_left le]
        · apply List.map_congr_left
          intro t m
          rw [sample_tail a b bs h (Nat.le_of_lt (after b bs m))]
      · simp
  exact (go path.first [] path.rest).symm

theorem replay {A : Type} (render : Point2 → A) (t : Nat) :
    Timed.valueAt (render p.first.event) (p.changes render) t = render (p.position t) := by
  rw [← p.position_before (t := 0) (Nat.zero_le _)]
  exact PixelSlide.replayTicks p.position p.ticks p.mem_ticks render t

section
variable {A B : Type} (tracks : List (PixelPath × (Point2 → A))) (render : List A → B)

/-- Combine independently moving objects in input order. Each object supplies
its own geometry. The pair contains the initial scene and its updates. -/
def synchronize : B × Timeline Nat B :=
  let inputs := tracks.map fun (path,build) => (build path.first.event,path.changes build)
  (render (inputs.map Prod.fst),Timed.combineMany inputs render)

theorem synchronize_replay (t : Nat) :
    let scene := synchronize tracks render
    Timed.valueAt scene.1 scene.2 t =
      render (tracks.map fun (path,build) => build (path.position t)) := by
  simp only [synchronize,Timed.combineMany_replay]
  simp [List.map_map,Function.comp_def,replay]

theorem synchronize_times (t : Nat) :
    t ∈ (synchronize tracks render).2.map Timed.atTime ↔
      ∃ track ∈ tracks, track.1.position t ≠ track.1.position (t-1) := by
  simp only [synchronize,Timed.combineMany_times]
  have times (p : PixelPath) (build : Point2 → A) :
      (p.changes build).map Timed.atTime = p.ticks := by simp [changes,Function.comp_def]
  constructor
  · rintro ⟨track,m,h⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
    exact ⟨p,hp,(p.1.mem_ticks t).mp (by rwa [← times p.1 p.2])⟩
  · rintro ⟨p,m,h⟩
    exact ⟨_,List.mem_map_of_mem m,by simpa only [times,mem_ticks] using h⟩

theorem synchronize_ordered :
    ((synchronize tracks render).2.map Timed.atTime).Pairwise (· < ·) :=
  Timed.combineMany_ordered ..

end

end PixelPath
end Gamelib
