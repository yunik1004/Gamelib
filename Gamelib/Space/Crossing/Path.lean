import Gamelib.Space.Crossing.Leg

/-! Check a piecewise linear path against directed gates. -/

namespace Gamelib.Crossing

variable {E : Type} (mode : Crossing)

/-- Skip geometry after the cutoff. Earlier legs may straddle the cutoff. -/
def visibleLeg (a b : Sample) (gates : List (Gate E)) (cutoff : Option Rat) :
    Timeline Rat E :=
  if cutoff.all (a.atTime < ·) then
    (mode.sweepLeg a b gates).filter fun x => cutoff.all (x.atTime < ·)
  else []

private def walk (gates : List (Gate E)) (cutoff : Option Rat)
    (a : Sample) (rev : Timeline Rat E) : List Sample → Option (Timeline Rat E)
  | [] => some rev.reverse
  | b :: rest =>
    if a.atTime < b.atTime then
      walk gates cutoff b ((mode.visibleLeg a b gates cutoff).reverseAux rev) rest
    else none

/-- Interpolate linearly between consecutive positions. Return absolute hit
times strictly before the optional cutoff. Reject any nonincreasing sample
time, including one beyond the cutoff. -/
def sweepPath (start : Sample) (rest : List Sample) (gates : List (Gate E))
    (cutoff : Option Rat := none) : Option (Timeline Rat E) :=
  walk mode gates cutoff start [] rest

variable (a b : Sample) (rest : List Sample) (gates : List (Gate E)) (cutoff : Option Rat)

private theorem walk_eq (rev : Timeline Rat E) :
    walk mode gates cutoff a rev rest =
      (mode.sweepPath a rest gates cutoff).map (rev.reverse ++ ·) := by
  unfold sweepPath
  induction rest generalizing a rev with
  | nil => simp [walk]
  | cons b rest ih =>
    rw [walk, walk]
    split
    · rw [ih, ih b (List.reverseAux _ [])]
      simp [List.reverseAux_eq, Function.comp_def]
    · rfl

@[simp] theorem sweepPath_nil :
    mode.sweepPath a [] gates cutoff = some [] := rfl

theorem sweepPath_cons :
    mode.sweepPath a (b :: rest) gates cutoff =
      if a.atTime < b.atTime then
        (mode.sweepPath b rest gates cutoff).map (mode.visibleLeg a b gates cutoff ++ ·)
      else none := by
  rw [sweepPath, walk]
  split
  · rw [walk_eq]
    simp [List.reverseAux_eq]
  · rfl

/-- Success depends only on the sample clock. -/
theorem sweepPath_isSome_iff :
    (mode.sweepPath a rest gates cutoff).isSome ↔
      (a :: rest).Pairwise (fun x y => x.atTime < y.atTime) := by
  induction rest generalizing a with
  | nil => simp
  | cons b rest ih =>
    rw [sweepPath_cons, List.pairwise_cons]
    split
    · rw [Option.isSome_map, ih]
      refine ⟨fun h => ⟨?_,h⟩,And.right⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · assumption
      · have prior : b.atTime < x.atTime := (List.pairwise_cons.mp h).1 x mem
        grind
    · simp_all

variable {hits : Timeline Rat E}

private theorem orderedFrom (ok : mode.sweepPath a rest gates cutoff = some hits) :
    hits.Pairwise (fun x y => x.atTime ≤ y.atTime) ∧
      a.atTime ≤ (rest.getLast?.getD a).atTime ∧
      ∀ x ∈ hits, a.atTime ≤ x.atTime ∧ x.atTime ≤ (rest.getLast?.getD a).atTime := by
  induction rest generalizing a hits with
  | nil => simp_all
  | cons b rest ih =>
    rw [sweepPath_cons] at ok
    split at ok
    case isFalse => contradiction
    rename_i forward
    obtain ⟨tail,found,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨ordered,last,bounds⟩ := ih b found
    have sub : (mode.visibleLeg a b gates cutoff).Sublist (mode.sweepLeg a b gates) := by
      unfold visibleLeg
      split
      · exact List.filter_sublist
      · exact List.nil_sublist _
    rw [List.pairwise_append,List.getLast?_cons,Option.getD_some]
    refine ⟨⟨(mode.sweepLeg_ordered a b gates forward).sublist sub,ordered,?_⟩,
      Rat.le_trans (Rat.le_of_lt forward) last,?_⟩
    · intro x hx y hy
      exact Rat.le_trans (mode.sweepLeg_bounds a b gates forward (sub.subset hx)).2 (bounds y hy).1
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨lo,hi⟩ := mode.sweepLeg_bounds a b gates forward (sub.subset h)
        exact ⟨lo,Rat.le_trans hi last⟩
      · obtain ⟨lo,hi⟩ := bounds x h
        exact ⟨Rat.le_trans (Rat.le_of_lt forward) lo,hi⟩

/-- Hit times never decrease, even across adjacent legs. -/
theorem sweepPath_ordered (ok : mode.sweepPath a rest gates cutoff = some hits) :
    hits.Pairwise (fun x y => x.atTime ≤ y.atTime) :=
  (orderedFrom mode a rest gates cutoff ok).1

/-- Each crossing falls between the first and last sample times, inclusive. -/
theorem sweepPath_bounds (ok : mode.sweepPath a rest gates cutoff = some hits)
    {x : Timed Rat E} (mem : x ∈ hits) :
    a.atTime ≤ x.atTime ∧ x.atTime ≤ (rest.getLast?.getD a).atTime :=
  (orderedFrom mode a rest gates cutoff ok).2.2 x mem

private theorem visibleLeg_cutoff (forward : a.atTime < b.atTime) :
    mode.visibleLeg a b gates cutoff =
      (mode.visibleLeg a b gates none).filter (fun hit => cutoff.all (hit.atTime < ·)) := by
  simp [visibleLeg]
  intro skipped hit mem
  have lower := (mode.sweepLeg_bounds a b gates forward mem).1
  cases cutoff <;> simp_all <;> grind

/-- A cutoff keeps exactly the hits strictly before it, in order.
Any clock error still rejects the entire path, even beyond the cutoff. -/
theorem sweepPath_cutoff :
    mode.sweepPath a rest gates cutoff =
      (mode.sweepPath a rest gates none).map
        (fun hits => hits.filter fun hit => cutoff.all (hit.atTime < ·)) := by
  induction rest generalizing a with
  | nil => simp
  | cons b rest ih =>
    rw [sweepPath_cons,sweepPath_cons]
    split
    · rename_i forward
      rw [ih,mode.visibleLeg_cutoff a b gates cutoff forward]
      simp [Function.comp_def,List.filter_append]
    · rfl

/-- Both parts use the same absolute cutoff. The second starts at the last
sample of the first. An invalid time in either part rejects the whole path. -/
theorem sweepPath_append {E : Type} (mode : Crossing) (start : Sample)
    (left right : List Sample) (gates : List (Gate E)) (cutoff : Option Rat) :
    mode.sweepPath start (left ++ right) gates cutoff = (do
      let xs ← mode.sweepPath start left gates cutoff
      let ys ← mode.sweepPath (left.getLast?.getD start) right gates cutoff
      pure (xs ++ ys)) := by
  induction left generalizing start with
  | nil => simp
  | cons b rest ih =>
    rw [List.cons_append,sweepPath_cons,sweepPath_cons,List.getLast?_cons,Option.getD_some]
    split
    · rw [ih]
      cases mode.sweepPath b rest gates cutoff <;>
        cases mode.sweepPath (rest.getLast?.getD b) right gates cutoff <;>
        simp [List.append_assoc]
    · rfl

end Gamelib.Crossing
