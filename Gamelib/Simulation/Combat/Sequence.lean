import Gamelib.Simulation.Combat.Feedback

/-! Resolve overlapping actions before updating a shared HUD or scheduling their cues. -/

namespace Gamelib.Combat

variable {I C T H : Type} [DecidableEq I] [DecidableEq C] {catalog : Catalog I C}

/-- One action on the shared clock. Samples, cancellation and feedback callbacks
use ticks relative to this action's start. -/
structure Activation (catalog : Catalog I C) (T H : Type) where
  start : Nat
  action : Action
  samples : Timeline Nat (Contact T)
  binding : HitFeedback catalog T H
  cancel : Option Nat := none

namespace Activation

/-- The index is the activation's zero-based position in the supplied list.
The sample retains its original action-relative tick and boxes. -/
structure Selected (catalog : Catalog I C) (T H : Type) where
  index : Nat
  source : Activation catalog T H
  sample : Timed Nat (Contact T)

namespace Selected
variable (hit : Selected catalog T H)

def tick := hit.source.start + hit.sample.atTime

def cause := (hit.index,hit.sample.event.target)

/-- Keep response delays relative to the hit, including cues after a cancellation. -/
def cues : Timeline Nat (Cue (Nat × T) C I) :=
  let sample : Timed Nat (Contact (Nat × T)) :=
    ⟨hit.tick,hit.cause,hit.sample.event.hitbox,hit.sample.event.hurtbox⟩
  (hit.source.binding.responses hit.sample).map (·.cue sample)

end Selected

variable [DecidableEq T] [Hashable T] (actions : List (Activation catalog T H))

private def selected :=
  actions.zipIdx.flatMap fun (a,i) =>
    (a.action.hits a.samples a.cancel).map fun h => Selected.mk i a h

/-- Take the first hit per target within each action, then order the hits by
absolute tick. Ties follow activation list order, then local sample order. -/
def hits := TimeOrder.sort Selected.tick (selected actions)

theorem mem_hits (hit : Selected catalog T H) :
    hit ∈ hits actions ↔ actions[hit.index]? = some hit.source ∧
      hit.sample ∈ hit.source.action.hits hit.source.samples hit.source.cancel := by
  obtain ⟨i,a,h⟩ := hit
  simp only [hits,TimeOrder.mem_sort,selected,List.mem_flatMap,Prod.exists,
    List.mem_zipIdx_iff_getElem?,List.mem_map,Selected.mk.injEq]
  grind

theorem hits_ordered : (hits actions).Pairwise fun a b => a.tick ≤ b.tick :=
  TimeOrder.sort_ordered _ _

/-- A target can occur in several activations but at most once in any one. -/
theorem hits_nodup : ((hits actions).map Selected.cause).Nodup := by
  apply ((TimeOrder.sort_perm Selected.tick (selected actions)).map Selected.cause).nodup_iff.mpr
  rw [List.Nodup,List.pairwise_map,selected,List.pairwise_flatMap]
  constructor
  · rintro ⟨a,i⟩ _
    have unique := a.action.hits_nodup a.samples a.cancel
    rw [List.Nodup,List.pairwise_map] at unique
    simpa [List.pairwise_map,Selected.cause] using unique
  · have sorted := List.pairwise_lt_range (n := actions.length)
    rw [List.range_eq_range',← List.zipIdx_map_snd 0 actions,List.pairwise_map] at sorted
    apply sorted.imp
    rintro ⟨a,i⟩ ⟨b,j⟩ lt x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact fun eq => Nat.ne_of_lt lt (congrArg Prod.fst eq)

theorem hits_at_tick (t : Nat) :
    (hits actions).filter (·.tick == t) =
      (actions.zipIdx.flatMap fun (a,i) =>
        (a.action.hits a.samples a.cancel).map fun h => Selected.mk i a h).filter (·.tick == t) :=
  TimeOrder.sort_at_tick _ _ _

/-- Apply the hit's own feedback rule to the shared state. -/
def update (state : H) (hit : Selected catalog T H) :=
  hit.source.binding.update state hit.sample

variable (initial : H)

/-- Apply HUD changes in global hit order. For cues due at the same tick,
preserve global hit order and then the response order within that hit. -/
def feedback : HitReport (Nat × T) H C I :=
  let rows := hits actions
  let states := rows.scanl update initial
  { state := states.getLast List.scanl_ne_nil
    hud := List.zipWith (fun h state => ⟨h.tick,h.cause,state⟩) rows states.tail
    cues := TimeOrder.sort Timed.atTime (rows.flatMap Selected.cues) }

theorem feedback_state :
    (feedback actions initial).state = (hits actions).foldl update initial :=
  List.getLast_scanl _

theorem feedback_hud_length : (feedback actions initial).hud.length = (hits actions).length := by
  simp [feedback]

/-- Each snapshot reflects the prefix of the merged hit order through this hit. -/
theorem feedback_hud_at {i : Nat} {hit : Selected catalog T H}
    (found : (hits actions)[i]? = some hit) :
    (feedback actions initial).hud[i]? =
      some ⟨hit.tick,hit.cause,((hits actions).take (i+1)).foldl update initial⟩ := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp found
  simp [feedback,lt]

theorem feedback_hud_ordered :
    (feedback actions initial).hud.Pairwise fun x y => x.atTime ≤ y.atTime := by
  have ordered := hits_ordered actions
  simp only [List.pairwise_iff_getElem] at ordered ⊢
  intro i j hi hj lt
  simp [feedback] at hi hj ⊢
  exact ordered _ _ hi hj lt

theorem feedback_cues_ordered :
    (feedback actions initial).cues.Pairwise fun x y => x.atTime ≤ y.atTime :=
  TimeOrder.sort_ordered _ _

theorem feedback_at_tick (t : Nat) :
    (feedback actions initial).cues.filter (·.atTime == t) =
      ((hits actions).flatMap Selected.cues).filter (·.atTime == t) :=
  TimeOrder.sort_at_tick _ _ _

theorem feedback_bound {c : Timed Nat (Cue (Nat × T) C I)}
    (emitted : c ∈ (feedback actions initial).cues) :
    catalog.issue c.event.asset c.event.channel = none := by
  simp only [feedback,TimeOrder.mem_sort,List.mem_flatMap,Selected.cues,List.mem_map] at emitted
  obtain ⟨_,_,r,_,rfl⟩ := emitted
  exact r.slot.ref.valid

/-- One activation agrees with placing its standalone report at the start tick. -/
theorem feedback_singleton (a : Activation catalog T H) :
    feedback [a] initial =
      (a.action.feedback a.samples a.binding initial a.cancel).atStart a.start 0 := by
  let localHits := a.action.hits a.samples a.cancel
  have ordered : hits [a] = localHits.map (Selected.mk 0 a) := by
    simp [hits,selected,List.zipIdx_cons,localHits]
    apply TimeOrder.sort_of_ordered
    simpa [List.pairwise_map,Selected.tick] using a.action.hits_ordered a.samples a.cancel
  simp only [feedback,ordered,List.scanl_map,update,List.zipWith_map_left,Selected.cause,
    Selected.tick,Action.feedback,HitReport.atStart,localHits,List.flatMap_map]
  congr 1
  · simp [List.map_zipWith]
  · simp only [TimeOrder.sort]
    rw [List.map_mergeSort (s := fun x y => decide (x.atTime ≤ y.atTime))
      (by intros; simp)]
    simp [List.map_flatMap,Selected.cues,Response.cue,Selected.cause,Selected.tick,
      Function.comp_def,Nat.add_assoc]

end Activation
end Gamelib.Combat
