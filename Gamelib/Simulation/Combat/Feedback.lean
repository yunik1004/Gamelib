import Gamelib.Presentation.Feedback.Rules
import Gamelib.Presentation.SlotBatch
import Gamelib.Simulation.Combat

/-! Drive HUD updates and catalog-bound cues from the same selected combat hits. -/

namespace Gamelib.Combat

variable {I C T H : Type}

section Binding
variable [DecidableEq I] [DecidableEq C] {catalog : Catalog I C}

/-- A channel-specific asset and the number of ticks to wait after a hit. -/
structure Response (catalog : Catalog I C) where
  slot : catalog.BoundSlot
  delay : Nat := 0

/-- Bind a reference to its own channel. A response can also use a slot
from `Catalog.bindSlots` when the channel comes from runtime data. -/
def Response.on (channel : C) (asset : SlotRef catalog channel) (delay : Nat := 0) :
    Response catalog := ⟨⟨channel,asset⟩,delay⟩

/-- Within one activation, each target identifies one selected hit. -/
def Response.cue (response : Response catalog) (hit : Timed Nat (Contact T)) :
    Timed Nat (Cue T C I) :=
  ⟨hit.atTime + response.delay,hit.event.target,response.slot.channel,response.slot.ref.id⟩

/-- Use the selected contact for both the HUD update and the list of responses.
A hit can trigger multiple assets on the same channel. -/
structure HitFeedback (catalog : Catalog I C) (T H : Type) where
  update : H → Timed Nat (Contact T) → H
  responses : Timed Nat (Contact T) → List (Response catalog) := fun _ => []

end Binding

/-- The final HUD state, the target and updated state at each hit, and all
scheduled cues in chronological order. `Action.feedback` returns relative ticks. -/
structure HitReport (T H C I : Type) where
  state : H
  hud : Timeline Nat (T × H)
  cues : Timeline Nat (Cue T C I)
  deriving DecidableEq, Repr

namespace HitReport
variable {A : Type} (report : HitReport T H C I) (start : Nat) (activation : A)

/-- Place one action on a shared clock. Tag HUD targets and cue causes with
the same activation ID. Use distinct IDs for different actions, including
simultaneous ones. The caller supplies the HUD state at the start of each action. -/
def atStart : HitReport (A × T) H C I :=
  { state := report.state
    hud := report.hud.map fun x => ⟨start + x.atTime,(activation,x.event.1),x.event.2⟩
    cues := report.cues.map fun x =>
      ⟨start + x.atTime,(activation,x.event.cause),x.event.channel,x.event.asset⟩ }

@[simp] theorem atStart_state : (report.atStart start activation).state = report.state := rfl

/-- Shifting a report preserves the order of HUD updates, including ties. -/
theorem atStart_hud_ordered_iff :
    ((report.atStart start activation).hud.Pairwise fun x y => x.atTime ≤ y.atTime) ↔
      report.hud.Pairwise fun x y => x.atTime ≤ y.atTime := by
  simp [atStart,List.pairwise_map]

theorem atStart_cues_ordered_iff :
    ((report.atStart start activation).cues.Pairwise fun x y => x.atTime ≤ y.atTime) ↔
      report.cues.Pairwise fun x y => x.atTime ≤ y.atTime := by
  simp [atStart,List.pairwise_map]

theorem mem_atStart_cues (c : Timed Nat (Cue (A × T) C I)) :
    c ∈ (report.atStart start activation).cues ↔
      ∃ x ∈ report.cues, c.atTime = start + x.atTime ∧
        c.event.cause = (activation,x.event.cause) ∧ c.event.channel = x.event.channel ∧
        c.event.asset = x.event.asset := by
  obtain ⟨_,⟨_,_,_⟩⟩ := c
  simp [atStart,eq_comm]

theorem atStart_bound [DecidableEq I] [DecidableEq C] {catalog : Catalog I C}
    (bound : ∀ c ∈ report.cues, catalog.issue c.event.asset c.event.channel = none)
    {c : Timed Nat (Cue (A × T) C I)} (emitted : c ∈ (report.atStart start activation).cues) :
    catalog.issue c.event.asset c.event.channel = none := by
  obtain ⟨x,h,_,_,ch,id⟩ := (report.mem_atStart_cues start activation c).mp emitted
  rw [ch,id]
  exact bound x h

/-- Actions with different activation IDs cannot attribute cues to the same cause. -/
theorem atStart_distinct_causes (other : HitReport T H C I) (later : Nat) {id : A}
    (different : activation ≠ id) {x y : Timed Nat (Cue (A × T) C I)}
    (left : x ∈ (report.atStart start activation).cues)
    (right : y ∈ (other.atStart later id).cues) : x.event.cause ≠ y.event.cause := by
  obtain ⟨_,_,_,a,_⟩ := (report.mem_atStart_cues start activation x).mp left
  obtain ⟨_,_,_,b,_⟩ := (other.mem_atStart_cues later id y).mp right
  simp [a,b,different]

end HitReport

namespace Action
variable [DecidableEq I] [DecidableEq C] {catalog : Catalog I C}
  [DecidableEq T] [Hashable T] (action : Action) (samples : Timeline Nat (Contact T))
  (binding : HitFeedback catalog T H) (initial : H)

/-- Apply feedback once per hit. Cancellation stops new hits but preserves
delayed cues from earlier hits. For equal cue times, use hit order and then
response declaration order. -/
def feedback (cancel : Option Nat := none) : HitReport T H C I :=
  let hits := action.hits samples cancel
  let states := hits.scanl binding.update initial
  let cues := hits.flatMap fun hit => (binding.responses hit).map (·.cue hit)
  { state := states.getLast List.scanl_ne_nil
    hud := List.zipWith (fun x s => ⟨x.atTime,x.event.target,s⟩) hits states.tail
    cues := TimeOrder.sort Timed.atTime cues }

theorem feedback_state (cancel : Option Nat) :
    (action.feedback samples binding initial cancel).state =
      (action.hits samples cancel).foldl binding.update initial :=
  List.getLast_scanl _

theorem feedback_hud_length (cancel : Option Nat) :
    (action.feedback samples binding initial cancel).hud.length =
      (action.hits samples cancel).length := by
  simp [feedback]

/-- A HUD snapshot includes all hits up to and including the selected row. -/
theorem feedback_hud_at (cancel : Option Nat) {i : Nat} {hit : Timed Nat (Contact T)}
    (found : (action.hits samples cancel)[i]? = some hit) :
    (action.feedback samples binding initial cancel).hud[i]? =
      some ⟨hit.atTime,hit.event.target,
        ((action.hits samples cancel).take (i+1)).foldl binding.update initial⟩ := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp found
  simp [feedback,lt]

theorem feedback_hud_ordered (cancel : Option Nat) :
    (action.feedback samples binding initial cancel).hud.Pairwise fun x y => x.atTime ≤ y.atTime := by
  have ordered := action.hits_ordered samples cancel
  simp only [List.pairwise_iff_getElem] at ordered ⊢
  intro i j hi hj lt
  simp [feedback] at hi hj ⊢
  exact ordered _ _ hi hj lt

theorem mem_feedback_cues (cancel : Option Nat) (c : Timed Nat (Cue T C I)) :
    c ∈ (action.feedback samples binding initial cancel).cues ↔
      ∃ hit ∈ action.hits samples cancel, ∃ r ∈ binding.responses hit, r.cue hit = c := by
  simp [feedback]

theorem feedback_bound (cancel : Option Nat) {c : Timed Nat (Cue T C I)}
    (emitted : c ∈ (action.feedback samples binding initial cancel).cues) :
    catalog.issue c.event.asset c.event.channel = none := by
  obtain ⟨hit,_,r,_,rfl⟩ := (action.mem_feedback_cues samples binding initial cancel c).mp emitted
  exact r.slot.ref.valid

theorem feedback_ordered (cancel : Option Nat) :
    (action.feedback samples binding initial cancel).cues.Pairwise fun x y => x.atTime ≤ y.atTime :=
  TimeOrder.sort_ordered Timed.atTime _

/-- The cues at a tick retain duplicates, hit order and response order. -/
theorem feedback_at_tick (cancel : Option Nat) (tick : Nat) :
    (action.feedback samples binding initial cancel).cues.filter (·.atTime == tick) =
      ((action.hits samples cancel).flatMap fun hit =>
        (binding.responses hit).map (·.cue hit)).filter (·.atTime == tick) :=
  TimeOrder.sort_at_tick Timed.atTime _ tick

end Action
end Gamelib.Combat
