import Gamelib.Time.Playback
import Gamelib.Verification.Assignment
import Gamelib.Verification.Repair

namespace Gamelib.Booking
variable {I T C : Type} [DecidableEq C] (allowed : Booking I T → List C)

private def choices (b : Booking I T) := (allowed b).eraseDups.map (b,·)

private def coexist (a b : Booking I T × C) : Bool :=
  a.2 != b.2 || !a.1.slot.overlap b.1.slot

/-- One channel per input occurrence, fixed throughout its window. -/
def Routing (items : List (Booking I T)) (pairs : List (Booking I T × C)) : Prop :=
  pairs.map Prod.fst = items ∧
  (∀ p ∈ pairs, p.2 ∈ allowed p.1) ∧
  pairs.Pairwise (fun a b => a.2 = b.2 → Compatible a.1 b.1)

private theorem picks_iff (items : List (Booking I T)) (pairs : List (Booking I T × C)) :
    Assignment.Picks (items.map (choices allowed)) pairs ↔
      pairs.map Prod.fst = items ∧ ∀ p ∈ pairs, p.2 ∈ allowed p.1 := by
  induction items generalizing pairs with
  | nil => cases pairs <;> simp [Assignment.Picks]
  | cons b items ih =>
    cases pairs with
    | nil => simp [Assignment.Picks]
    | cons p ps =>
      rcases p with ⟨x,c⟩
      simp [Assignment.Picks,choices,ih]
      grind

private theorem valid_iff (items : List (Booking I T)) (pairs : List (Booking I T × C)) :
    Assignment.Valid coexist (items.map (choices allowed)) pairs ↔ Routing allowed items pairs := by
  simp only [Assignment.Valid,picks_iff,Routing,and_assoc]
  have eq (a b : Booking I T × C) :
      coexist a b = true ↔ (a.2 = b.2 → Compatible a.1 b.1) := by
    simp [coexist,Compatible]
    grind
  simp only [eq]

def Routable (items : List (Booking I T)) := ∃ pairs, Routing allowed items pairs

private theorem feasible_iff (items : List (Booking I T)) :
    Assignment.Feasible coexist (choices allowed) items ↔ Routable allowed items := by
  simp only [Assignment.Feasible,Routable,valid_iff]

/-- Assign a channel to each booking in input order. Equal channel IDs share
capacity across all supplied bookings. -/
def routeChannels (items : List (Booking I T)) : Option (List (Booking I T × C)) :=
  Assignment.solve coexist (items.map (choices allowed))

theorem routeChannels_valid {items : List (Booking I T)} {pairs : List (Booking I T × C)}
    (h : routeChannels allowed items = some pairs) : Routing allowed items pairs :=
  (valid_iff allowed items pairs).mp (Assignment.solve_valid coexist h)

theorem routeChannels_none_iff (items : List (Booking I T)) :
    routeChannels allowed items = none ↔ ¬ Routable allowed items := by
  simp only [routeChannels,Assignment.solve_none_iff,valid_iff,Routable,not_exists]

/-- Isolate an inclusion-minimal set of bookings that cannot share their channels. -/
def channelConflict (items : List (Booking I T)) : Option (List (Booking I T)) :=
  Assignment.conflict coexist (choices allowed) items

theorem channelConflict_none_iff (items : List (Booking I T)) :
    channelConflict allowed items = none ↔ Routable allowed items := by
  rw [channelConflict,Assignment.conflict_none_iff,feasible_iff]

theorem channelConflict_minimal {items core : List (Booking I T)}
    (h : channelConflict allowed items = some core) :
    core.Sublist items ∧ ¬ Routable allowed core ∧
    ∀ ys, ys.Sublist core → ys.length < core.length → Routable allowed ys := by
  simpa only [feasible_iff] using Assignment.conflict_minimal coexist (choices allowed) h

/-- Find a complete routing with booking i fixed to the requested channel. -/
def routeOn (items : List (Booking I T)) (i : Nat) (channel : C) :=
  Assignment.solveAt coexist (items.map (choices allowed)) i (fun p => p.2 == channel)

theorem routeOn_valid {items : List (Booking I T)} {i : Nat} {channel : C}
    {pairs : List (Booking I T × C)} (h : routeOn allowed items i channel = some pairs) :
    Routing allowed items pairs ∧ (pairs.map Prod.snd)[i]? = some channel := by
  obtain ⟨ok,p,atRow,eq⟩ := Assignment.solveAt_valid coexist h
  exact ⟨(valid_iff allowed items pairs).mp ok,by simp [atRow,beq_iff_eq.mp eq]⟩

/-- None marks a missing index. An empty list at an existing index means
the full queue cannot be routed. -/
def channelOptions (items : List (Booking I T)) (i : Nat) : Option (List C) :=
  items[i]?.map fun _ => Assignment.support coexist Prod.snd (items.map (choices allowed)) i

theorem channelOptions_iff {items : List (Booking I T)} {i : Nat} {options : List C}
    (h : channelOptions allowed items i = some options) (channel : C) :
    channel ∈ options ↔
      ∃ pairs, Routing allowed items pairs ∧ (pairs.map Prod.snd)[i]? = some channel := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Assignment.mem_support,valid_iff]

theorem channelOptions_routeOn {items : List (Booking I T)} {i : Nat} {options : List C}
    (h : channelOptions allowed items i = some options) (channel : C) :
    channel ∈ options ↔ (routeOn allowed items i channel).isSome := by
  rw [channelOptions_iff allowed h]
  simp only [routeOn,Assignment.solveAt_iff,valid_iff,List.getElem?_map,
    Option.map_eq_some_iff,beq_iff_eq]

/-- Distinguish an impossible queue, a forced routing and two distinct routings. -/
def classifyChannels (items : List (Booking I T)) :=
  Assignment.classifyBy coexist Prod.snd (items.map (choices allowed))

theorem classifyChannels_sound (items : List (Booking I T)) :
    Assignment.Multiplicity.Spec Prod.snd (Routing allowed items)
      (classifyChannels allowed items) := by
  have eq : Assignment.Valid coexist (items.map (choices allowed)) = Routing allowed items :=
    funext fun xs => propext (valid_iff allowed items xs)
  rw [← eq]
  exact Assignment.classifyBy_sound _ _ _

private def pin (request : Nat × C) : Assignment.Restriction (Booking I T × C) :=
  .pin Prod.snd request.1 request.2

/-- Keep every booking while diagnosing fixed (index, channel) requests. -/
def routePinned (items : List (Booking I T)) (pins : List (Nat × C)) :=
  Assignment.diagnose coexist pin (items.map (choices allowed)) pins

def Honors (items : List (Booking I T)) (pins : List (Nat × C))
    (pairs : List (Booking I T × C)) :=
  Routing allowed items pairs ∧
  ∀ p ∈ pins, (pairs.map Prod.snd)[p.1]? = some p.2

private theorem honors_iff (items : List (Booking I T)) (pins : List (Nat × C))
    (pairs : List (Booking I T × C)) :
    Assignment.ValidWith coexist pin (items.map (choices allowed)) pins pairs ↔
      Honors allowed items pins pairs := by
  simp only [Assignment.ValidWith,valid_iff,Honors,pin,Assignment.Restriction.pin,
    Assignment.Restriction.Holds,List.getElem?_map,Option.map_eq_some_iff,beq_iff_eq]

def PinSpec (items : List (Booking I T)) (pins : List (Nat × C)) :
    Assignment.Diagnosis (Booking I T × C) (Nat × C) → Prop
  | .invalidRow p => p ∈ pins ∧ items.length ≤ p.1
  | .assigned pairs => Honors allowed items pins pairs
  | .impossible => ¬ Routable allowed items
  | .conflict core => core.Sublist pins ∧ core ≠ [] ∧
    (∀ pairs, ¬ Honors allowed items core pairs) ∧
    ∀ ps, ps.Sublist core → ps.length < core.length → ∃ pairs, Honors allowed items ps pairs

theorem routePinned_sound (items : List (Booking I T)) (pins : List (Nat × C)) :
    PinSpec allowed items pins (routePinned allowed items pins) := by
  have ok := Assignment.diagnose_sound coexist pin (items.map (choices allowed)) pins
  unfold routePinned
  generalize Assignment.diagnose coexist pin (items.map (choices allowed)) pins = d at ok ⊢
  cases d <;> simp only [PinSpec,Assignment.DiagnosisSpec,valid_iff,honors_iff,Routable,
    not_exists,List.length_map] at ok ⊢ <;> exact ok

variable (cost : Nat × C → Nat)

/-- Preserve the order and multiplicity of requests for a different channel. -/
def missedPins (prefs : List (Nat × C)) (pairs : List (Booking I T × C)) :=
  prefs.filter fun p => (pairs[p.1]?.map Prod.snd) != some p.2

def channelPenalty (prefs : List (Nat × C)) (pairs : List (Booking I T × C)) :=
  ((missedPins prefs pairs).map cost).sum

private theorem unmet_eq (prefs : List (Nat × C)) (pairs : List (Booking I T × C)) :
    Assignment.unmet pin prefs pairs = missedPins prefs pairs := by
  apply List.filter_congr
  intro p _
  simp only [pin,Assignment.Restriction.pin,Assignment.Restriction.accepted]
  apply Bool.eq_iff_iff.mpr
  cases pairs[p.1]? <;> simp

private theorem penalty_eq (prefs : List (Nat × C)) (pairs : List (Booking I T × C)) :
    Assignment.penalty pin cost prefs pairs = channelPenalty cost prefs pairs := by
  simp only [Assignment.penalty,unmet_eq,channelPenalty]

/-- Keep every booking and fixed pin. Minimize the cost of missed preferences. -/
def routePreferred (items : List (Booking I T)) (fixed prefs : List (Nat × C)) :=
  Assignment.repair coexist pin cost (items.map (choices allowed)) fixed prefs

def PreferredSpec (items : List (Booking I T)) (fixed prefs : List (Nat × C)) :
    Assignment.RepairResult (Booking I T × C) (Nat × C) → Prop
  | .invalidRow p => p ∈ fixed ++ prefs ∧ items.length ≤ p.1
  | .impossible => ∀ pairs, ¬ Honors allowed items fixed pairs
  | .assigned pairs misses total =>
    Honors allowed items fixed pairs ∧ misses = missedPins prefs pairs ∧
    total = channelPenalty cost prefs pairs ∧
    ∀ other, Honors allowed items fixed other → total ≤ channelPenalty cost prefs other

theorem routePreferred_sound (items : List (Booking I T)) (fixed prefs : List (Nat × C)) :
    PreferredSpec allowed cost items fixed prefs (routePreferred allowed cost items fixed prefs) := by
  have ok := Assignment.repair_sound coexist pin cost (items.map (choices allowed)) fixed prefs
  unfold routePreferred
  generalize Assignment.repair coexist pin cost (items.map (choices allowed)) fixed prefs = d at ok ⊢
  cases d <;> simp only [PreferredSpec,Assignment.RepairSpec,honors_iff,unmet_eq,penalty_eq,
    List.length_map] at ok ⊢ <;> exact ok

/-- Search for a complete routing with an inclusive limit on missed preference costs. -/
def routeWithin (items : List (Booking I T)) (fixed prefs : List (Nat × C)) (budget : Nat) :=
  Assignment.repairWithin coexist pin cost (items.map (choices allowed)) fixed prefs budget

def WithinBudget (items : List (Booking I T)) (fixed prefs : List (Nat × C))
    (budget : Nat) (pairs : List (Booking I T × C)) :=
  (∀ p ∈ fixed ++ prefs, p.1 < items.length) ∧
  Honors allowed items fixed pairs ∧ channelPenalty cost prefs pairs ≤ budget

theorem routeWithin_iff (items : List (Booking I T)) (fixed prefs : List (Nat × C))
    (budget : Nat) :
    (routeWithin allowed cost items fixed prefs budget).isSome ↔
      ∃ pairs, WithinBudget allowed cost items fixed prefs budget pairs := by
  simp only [routeWithin,Assignment.repairWithin_iff,Assignment.WithinBudget,WithinBudget,
    honors_iff,penalty_eq,List.length_map]
  rfl

theorem routeWithin_valid {items : List (Booking I T)} {fixed prefs : List (Nat × C)}
    {budget total : Nat} {pairs : List (Booking I T × C)}
    (h : routeWithin allowed cost items fixed prefs budget = some (pairs,total)) :
    WithinBudget allowed cost items fixed prefs budget pairs ∧
    total = channelPenalty cost prefs pairs ∧
    ∀ other, Honors allowed items fixed other → total ≤ channelPenalty cost prefs other := by
  have ok := Assignment.repairWithin_valid coexist pin cost (items.map (choices allowed)) h
  simp only [Assignment.WithinBudget,WithinBudget,honors_iff,penalty_eq,List.length_map] at ok ⊢
  exact ok

end Gamelib.Booking
