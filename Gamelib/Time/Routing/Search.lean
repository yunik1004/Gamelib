import Gamelib.Time.Routing.Search.Basic
import Gamelib.Verification.Assignment.Constraints
import Gamelib.Verification.Repair.Rows

/-! Pin channels, list alternatives and repair preferences. -/

namespace Gamelib.Booking
variable {I T C : Type} [DecidableEq C] (allowed : Booking I T → List C)

/-- Find a complete routing with booking i fixed to the requested channel. -/
def routeOn (items : List (Booking I T)) (i : Nat) (channel : C) :=
  Assignment.solveAt coexist (items.map (channelChoices allowed)) i (fun p => p.2 == channel)

theorem routeOn_valid {items : List (Booking I T)} {i : Nat} {channel : C}
    {pairs : List (Booking I T × C)} (h : routeOn allowed items i channel = some pairs) :
    Routing allowed items pairs ∧ (pairs.map Prod.snd)[i]? = some channel := by
  obtain ⟨ok,p,atRow,eq⟩ := Assignment.solveAt_valid coexist h
  exact ⟨(valid_iff_routing allowed items pairs).mp ok,by simp [atRow,beq_iff_eq.mp eq]⟩

/-- None marks a missing index. An empty list at an existing index means
the full queue cannot be routed. -/
def channelOptions (items : List (Booking I T)) (i : Nat) : Option (List C) :=
  items[i]?.map fun _ => Assignment.support coexist Prod.snd (items.map (channelChoices allowed)) i

theorem channelOptions_iff {items : List (Booking I T)} {i : Nat} {options : List C}
    (h : channelOptions allowed items i = some options) (channel : C) :
    channel ∈ options ↔
      ∃ pairs, Routing allowed items pairs ∧ (pairs.map Prod.snd)[i]? = some channel := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Assignment.mem_support,valid_iff_routing]

theorem channelOptions_routeOn {items : List (Booking I T)} {i : Nat} {options : List C}
    (h : channelOptions allowed items i = some options) (channel : C) :
    channel ∈ options ↔ (routeOn allowed items i channel).isSome := by
  rw [channelOptions_iff allowed h]
  simp only [routeOn,Assignment.solveAt_iff,valid_iff_routing,List.getElem?_map,
    Option.map_eq_some_iff,beq_iff_eq]

/-- Distinguish an impossible queue, a forced routing and two distinct routings. -/
def classifyChannels (items : List (Booking I T)) :=
  Assignment.classifyBy coexist Prod.snd (items.map (channelChoices allowed))

theorem classifyChannels_sound (items : List (Booking I T)) :
    Assignment.Multiplicity.Spec Prod.snd (Routing allowed items)
      (classifyChannels allowed items) := by
  have eq : Assignment.Valid coexist (items.map (channelChoices allowed)) = Routing allowed items :=
    funext fun xs => propext (valid_iff_routing allowed items xs)
  rw [← eq]
  exact Assignment.classifyBy_sound _ _ _

private def pin (request : Nat × C) : Assignment.Restriction (Booking I T × C) :=
  .pin Prod.snd request.1 request.2

/-- Keep every booking while diagnosing fixed (index, channel) requests. -/
def routePinned (items : List (Booking I T)) (pins : List (Nat × C)) :=
  Assignment.diagnose coexist pin (items.map (channelChoices allowed)) pins

def Honors (items : List (Booking I T)) (pins : List (Nat × C))
    (pairs : List (Booking I T × C)) :=
  Routing allowed items pairs ∧
  ∀ p ∈ pins, (pairs.map Prod.snd)[p.1]? = some p.2

private theorem honors_iff (items : List (Booking I T)) (pins : List (Nat × C))
    (pairs : List (Booking I T × C)) :
    Assignment.ValidWith coexist pin (items.map (channelChoices allowed)) pins pairs ↔
      Honors allowed items pins pairs := by
  simp only [Assignment.ValidWith,valid_iff_routing,Honors,pin,Assignment.Restriction.pin,
    Assignment.Restriction.Holds,List.getElem?_map,Option.map_eq_some_iff,beq_iff_eq]

/-- Channels at one booking that extend to a complete routing with all fixed pins.
A missing booking returns none. Infeasible pins leave no options at an existing booking. -/
def channelOptionsWith (items : List (Booking I T)) (fixed : List (Nat × C)) (i : Nat) :=
  items[i]?.map fun _ =>
    Assignment.supportWith coexist Prod.snd pin (items.map (channelChoices allowed)) fixed i

@[simp] theorem channelOptionsWith_nil (items : List (Booking I T)) (i : Nat) :
    channelOptionsWith allowed items [] i = channelOptions allowed items i := rfl

theorem channelOptionsWith_iff {items : List (Booking I T)} {fixed : List (Nat × C)}
    {i : Nat} {options : List C}
    (h : channelOptionsWith allowed items fixed i = some options) (channel : C) :
    channel ∈ options ↔ ∃ pairs, Honors allowed items fixed pairs ∧
      (pairs.map Prod.snd)[i]? = some channel := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Assignment.mem_supportWith,honors_iff]

theorem channelOptionsWith_none_iff (items : List (Booking I T)) (fixed : List (Nat × C)) (i : Nat) :
    channelOptionsWith allowed items fixed i = none ↔ items.length ≤ i := by
  simp [channelOptionsWith]

theorem channelOptionsWith_nodup {items : List (Booking I T)} {fixed : List (Nat × C)}
    {i : Nat} {options : List C}
    (h : channelOptionsWith allowed items fixed i = some options) : options.Nodup := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact Assignment.supportWith_nodup ..

theorem channelOptionsWith_empty_iff (items : List (Booking I T)) (fixed : List (Nat × C)) (i : Nat)
    (inside : i < items.length) :
    channelOptionsWith allowed items fixed i = some [] ↔
      ¬∃ pairs, Honors allowed items fixed pairs := by
  have inRows : i < (items.map (channelChoices allowed)).length := by simpa using inside
  simp [channelOptionsWith,List.getElem?_eq_getElem inside,
    Assignment.supportWith_empty_iff coexist Prod.snd pin _ fixed i inRows,honors_iff]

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
  have ok := Assignment.diagnose_sound coexist pin (items.map (channelChoices allowed)) pins
  unfold routePinned
  generalize Assignment.diagnose coexist pin (items.map (channelChoices allowed)) pins = d at ok ⊢
  cases d <;> simp only [PinSpec,Assignment.DiagnosisSpec,valid_iff_routing,honors_iff,Routable,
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
  Assignment.repair coexist pin cost (items.map (channelChoices allowed)) fixed prefs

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
  have ok := Assignment.repair_sound coexist pin cost (items.map (channelChoices allowed)) fixed prefs
  unfold routePreferred
  generalize Assignment.repair coexist pin cost (items.map (channelChoices allowed)) fixed prefs = d at ok ⊢
  cases d <;> simp only [PreferredSpec,Assignment.RepairSpec,honors_iff,unmet_eq,penalty_eq,
    List.length_map] at ok ⊢ <;> exact ok

/-- Search for a complete routing with an inclusive limit on missed preference costs. -/
def routeWithin (items : List (Booking I T)) (fixed prefs : List (Nat × C)) (budget : Nat) :=
  Assignment.repairWithin coexist pin cost (items.map (channelChoices allowed)) fixed prefs budget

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
  have ok := Assignment.repairWithin_valid coexist pin cost (items.map (channelChoices allowed)) h
  simp only [Assignment.WithinBudget,WithinBudget,honors_iff,penalty_eq,List.length_map] at ok ⊢
  exact ok

section StableRepair
variable {K : Type} [DecidableEq K] (key : Booking I T → K)

/-- Preferences for an existing assignment, one per supplied slot in input order. -/
def slotPreferences (slots : List C) := slots.zipIdx.map Prod.swap

omit [DecidableEq C] in
theorem mem_slotPreferences (slots : List C) (i : Nat) (c : C) :
    (i,c) ∈ slotPreferences slots ↔ slots[i]? = some c := by
  simp [slotPreferences,List.mem_zipIdx_iff_getElem?]
  grind

theorem mem_missedSlots (slots : List C) (pairs : List (Booking I T × C)) (i : Nat) (c : C) :
    (i,c) ∈ missedPins (slotPreferences slots) pairs ↔
      slots[i]? = some c ∧ (pairs.map Prod.snd)[i]? ≠ some c := by
  simp [missedPins,mem_slotPreferences]

def StableHonors (items : List (Booking I T)) (fixed : List (Nat × C))
    (pairs : List (Booking I T × C)) :=
  StableRouting allowed key items pairs ∧
  ∀ p ∈ fixed, (pairs.map Prod.snd)[p.1]? = some p.2

private theorem stableHonors_iff (items : List (Booking I T)) (fixed : List (Nat × C))
    (pairs : List (Booking I T × C)) :
    Assignment.ValidWith (coexistStable key) pin (items.map (channelChoices allowed)) fixed pairs ↔
      StableHonors allowed key items fixed pairs := by
  simp only [Assignment.ValidWith,valid_iff_stableRouting,StableHonors,pin,Assignment.Restriction.pin,
    Assignment.Restriction.Holds,List.getElem?_map,Option.map_eq_some_iff,beq_iff_eq]

/-- Diagnose fixed slots without dropping any bookings or relaxing key stability. -/
def routeStablePinned (items : List (Booking I T)) (fixed : List (Nat × C)) :=
  Assignment.diagnose (coexistStable key) pin (items.map (channelChoices allowed)) fixed

theorem routeStablePinned_spec (items : List (Booking I T)) (fixed : List (Nat × C)) :
    match routeStablePinned allowed key items fixed with
    | .invalidRow p => p ∈ fixed ∧ items.length ≤ p.1
    | .impossible => ∀ pairs, ¬ StableRouting allowed key items pairs
    | .assigned pairs => StableHonors allowed key items fixed pairs
    | .conflict core => core.Sublist fixed ∧ core ≠ [] ∧
      (∀ pairs, ¬ StableHonors allowed key items core pairs) ∧
      ∀ ps, ps.Sublist core → ps.length < core.length →
        ∃ pairs, StableHonors allowed key items ps pairs := by
  have ok := Assignment.diagnose_sound (coexistStable key) pin (items.map (channelChoices allowed)) fixed
  unfold routeStablePinned
  generalize Assignment.diagnose (coexistStable key) pin (items.map (channelChoices allowed)) fixed = d at ok ⊢
  cases d <;> simp only [Assignment.DiagnosisSpec,valid_iff_stableRouting,stableHonors_iff,
    List.length_map] at ok ⊢ <;> exact ok

/-- Slots at one occurrence that extend to a complete stable routing with all
fixed requests. A missing occurrence returns none. -/
def stableOptions (items : List (Booking I T)) (fixed : List (Nat × C)) (i : Nat) :=
  items[i]?.map fun _ =>
    Assignment.supportWith (coexistStable key) Prod.snd pin (items.map (channelChoices allowed)) fixed i

theorem stableOptions_iff {items : List (Booking I T)} {fixed : List (Nat × C)}
    {i : Nat} {options : List C}
    (h : stableOptions allowed key items fixed i = some options) (channel : C) :
    channel ∈ options ↔ ∃ pairs, StableHonors allowed key items fixed pairs ∧
      (pairs.map Prod.snd)[i]? = some channel := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [Assignment.mem_supportWith,stableHonors_iff]

theorem stableOptions_none_iff (items : List (Booking I T)) (fixed : List (Nat × C)) (i : Nat) :
    stableOptions allowed key items fixed i = none ↔ items.length ≤ i := by
  simp [stableOptions]

theorem stableOptions_nodup {items : List (Booking I T)} {fixed : List (Nat × C)}
    {i : Nat} {options : List C}
    (h : stableOptions allowed key items fixed i = some options) : options.Nodup := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact Assignment.supportWith_nodup ..

theorem stableOptions_empty_iff (items : List (Booking I T)) (fixed : List (Nat × C)) (i : Nat)
    (inside : i < items.length) :
    stableOptions allowed key items fixed i = some [] ↔
      ¬∃ pairs, StableHonors allowed key items fixed pairs := by
  have inRows : i < (items.map (channelChoices allowed)).length := by simpa using inside
  simp [stableOptions,List.getElem?_eq_getElem inside,
    Assignment.supportWith_empty_iff (coexistStable key) Prod.snd pin _ fixed i inRows,stableHonors_iff]

variable (price : Nat × C → Nat)

/-- Repair an existing assignment at minimum change cost. Keep fixed slots and
reuse the same slot for each key. Unassigned trailing bookings have no preference. -/
def repairStable (items : List (Booking I T)) (fixed : List (Nat × C)) (slots : List C) :=
  Assignment.repair (coexistStable key) pin price (items.map (channelChoices allowed)) fixed
    (slotPreferences slots)

theorem repairStable_spec (items : List (Booking I T)) (fixed : List (Nat × C)) (slots : List C) :
    let prefs := slotPreferences slots
    match repairStable allowed key price items fixed slots with
    | .invalidRow p => p ∈ fixed ++ prefs ∧ items.length ≤ p.1
    | .impossible => ∀ pairs, ¬ StableHonors allowed key items fixed pairs
    | .assigned pairs changes total =>
      StableHonors allowed key items fixed pairs ∧
      (auditStable allowed key items (pairs.map Prod.snd)).ok ∧
      changes = missedPins prefs pairs ∧ total = channelPenalty price prefs pairs ∧
      ∀ other, StableHonors allowed key items fixed other → total ≤ channelPenalty price prefs other := by
  have ok := Assignment.repair_sound (coexistStable key) pin price (items.map (channelChoices allowed))
    fixed (slotPreferences slots)
  unfold repairStable
  generalize Assignment.repair (coexistStable key) pin price (items.map (channelChoices allowed))
    fixed (slotPreferences slots) = d at ok ⊢
  cases d <;> simp only [Assignment.RepairSpec,stableHonors_iff,unmet_eq,penalty_eq,
    List.length_map] at ok ⊢
  all_goals first | exact ok | exact ⟨ok.1,StableRouting.audit _ _ ok.1.1,ok.2⟩

/-- Search under an inclusive change budget. Invalid indices and infeasible
assignments also return none. -/
def repairStableWithin (items : List (Booking I T)) (fixed : List (Nat × C))
    (slots : List C) (budget : Nat) :=
  Assignment.repairWithin (coexistStable key) pin price (items.map (channelChoices allowed)) fixed
    (slotPreferences slots) budget

theorem repairStableWithin_spec (items : List (Booking I T)) (fixed : List (Nat × C))
    (slots : List C) (budget : Nat) :
    let prefs := slotPreferences slots
    let valid := fun ps => (∀ p ∈ fixed ++ prefs, p.1 < items.length) ∧
      StableHonors allowed key items fixed ps ∧ channelPenalty price prefs ps ≤ budget
    match repairStableWithin allowed key price items fixed slots budget with
    | none => ¬∃ ps, valid ps
    | some (ps,total) => valid ps ∧ total = channelPenalty price prefs ps ∧
      ∀ other, StableHonors allowed key items fixed other → total ≤ channelPenalty price prefs other := by
  unfold repairStableWithin
  cases h : Assignment.repairWithin (coexistStable key) pin price (items.map (channelChoices allowed))
      fixed (slotPreferences slots) budget with
  | none =>
    have ok := Assignment.repairWithin_iff (coexistStable key) pin price (items.map (channelChoices allowed))
      fixed (slotPreferences slots) budget
    rw [h] at ok
    simp only [Assignment.WithinBudget,stableHonors_iff,penalty_eq,List.length_map] at ok
    exact mt ok.mpr (by simp)
  | some pair =>
    obtain ⟨ps,total⟩ := pair
    have ok := Assignment.repairWithin_valid (coexistStable key) pin price
      (items.map (channelChoices allowed)) h
    simp only [Assignment.WithinBudget,stableHonors_iff,penalty_eq,List.length_map] at ok
    exact ok

end StableRepair

end Gamelib.Booking
