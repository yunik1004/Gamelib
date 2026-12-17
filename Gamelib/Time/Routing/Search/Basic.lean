import Gamelib.Time.Routing.Audit
import Gamelib.Time.BookingSearch
import Gamelib.Verification.Assignment.Choices

/-! Assign eligible channels and isolate conflicting bookings. -/

namespace Gamelib.Booking
variable {I T C : Type} [DecidableEq C] (allowed : Booking I T → List C)

/-- Pair a booking with its eligible channels in first-occurrence order. -/
def channelChoices (b : Booking I T) := (allowed b).eraseDups.map (b,·)

private theorem picks_iff (items : List (Booking I T)) (pairs : List (Booking I T × C)) :
    Assignment.Picks (items.map (channelChoices allowed)) pairs ↔
      pairs.map Prod.fst = items ∧ ∀ p ∈ pairs, p.2 ∈ allowed p.1 := by
  unfold channelChoices
  simpa using
    Assignment.picks_tagged (fun b => (allowed b).eraseDups) items pairs

theorem valid_iff_routing (items : List (Booking I T)) (pairs : List (Booking I T × C)) :
    Assignment.Valid coexist (items.map (channelChoices allowed)) pairs ↔ Routing allowed items pairs := by
  simp only [Assignment.Valid,picks_iff,Routing,and_assoc]
  simp only [coexist_iff]

private theorem feasible_iff (items : List (Booking I T)) :
    Assignment.Feasible coexist (channelChoices allowed) items ↔ Routable allowed items := by
  simp only [Assignment.Feasible,Routable,valid_iff_routing]

/-- Assign a channel to each booking in input order. Equal channel IDs share
capacity across all supplied bookings. -/
def routeChannels (items : List (Booking I T)) : Option (List (Booking I T × C)) :=
  BookingSearch.place coexist (channelChoices allowed) items coexist_of_stop_le_start

theorem routeChannels_valid {items : List (Booking I T)} {pairs : List (Booking I T × C)}
    (h : routeChannels allowed items = some pairs) : Routing allowed items pairs :=
  (valid_iff_routing allowed items pairs).mp (Assignment.solve_valid coexist h)

theorem routeChannels_none_iff (items : List (Booking I T)) :
    routeChannels allowed items = none ↔ ¬ Routable allowed items := by
  simp only [routeChannels,BookingSearch.place,Assignment.solve_none_iff,valid_iff_routing,Routable,not_exists]

section
variable {K : Type} [DecidableEq K] (key : Booking I T → K)

/-- Require non-overlap on shared channels and one channel per key across gaps. -/
def coexistStable (a b : Booking I T × C) :=
  coexist a b && (key a.1 != key b.1 || a.2 == b.2)

theorem valid_iff_stableRouting (items : List (Booking I T)) (pairs : List (Booking I T × C)) :
    Assignment.Valid (coexistStable key) (items.map (channelChoices allowed)) pairs ↔
      StableRouting allowed key items pairs := by
  rw [StableRouting,← valid_iff_routing]
  have eq (a b : Booking I T × C) :
      coexistStable key a b = true ↔ coexist a b ∧ (key a.1 = key b.1 → a.2 = b.2) := by
    simp [coexistStable]
    grind
  simp only [Assignment.Valid,eq,List.pairwise_and_iff,and_assoc]

/-- Find a routing that preserves the channel of each key across gaps. -/
def routeStable (items : List (Booking I T)) :=
  Assignment.solve (coexistStable key) (items.map (channelChoices allowed))

theorem routeStable_valid {items : List (Booking I T)} {pairs : List (Booking I T × C)}
    (h : routeStable allowed key items = some pairs) : StableRouting allowed key items pairs :=
  (valid_iff_stableRouting allowed key items pairs).mp (Assignment.solve_valid _ h)

theorem routeStable_none_iff (items : List (Booking I T)) :
    routeStable allowed key items = none ↔ ¬∃ pairs, StableRouting allowed key items pairs := by
  simp only [routeStable,Assignment.solve_none_iff,valid_iff_stableRouting,not_exists]

/-- An inclusion-minimal conflict between eligibility, occupancy and stable keys. -/
def stableConflict (items : List (Booking I T)) :=
  Assignment.conflict (coexistStable key) (channelChoices allowed) items

theorem stableConflict_none_iff (items : List (Booking I T)) :
    stableConflict allowed key items = none ↔ ∃ pairs, StableRouting allowed key items pairs := by
  simp only [stableConflict,Assignment.conflict_none_iff,Assignment.Feasible,valid_iff_stableRouting]

theorem stableConflict_minimal {items core : List (Booking I T)}
    (h : stableConflict allowed key items = some core) :
    core.Sublist items ∧ (¬∃ pairs, StableRouting allowed key core pairs) ∧
    ∀ ys, ys.Sublist core → ys.length < core.length → ∃ pairs, StableRouting allowed key ys pairs := by
  simpa only [Assignment.Feasible,valid_iff_stableRouting] using
    Assignment.conflict_minimal (coexistStable key) (channelChoices allowed) h

/-- Return the first routing or an inclusion-minimal conflict. Search the full
queue once and test smaller queues only on failure. -/
def routeStableOrConflict (items : List (Booking I T)) :
    Except (List (Booking I T)) (List (Booking I T × C)) :=
  Assignment.solveOrConflict (coexistStable key) (channelChoices allowed) items

theorem routeStableOrConflict_spec (items : List (Booking I T)) :
    match routeStableOrConflict allowed key items with
    | .ok pairs => routeStable allowed key items = some pairs ∧ stableConflict allowed key items = none
    | .error core => routeStable allowed key items = none ∧ stableConflict allowed key items = some core := by
  unfold routeStableOrConflict
  refine Assignment.solveOrConflict_elim (coexistStable key) (channelChoices allowed) items ?_ ?_ <;>
    exact fun _ h c => ⟨h,c⟩

end

/-- Isolate an inclusion-minimal set of bookings that cannot share their channels. -/
def channelConflict (items : List (Booking I T)) : Option (List (Booking I T)) :=
  BookingSearch.conflict coexist (channelChoices allowed) items coexist_of_stop_le_start

theorem channelConflict_none_iff (items : List (Booking I T)) :
    channelConflict allowed items = none ↔ Routable allowed items := by
  rw [channelConflict,BookingSearch.conflict,Assignment.conflict_none_iff,feasible_iff]

theorem channelConflict_minimal {items core : List (Booking I T)}
    (h : channelConflict allowed items = some core) :
    core.Sublist items ∧ ¬ Routable allowed core ∧
    ∀ ys, ys.Sublist core → ys.length < core.length → Routable allowed ys := by
  simpa only [feasible_iff] using Assignment.conflict_minimal coexist (channelChoices allowed) h

/-- Return the first routing or an inclusion-minimal conflict. Search the full
queue once and test smaller queues only on failure. -/
def routeChannelsOrConflict (items : List (Booking I T)) :
    Except (List (Booking I T)) (List (Booking I T × C)) :=
  BookingSearch.placeOrConflict coexist (channelChoices allowed) items coexist_of_stop_le_start

theorem routeChannelsOrConflict_spec (items : List (Booking I T)) :
    match routeChannelsOrConflict allowed items with
    | .ok pairs => routeChannels allowed items = some pairs ∧ channelConflict allowed items = none
    | .error core => routeChannels allowed items = none ∧ channelConflict allowed items = some core := by
  unfold routeChannelsOrConflict BookingSearch.placeOrConflict
  refine Assignment.solveOrConflict_elim coexist (channelChoices allowed) items ?_ ?_ <;>
    exact fun _ h c => ⟨h,c⟩

end Gamelib.Booking
