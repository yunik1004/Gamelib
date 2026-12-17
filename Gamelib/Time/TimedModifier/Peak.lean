import Gamelib.Core.IndexedSearch
import Gamelib.Time.TimedModifier.Payload
import Gamelib.Time.Capacity.Peak.Basic

/-! Find peak demand and the requests that contribute to it. -/

namespace Gamelib.TimedEffect

variable {K A : Type} [DecidableEq K]

private def slots (requests : List (TimedEffect K A)) : List (Booking K Unit) :=
  requests.map fun e => ⟨e.key,(),e.slot⟩

private def unitCost : Capacity Unit := { limit := 0 }

private theorem load_demand (requests : List (TimedEffect K A)) (key : K) (t : Nat) :
    unitCost.loadAt key (slots requests) t = demand requests key t := by
  simp [Capacity.loadAt,Capacity.load,Capacity.activeAt,unitCost,slots,demand,List.filter_map,
    List.map_const',List.sum_replicate_nat,List.countP_eq_length_filter,Function.comp_def]

/-- Earliest tick of maximum requested overlap, or zero for an unused key. -/
def peakTick (requests : List (TimedEffect K A)) (key : K) :=
  unitCost.peakTime key (slots requests)

/-- Smallest stack limit that can accommodate every request for this key. -/
def requiredLimit (requests : List (TimedEffect K A)) (key : K) :=
  unitCost.peak key (slots requests)

theorem peakTick_spec (requests : List (TimedEffect K A)) (key : K) :
    demand requests key (peakTick requests key) = requiredLimit requests key ∧
    ∀ t, demand requests key t ≤ requiredLimit requests key ∧
      (demand requests key t = requiredLimit requests key → peakTick requests key ≤ t) := by
  refine ⟨(load_demand requests key _).symm,fun t => ?_⟩
  rw [← load_demand]
  exact unitCost.peak_spec key (slots requests) t

/-- Original indices covering the earliest maximum, in input order. -/
def peakSources (requests : List (TimedEffect K A)) (key : K) :=
  let t := peakTick requests key
  indicesWhere (fun e => e.key == key && e.slot.active t) requests

theorem peakSources_length (requests : List (TimedEffect K A)) (key : K) :
    (peakSources requests key).length = requiredLimit requests key := by
  rw [← (peakTick_spec requests key).1]
  exact indicesWhere_length _ requests

theorem mem_peakSources (requests : List (TimedEffect K A)) (key : K) (i : Nat) :
    i ∈ peakSources requests key ↔ ∃ e, requests[i]? = some e ∧
      e.key = key ∧ e.slot.active (peakTick requests key) := by
  simp [peakSources,mem_indicesWhere]

theorem requiredLimit_le_iff (requests : List (TimedEffect K A)) (key : K) (n : Nat) :
    requiredLimit requests key ≤ n ↔ ∀ t, demand requests key t ≤ n := by
  obtain ⟨peak,bound⟩ := peakTick_spec requests key
  exact ⟨fun le t => Nat.le_trans (bound t).1 le,fun ok => peak ▸ ok (peakTick requests key)⟩

variable {B : Type} (f : A → B)

omit [DecidableEq K] in
private theorem slots_map (requests : List (TimedEffect K A)) :
    slots (requests.map (mapPayload f)) = slots requests := by
  rw [slots,List.map_map]
  rfl

@[simp] theorem requiredLimit_map (requests : List (TimedEffect K A)) (key : K) :
    requiredLimit (requests.map (mapPayload f)) key = requiredLimit requests key := by
  rw [requiredLimit,slots_map]
  rfl

@[simp] theorem peakTick_map (requests : List (TimedEffect K A)) (key : K) :
    peakTick (requests.map (mapPayload f)) key = peakTick requests key := by
  rw [peakTick,slots_map]
  rfl

@[simp] theorem peakSources_map (requests : List (TimedEffect K A)) (key : K) :
    peakSources (requests.map (mapPayload f)) key = peakSources requests key := by
  simp only [peakSources,indicesWhere_eq,peakTick_map,List.zipIdx_map,List.filter_map,List.map_map]
  rfl

end Gamelib.TimedEffect
