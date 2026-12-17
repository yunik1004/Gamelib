import Gamelib.Time.TimedModifier.Peak
import Gamelib.Time.Admission.Map

/-! Select a maximum number of requests for one limited group. -/

namespace Gamelib.TimedEffect

variable {K A : Type} [DecidableEq K]

/-- Offline selection for one group. Only requests with the given key participate. -/
def selectKey (requests : List (TimedEffect K A)) (key : K) (limit : Nat) :=
  Window.select TimedEffect.slot limit (requests.filter (·.key == key))

/-- A shared slot pool for one key must cover that key's peak demand. -/
theorem fits_filter_iff (requests : List (TimedEffect K A)) (key : K) (limit : Nat) :
    Window.Fits TimedEffect.slot limit (requests.filter (·.key == key)) ↔
      requiredLimit requests key ≤ limit := by
  simp only [Window.Fits,requiredLimit_le_iff,demand,List.countP_filter,Bool.and_comm]

private theorem fits_group {requests xs : List (TimedEffect K A)} {key : K} {limit : Nat}
    (inc : xs.Sublist (requests.filter (·.key == key))) :
    Window.Fits TimedEffect.slot limit xs ↔ requiredLimit xs key ≤ limit := by
  rw [← fits_filter_iff,List.filter_eq_self.mpr (fun _ m => (List.mem_filter.mp (inc.subset m)).2)]

theorem selectKey_optimal (requests : List (TimedEffect K A)) (key : K) (limit : Nat) :
    (selectKey requests key limit).Sublist (requests.filter (·.key == key)) ∧
    requiredLimit (selectKey requests key limit) key ≤ limit ∧
    ∀ ys, ys.Sublist (requests.filter (·.key == key)) →
      requiredLimit ys key ≤ limit → ys.length ≤ (selectKey requests key limit).length := by
  obtain ⟨sub,cap,best⟩ := Window.select_optimal TimedEffect.slot limit
    (requests.filter (·.key == key))
  exact ⟨sub,(fits_group sub).mp cap,fun ys inc h => best ys inc ((fits_group inc).mpr h)⟩

/-- No feasible selection from this key finishes more requests by tick `t`. -/
theorem selectKey_finished (requests : List (TimedEffect K A)) (key : K) (limit : Nat)
    (ys : List (TimedEffect K A)) (inc : ys.Sublist (requests.filter (·.key == key)))
    (fits : requiredLimit ys key ≤ limit) (t : Nat) :
    ys.countP (fun e => e.slot.stop ≤ t) ≤
      (selectKey requests key limit).countP (fun e => e.slot.stop ≤ t) :=
  Window.select_finished TimedEffect.slot limit _ ys inc ((fits_group inc).mpr fits) t

theorem selectKey_eq_filter_iff (requests : List (TimedEffect K A)) (key : K) (limit : Nat) :
    selectKey requests key limit = requests.filter (·.key == key) ↔
      requiredLimit requests key ≤ limit := by
  rw [selectKey,Window.select_eq_self_iff,fits_filter_iff]

@[simp] theorem selectKey_selectKey (requests : List (TimedEffect K A)) (key : K) (limit : Nat) :
    selectKey (selectKey requests key limit) key limit = selectKey requests key limit := by
  obtain ⟨sub,cap,_⟩ := selectKey_optimal requests key limit
  rw [(selectKey_eq_filter_iff _ _ _).mpr cap]
  exact List.filter_eq_self.mpr (fun _ m => (List.mem_filter.mp (sub.subset m)).2)

/-- Selection depends on keys, windows and input order, even when payloads repeat. -/
theorem selectKey_map {B : Type} (f : A → B) (requests : List (TimedEffect K A))
    (key : K) (limit : Nat) :
    selectKey (requests.map (mapPayload f)) key limit =
      (selectKey requests key limit).map (mapPayload f) := by
  rw [selectKey,List.filter_map,Window.select_map]
  rfl

/-- Zero-based input indices of retained requests. Numbering precedes the key filter. -/
def selectSources (requests : List (TimedEffect K A)) (key : K) (limit : Nat) :=
  (selectKey (numbered requests) key limit).map (·.payload.1)

/-- The indices are in input order, unique and in bounds. -/
theorem selectSources_sublist (requests : List (TimedEffect K A)) (key : K) (limit : Nat) :
    (selectSources requests key limit).Sublist (List.range requests.length) := by
  have sub := (selectKey_optimal (numbered requests) key limit).1.trans List.filter_sublist
  simpa [selectSources,numbered,List.map_map,Function.comp_def,List.range_eq_range',List.zipIdx_map_snd]
    using sub.map (·.payload.1)

/-- Looking up the retained indices recovers the entire selection, including duplicates. -/
theorem selectSources_lookup (requests : List (TimedEffect K A)) (key : K) (limit : Nat) :
    (selectSources requests key limit).map (fun i => requests[i]?) =
      (selectKey requests key limit).map some := by
  have eq : (selectKey (numbered requests) key limit).map (mapPayload Prod.snd) =
      selectKey requests key limit := by
    rw [← selectKey_map,numbered_map_snd]
  rw [selectSources,List.map_map,← eq,List.map_map]
  apply List.map_congr_left
  intro e h
  have sub := (selectKey_optimal (numbered requests) key limit).1.trans List.filter_sublist
  obtain ⟨⟨x,i⟩,mem,rfl⟩ := List.mem_map.mp (sub.subset h)
  have info := List.mem_zipIdx mem
  simp only [Nat.zero_add,Nat.sub_zero] at info
  exact List.getElem?_eq_some_iff.mpr ⟨info.2.1,info.2.2.symm⟩

@[simp] theorem selectSources_map {B : Type} (f : A → B) (requests : List (TimedEffect K A))
    (key : K) (limit : Nat) :
    selectSources (requests.map (mapPayload f)) key limit = selectSources requests key limit := by
  rw [selectSources,numbered_map,selectKey_map,List.map_map]
  rfl

end Gamelib.TimedEffect
