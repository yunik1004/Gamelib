import Gamelib.Time.TimedModifier.Basic

/-! Transform payloads and attach source indices while preserving keys and lifetimes. -/

namespace Gamelib.TimedEffect

variable {K A : Type} [DecidableEq K]

section Payload
variable {B : Type} (f : A → B)

def mapPayload (e : TimedEffect K A) : TimedEffect K B := ⟨e.key,e.slot,f e.payload⟩

def mapPlan (plan : Plan K A) : Plan K B :=
  plan.map fun b => ⟨b.owner,mapPayload f b.task,b.slot⟩

omit [DecidableEq K] in
@[simp] theorem mapPayload_id (e : TimedEffect K A) : mapPayload id e = e := rfl

omit [DecidableEq K] in
theorem mapPayload_mapPayload {C : Type} (g : B → C) (e : TimedEffect K A) :
    mapPayload g (mapPayload f e) = mapPayload (g ∘ f) e := rfl

omit [DecidableEq K] in
theorem active_mapPlan (plan : Plan K A) (t : Nat) :
    active (mapPlan f plan) t = (active plan t).map (mapPayload f) := by
  simp [active,Capacity.activeAt,mapPlan,List.filter_map,Function.comp_def]

@[simp] theorem count_mapPlan (plan : Plan K A) (key : K) (t : Nat) :
    count (mapPlan f plan) key t = count plan key t := by
  simp [count,active_mapPlan,List.filter_map,Function.comp_def,mapPayload]

@[simp] theorem demand_map (requests : List (TimedEffect K A)) (key : K) (t : Nat) :
    demand (requests.map (mapPayload f)) key t = demand requests key t := by
  rw [demand,demand,List.countP_map]
  rfl

omit [DecidableEq K] in
@[simp] theorem mapPlan_id (plan : Plan K A) : mapPlan id plan = plan := by
  exact List.map_id plan

omit [DecidableEq K] in
theorem mapPlan_mapPlan {C : Type} (g : B → C) (plan : Plan K A) :
    mapPlan g (mapPlan f plan) = mapPlan (g ∘ f) plan := by
  rw [mapPlan,mapPlan,List.map_map]
  rfl

def numbered (requests : List (TimedEffect K A)) :=
  requests.zipIdx.map fun (e,i) => TimedEffect.mk e.key e.slot (i,e.payload)

omit [DecidableEq K] in
@[simp] theorem numbered_map_snd (requests : List (TimedEffect K A)) :
    (numbered requests).map (mapPayload Prod.snd) = requests := by
  rw [numbered,List.map_map]
  exact List.zipIdx_map_fst _ requests

omit [DecidableEq K] in
theorem numbered_map (requests : List (TimedEffect K A)) :
    numbered (requests.map (mapPayload f)) =
      (numbered requests).map (mapPayload (Prod.map id f)) := by
  rw [numbered,List.zipIdx_map,List.map_map,numbered,List.map_map]
  rfl

@[simp] theorem demand_numbered (requests : List (TimedEffect K A)) (key : K) (t : Nat) :
    demand (numbered requests) key t = demand requests key t := by
  rw [← demand_map Prod.snd,numbered_map_snd]

end Payload

end Gamelib.TimedEffect
