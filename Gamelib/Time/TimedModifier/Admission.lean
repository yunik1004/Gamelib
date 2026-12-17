import Gamelib.Time.TimedModifier.Payload

/-! Admit requests in stable start order and preserve the original payloads. -/

namespace Gamelib.TimedEffect

variable {K A : Type} [DecidableEq K]

/-- End a matching booking at the cut, dropping it if it starts at or after the cut.
Preserve its original request and leave other keys unchanged. -/
def clipAt? (k : K) (t : Nat) (b : Booking Unit (TimedEffect K A)) :
    Option (Booking Unit (TimedEffect K A)) :=
  if b.task.key ≠ k then some b
  else if h : b.slot.start < t then
    some { b with slot := ⟨b.slot.start,min t b.slot.stop,by
      have := b.slot.ordered
      omega⟩ }
  else none

theorem active_clipAt? (plan : Plan K A) (k : K) (cut t : Nat) :
    active (plan.filterMap (clipAt? k cut)) t =
      (active plan t).filter fun e => decide (t < cut ∨ e.key ≠ k) := by
  induction plan with
  | nil => rfl
  | cons b bs ih =>
    have step (x : Booking Unit (TimedEffect K A)) (xs : Plan K A) :
        active (x :: xs) t = if x.slot.active t then x.task :: active xs t else active xs t := by
      simp [active,Capacity.activeAt,List.filter_cons]
      split <;> rfl
    rw [List.filterMap_cons,step]
    by_cases eq : b.task.key = k
    · by_cases lt : b.slot.start < cut
      · rw [show clipAt? k cut b = some { b with slot := ⟨b.slot.start,min cut b.slot.stop,
            by have := b.slot.ordered; omega⟩ } by simp [clipAt?,eq,lt]]
        simp only [step,ih,Window.active,Bool.and_eq_true,decide_eq_true_eq]
        split <;> split <;> simp [eq,List.filter_cons] <;> grind
      · rw [show clipAt? k cut b = none by simp [clipAt?,eq,lt]]
        simp only [ih,Window.active,Bool.and_eq_true,decide_eq_true_eq]
        split <;> simp [eq,List.filter_cons] <;> grind
    · rw [show clipAt? k cut b = some b by simp [clipAt?,eq]]
      simp only [step,ih]
      split <;> simp [eq]

variable (rule : K → Rule)

/-- Process one request after all earlier starts. A full group drops the new request. -/
def admit (plan : Plan K A) (e : TimedEffect K A) : Plan K A :=
  let add := fun (xs : Plan K A) => xs ++ [⟨(),e,e.slot⟩]
  match rule e.key with
  | .stack => add plan
  | .replace => add (plan.filterMap (clipAt? e.key e.slot.start))
  | .limit n =>
    if ((active plan e.slot.start).filter (·.key == e.key)).length < n then add plan else plan

/-- Sort by start time. Equal starts retain input order. -/
def compile (requests : List (TimedEffect K A)) : Plan K A :=
  (requests.mergeSort fun a b => a.slot.start ≤ b.slot.start).foldl (admit rule) []

omit [DecidableEq K] in
theorem active_append_request (plan : Plan K A) (e : TimedEffect K A) (t : Nat) :
    active (plan ++ [⟨(),e,e.slot⟩]) t =
      active plan t ++ (if e.slot.active t then [e] else []) := by
  simp [active,Capacity.activeAt,List.filter_cons]
  split <;> simp

theorem active_replace (plan : Plan K A) (e : TimedEffect K A)
    (h : rule e.key = .replace) (t : Nat) :
    active (admit rule plan e) t =
      ((active plan t).filter fun x => decide (t < e.slot.start ∨ x.key ≠ e.key)) ++
        (if e.slot.active t then [e] else []) := by
  simp only [admit,h,active_append_request,active_clipAt?]

theorem active_before (plan : Plan K A) (e : TimedEffect K A) {t : Nat}
    (h : t < e.slot.start) : active (admit rule plan e) t = active plan t := by
  have off : e.slot.active t = false := by simp [Window.active,Nat.not_le.mpr h]
  cases r : rule e.key with
  | replace => simp [active_replace rule plan e r,h,off]
  | stack => simp [admit,r,active_append_request,off]
  | limit n => simp only [admit,r]; split <;> simp [active_append_request,off]

section Payload
variable {B : Type} (f : A → B)

theorem admit_map (plan : Plan K A) (e : TimedEffect K A) :
    admit rule (mapPlan f plan) (mapPayload f e) = mapPlan f (admit rule plan e) := by
  have clipped : (mapPlan f plan).filterMap (clipAt? e.key e.slot.start) =
      mapPlan f (plan.filterMap (clipAt? e.key e.slot.start)) := by
    rw [mapPlan,mapPlan,List.filterMap_map,List.map_filterMap]
    congr 1
    funext b
    by_cases same : b.task.key = e.key <;> by_cases lt : b.slot.start < e.slot.start <;>
      simp [clipAt?,mapPayload,same,lt]
  have same := count_mapPlan f plan e.key e.slot.start
  have add (bs : Plan K A) : mapPlan f (bs ++ [⟨(),e,e.slot⟩]) =
      mapPlan f bs ++ [⟨(),mapPayload f e,e.slot⟩] := by simp [mapPlan]
  cases h : rule e.key with
  | stack => simp [admit,mapPayload,h,add]
  | replace => simp [admit,mapPayload,h,clipped,add]
  | limit n =>
    unfold count at same
    simp only [admit,mapPayload,h,same]
    split <;> simp [add,mapPayload]

theorem compile_map (requests : List (TimedEffect K A)) :
    compile rule (requests.map (mapPayload f)) = mapPlan f (compile rule requests) := by
  have eq (xs : List (TimedEffect K A)) (plan : Plan K A) :
      (xs.map (mapPayload f)).foldl (admit rule) (mapPlan f plan) =
        mapPlan f (xs.foldl (admit rule) plan) := by
    induction xs generalizing plan with
    | nil => rfl
    | cons e es ih => simp only [List.map_cons,List.foldl_cons,admit_map,ih]
  unfold compile
  rw [← List.map_mergeSort (r := fun a b : TimedEffect K A => decide (a.slot.start ≤ b.slot.start))
    (f := mapPayload f) (s := fun a b : TimedEffect K B => decide (a.slot.start ≤ b.slot.start))
    (fun _ _ _ _ => rfl)]
  exact eq _ []

end Payload

end Gamelib.TimedEffect
