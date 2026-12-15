import Gamelib.Simulation.Outbox

namespace Gamelib

/-- A request key identifies one generation of the visible panel. -/
inductive RemoteStatus (K A : Type) where
  | idle
  | loading (key : K)
  | live (value : A)
  | cached (value : A)
  | offline
  deriving DecidableEq, Repr

/-- The panel holds a snapshot so later cache writes cannot change visible rows. -/
structure RemoteView (K A : Type) where
  status : RemoteStatus K A := .idle
  cache : Option A := none
  deriving DecidableEq, Repr

namespace RemoteView

variable {K A P : Type} (v : RemoteView K A)

def request (k : K) : RemoteView K A := {v with status := .loading k}

def close : RemoteView K A := {v with status := .idle}

def pending : Option K :=
  match v.status with
  | .loading k => some k
  | _ => none

variable [DecidableEq K] (usable : A → Bool)

/-- Supply a decoded value on success and none on failure. Only the pending
generation can replace the panel. All successful reads refresh the cache. -/
def receive (k : K) (result : Option A) : RemoteView K A :=
  match result with
  | some value =>
    ⟨if v.pending = some k then .live value else v.status,some value⟩
  | none =>
    if v.pending = some k then
      match v.cache.filter usable with
      | some value => {v with status := .cached value}
      | none => {v with status := .offline}
    else v

theorem receive_cache (k : K) (result : Option A) :
    (v.receive usable k result).cache = result.or v.cache := by
  cases result with
  | some => rfl
  | none =>
    simp only [receive]
    split
    · split <;> rfl
    · rfl

theorem background {k : K} (other : v.pending ≠ some k) (result : Option A) :
    (v.receive usable k result).status = v.status := by
  cases result <;> simp [receive,other]

theorem current {k : K} (active : v.pending = some k) (result : Option A) :
    (v.receive usable k result).status =
      match result with
      | some a => .live a
      | none => ((v.cache.filter usable).map RemoteStatus.cached).getD .offline := by
  cases result <;> simp [receive,active]
  cases v.cache.filter usable <;> rfl

/-- Consume a fetch completion once. An obsolete ticket cannot write the
cache, even if its request key matches the current generation. -/
def complete (q : Outbox K P) (t : Nat) (k : K) (result : Option A) :
    Outbox K P × RemoteView K A :=
  match q.finish t k with
  | none => (q,v)
  | some next => (next,v.receive usable k result)

variable (q : Outbox K P) (t : Nat) (k : K)

theorem ignored (h : q.finish t k = none) (result : Option A) :
    v.complete usable q t k result = (q,v) := by
  simp [complete,h]

theorem complete_changes_iff (result : Option A) :
    (v.complete usable q t k result).2.status ≠ v.status ↔
    q.running = true ∧ t = q.ticket ∧ q.keys.head? = some k ∧ v.pending = some k := by
  by_cases h : q.running = true ∧ t = q.ticket ∧ q.keys.head? = some k
  · simp only [complete,Outbox.finish,ite_true,h.1,h.2.1,h.2.2,true_and]
    by_cases active : v.pending = some k
    · rw [v.current usable active]
      cases st : v.status <;> simp [pending,st] at active
      cases result <;> simp [pending,st,active]
      cases v.cache.filter usable <;> simp
    · simp [v.background usable active,active]
  · have reject : q.finish t k = none := by simp [Outbox.finish,h]
    rw [v.ignored usable q t k reject]
    simp only [ne_eq,not_true_eq_false,false_iff]
    exact fun ⟨a,b,c,_⟩ => h ⟨a,b,c⟩

/-- A second callback for the same attempt cannot overwrite the first
response, including when a timeout won the race. -/
theorem complete_twice (first second : Option A) :
    let done := v.complete usable q t k first
    done.2.complete usable done.1 t k second = done := by
  cases h : q.finish t k with
  | none => simp [complete,h]
  | some next =>
    have old : t < next.ticket := by
      obtain ⟨_,rfl,_,rfl⟩ := q.finish_iff.mp h
      exact Nat.lt_succ_self _
    simp [complete,h,next.stale old]

end RemoteView
end Gamelib
