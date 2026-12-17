import Gamelib.Verification.StateSet.Certificate
import Gamelib.Verification.Reachability.Explore

namespace Gamelib

/-- A result for all reachable states or for those reached within the input limit. -/
inductive StateReport (α : Type) where
  | exact (value : α)
  | throughLimit (value : α)
  | invalidCertificate
  deriving Repr, DecidableEq

namespace StateReport
variable {α β : Type}

def map (f : α → β) : StateReport α → StateReport β
  | .exact x => .exact (f x)
  | .throughLimit x => .throughLimit (f x)
  | .invalidCertificate => .invalidCertificate

@[simp] theorem map_id {D : Type} (report : StateReport D) : report.map id = report := by
  cases report <;> rfl

theorem map_map {D F G : Type} (f : D → F) (g : F → G) (report : StateReport D) :
    (report.map f).map g = report.map (g ∘ f) := by cases report <;> rfl

def Spec (limit : Nat) (valid : Option Nat → α → Prop) : StateReport α → Prop
  | .exact x => valid none x
  | .throughLimit x => valid (some limit) x
  | .invalidCertificate => True

theorem Spec.map {limit : Nat} {p : Option Nat → α → Prop} {q : Option Nat → β → Prop}
    {r : StateReport α} (ok : Spec limit p r) (f : α → β)
    (step : ∀ bound x, p bound x → q bound (f x)) : Spec limit q (r.map f) := by
  cases r with
  | exact x => exact step none x ok
  | throughLimit x => exact step (some limit) x ok
  | invalidCertificate => trivial

end StateReport

namespace System
variable {S A E : Type} (game : System S A E) (actions : List A)

/-- A missing bound admits every finite path over the listed actions. -/
def ReachedBy (bound : Option Nat) (s : S) : Prop :=
  ∃ path, (∀ a ∈ path, a ∈ actions) ∧ (∀ n, bound = some n → path.length ≤ n) ∧
    game.endpoint game.initial path = some s

section LocalChoices
variable (actions : S → List A)

/-- Each input must occur in the choices at its source state. -/
def ReachedWith (bound : Option Nat) (s : S) : Prop :=
  ∃ path, game.Permitted actions game.initial path ∧ (∀ n, bound = some n → path.length ≤ n) ∧
    game.endpoint game.initial path = some s

variable [DecidableEq S] [Hashable S]

/-- Minimum successful input counts. Row order is unspecified. -/
def checkedDepthsBy (limit : Nat) : StateReport (List (S × Nat)) :=
  let (r,depth) := game.exploreDepthsBy actions limit
  if r.complete then
    if game.checkDepthsBy actions none depth then .exact depth.toList else .invalidCertificate
  else
    if game.checkDepthsBy actions (some limit) depth then .throughLimit depth.toList
    else .invalidCertificate

theorem checkedDepthsBy_sound (limit : Nat) :
    StateReport.Spec limit (game.DepthSpecBy actions) (game.checkedDepthsBy actions limit) := by
  unfold checkedDepthsBy
  dsimp only
  split <;> split
  · exact game.checkDepthsBy_sound actions (by assumption)
  · trivial
  · exact game.checkDepthsBy_sound actions (by assumption)
  · trivial

/-- Check state membership and coverage through the requested depth.
The order of the returned states is unspecified. -/
def checkedStatesBy (limit : Nat) : StateReport (List S) :=
  (game.checkedDepthsBy actions limit).map (List.map Prod.fst)

theorem checkedStatesBy_sound (limit : Nat) :
    StateReport.Spec limit (fun bound states =>
      ∀ s, s ∈ states ↔ game.ReachedWith actions bound s) (game.checkedStatesBy actions limit) := by
  apply StateReport.Spec.map (game.checkedDepthsBy_sound actions limit)
  intro bound rows cert s
  constructor
  · intro mem
    obtain ⟨⟨_,d⟩,row,rfl⟩ := List.mem_map.mp mem
    obtain ⟨short,path,allowed,len,run⟩ := cert.1 _ d row
    exact ⟨path,allowed,fun n h => by rw [len]; exact short n h,run⟩
  · rintro ⟨path,allowed,short,run⟩
    obtain ⟨d,row,_⟩ := cert.2 path allowed short s run
    exact List.mem_map.mpr ⟨(s,d),row,rfl⟩

end LocalChoices

theorem reachedWith_fixed (bound : Option Nat) (s : S) :
    game.ReachedWith (fun _ => actions) bound s ↔ game.ReachedBy actions bound s := by
  constructor
  · rintro ⟨path,allowed,short,run⟩
    exact ⟨path,(game.permitted_fixed_iff actions run).mp allowed,short,run⟩
  · rintro ⟨path,allowed,short,run⟩
    exact ⟨path,game.permitted_fixed actions allowed,short,run⟩

variable [DecidableEq S] [Hashable S]

/-- Minimum successful input counts. Row order is unspecified. -/
def checkedDepths (limit : Nat) : StateReport (List (S × Nat)) :=
  game.checkedDepthsBy (fun _ => actions) limit

theorem checkedDepths_sound (limit : Nat) :
    StateReport.Spec limit (game.DepthSpec actions) (game.checkedDepths actions limit) := by
  simpa only [StateReport.Spec,depthSpecBy_fixed,checkedDepths] using
    game.checkedDepthsBy_sound (fun _ => actions) limit

/-- Check state membership and coverage through the requested depth.
The order of the returned states is unspecified. -/
def checkedStates (limit : Nat) : StateReport (List S) :=
  game.checkedStatesBy (fun _ => actions) limit

theorem checkedStates_sound (limit : Nat) :
    StateReport.Spec limit (fun bound states =>
      ∀ s, s ∈ states ↔ game.ReachedBy actions bound s) (game.checkedStates actions limit) := by
  simpa only [StateReport.Spec,reachedWith_fixed,checkedStates] using
    game.checkedStatesBy_sound (fun _ => actions) limit

end System
end Gamelib
