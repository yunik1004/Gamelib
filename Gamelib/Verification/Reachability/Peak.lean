import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Reachability.Certificate
import Gamelib.Verification.Reachability.Explore

/-! Maximize a state score and certify a shortest witness to the peak. -/

namespace Gamelib

/-- An exact maximum, a maximum through the input limit or a failed check. -/
inductive PeakResult (V A : Type) where
  | exact (value : V) (path : List A)
  | throughLimit (value : V) (path : List A)
  | invalidCertificate
  deriving Repr, DecidableEq

namespace System
variable {S A E : Type} [BEq S] [Hashable S] (m : System S A E)

section Peak
variable {V : Type} [LE V] [DecidableLE V] [DecidableEq V]

/-- Maximize a totally ordered score using the choices at each state. Include
the initial state and return a shortest path among equal maxima. -/
def peakBy [DecidableEq A] (actions : S → List A) (limit : Nat) (score : S → V) : PeakResult V A :=
  let (reached,depth) := m.exploreDepthsBy actions limit
  let best := depth.fold (fun (best : V × S × Nat) s d =>
    let v := score s
    if ¬ v ≤ best.1 ∨ (v = best.1 ∧ d < best.2.2) then (v,s,d) else best)
    (score m.initial,m.initial,0)
  let path := (reached.paths.getD best.2.1 []).reverse
  let value := best.1
  if m.checkRouteBy actions limit (fun s => decide (score s = value)) depth (.found path) then
    let exceeds := fun s => decide (¬ score s ≤ value)
    if reached.complete then
      if m.excludesBy actions exceeds none depth then .exact value path
      else .invalidCertificate
    else
      if m.excludesBy actions exceeds (some (limit + 1)) depth then .throughLimit value path
      else .invalidCertificate
  else .invalidCertificate

/-- The replay reaches the reported value with no shorter witness. -/
def AttainsBy (actions : S → List A) (limit : Nat) (score : S → V) (value : V) (path : List A) :=
  RouteResult.Spec (m.ReachesBy actions (fun s => decide (score s = value))) limit (.found path)

def PeakSpecBy (actions : S → List A) (limit : Nat) (score : S → V) : PeakResult V A → Prop
  | .exact value path => m.AttainsBy actions limit score value path ∧
    ∀ xs, m.Permitted actions m.initial xs → ∀ out, m.replay xs = some out → score out.state ≤ value
  | .throughLimit value path => m.AttainsBy actions limit score value path ∧
    ∀ xs, xs.length ≤ limit → m.Permitted actions m.initial xs →
      ∀ out, m.replay xs = some out → score out.state ≤ value
  | .invalidCertificate => True

theorem peakBy_sound [LawfulBEq S] [DecidableEq A] (actions : S → List A) (limit : Nat) (score : S → V) :
    m.PeakSpecBy actions limit score (m.peakBy actions limit score) := by
  unfold peakBy
  dsimp only
  split
  · rename_i checked
    have witness := m.checkRouteBy_sound checked
    split
    · split
      · rename_i cert
        refine ⟨witness,?_⟩
        intro xs allowed out replay
        apply Classical.byContradiction
        intro bad
        obtain ⟨_,impossible,_⟩ := m.excludesBy_sound cert
          (path := xs) ⟨allowed,out,replay,decide_eq_true bad⟩
        contradiction
      · trivial
    · split
      · rename_i cert
        refine ⟨witness,?_⟩
        intro xs bound allowed out replay
        apply Classical.byContradiction
        intro bad
        obtain ⟨b,eq,le⟩ := m.excludesBy_sound cert
          (path := xs) ⟨allowed,out,replay,decide_eq_true bad⟩
        cases eq
        omega
      · trivial
  · trivial

/-- An exact peak bounds every reachable state when each reachable state
offers every input that its transition function accepts. -/
theorem peakBy_le [LawfulBEq S] [DecidableEq A] {actions : S → List A} {limit : Nat}
    {score : S → V} {value : V} {path : List A}
    (hit : m.peakBy actions limit score = .exact value path)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions s)
    {s : S} (reachable : m.Reachable s) : score s ≤ value := by
  have ok := m.peakBy_sound actions limit score
  rw [hit] at ok
  obtain ⟨xs,events,run⟩ := (m.reachable_iff_replay s).mp reachable
  exact ok.2 xs (m.run_coveredBy covers .start run) ⟨s,events⟩ run

/-- Maximize a state measurement, including the initial state. Use a total
order on values. Among equal maxima return a shortest input sequence. -/
def peak [DecidableEq A] (actions : List A) (limit : Nat) (score : S → V) : PeakResult V A :=
  m.peakBy (fun _ => actions) limit score

/-- The replay reaches the reported value with no shorter witness. -/
def Attains (actions : List A) (limit : Nat) (score : S → V) (value : V) (path : List A) :=
  RouteResult.Spec (m.Reaches actions (fun s => decide (score s = value))) limit (.found path)

def PeakSpec (actions : List A) (limit : Nat) (score : S → V) : PeakResult V A → Prop
  | .exact value path => m.Attains actions limit score value path ∧
    ∀ xs, (∀ a ∈ xs, a ∈ actions) → ∀ out, m.replay xs = some out → score out.state ≤ value
  | .throughLimit value path => m.Attains actions limit score value path ∧
    ∀ xs, xs.length ≤ limit → (∀ a ∈ xs, a ∈ actions) →
      ∀ out, m.replay xs = some out → score out.state ≤ value
  | .invalidCertificate => True

theorem peak_sound [LawfulBEq S] [DecidableEq A] (actions : List A) (limit : Nat) (score : S → V) :
    m.PeakSpec actions limit score (m.peak actions limit score) := by
  have ok := m.peakBy_sound (fun _ => actions) limit score
  unfold peak
  cases hit : m.peakBy (fun _ => actions) limit score <;> rw [hit] at ok
  · exact ⟨RouteResult.Spec.transfer ok.1 (m.reachesBy_fixed actions _),
      fun xs allowed => ok.2 xs (m.permitted_fixed actions allowed)⟩
  · exact ⟨RouteResult.Spec.transfer ok.1 (m.reachesBy_fixed actions _),
      fun xs short allowed => ok.2 xs short (m.permitted_fixed actions allowed)⟩
  · trivial

/-- An exact peak bounds every reachable state if the action list covers
every enabled transition from every reachable state. -/
theorem peak_le [LawfulBEq S] [DecidableEq A] {actions : List A} {limit : Nat}
    {score : S → V} {value : V} {path : List A}
    (hit : m.peak actions limit score = .exact value path)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (reachable : m.Reachable s) : score s ≤ value := by
  exact m.peakBy_le (actions := fun _ => actions) (limit := limit) hit covers reachable

end Peak

end System
end Gamelib
