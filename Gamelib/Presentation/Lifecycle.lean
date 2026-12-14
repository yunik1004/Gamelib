import Gamelib.Logic.Contract
import Gamelib.Space.Navigation
import Gamelib.Presentation.Assembly
import Gamelib.Presentation.Feedback

namespace Gamelib

/-- Locate a visual component by its mounting path and check its material and color together. -/
def Assembly.appearance {I K G M C : Type} [DecidableEq I] [DecidableEq K]
    [DecidableEq M] [DecidableEq C] (scene : Assembly I K (Visual G M C))
    (root : I) (path : List K) (material : M) (color : C) :=
  scene.needs root path fun v => v.material == material && v.color == color

structure Track (Channel AssetId : Type) where
  channel : Channel
  asset : AssetId
  deriving Repr, DecidableEq

inductive Playback (C I : Type) where
  | start (track : Track C I)
  | stop (track : Track C I)
  | once (track : Track C I)
  deriving Repr, DecidableEq

/-- State-dependent persistent tracks and one-shot transition cues. -/
structure Presentation (S A C I : Type) where
  catalog : Catalog I C
  active : S → List (Track C I)
  cues : S → A → S → List (Track C I) := fun _ _ _ => []

namespace Presentation
variable {S A C I : Type} [DecidableEq C] [DecidableEq I] (p : Presentation S A C I)

/-- Retain shared tracks, stop obsolete ones before starting replacements, then play cues. -/
def expected (s : S) (a : A) (t : S) : List (Playback C I) :=
  let before := p.active s
  let after := p.active t
  (before.filter (!after.contains ·)).map Playback.stop ++
    (after.filter (!before.contains ·)).map Playback.start ++ (p.cues s a t).map Playback.once

def ready (s : S) (a : A) (t : S) : Bool :=
  let before := p.active s
  let after := p.active t
  before.eraseDups.length == before.length && after.eraseDups.length == after.length &&
    (before ++ after ++ p.cues s a t).all fun x => (p.catalog.issue x.asset x.channel).isNone

/-- Check the one-shot channels required by each declared transition, including unplayed edges. -/
def missingCues (edges : Transitions S A) (required : Edge S A → List C) :=
  edges.filterMap fun e =>
    let planned := p.cues e.source e.action e.target
    let missing := (required e).eraseDups.filter fun ch =>
      !planned.any (fun x => x.channel == ch && (p.catalog.issue x.asset ch).isNone)
    if missing.isEmpty then none else some (e,missing)

def contract (label : String) : Contract S A (Playback C I) :=
  ⟨label,fun s a out => p.ready s a out.state && out.signals == p.expected s a out.state⟩

theorem contract_iff (label : String) (s : S) (a : A) (out : Change S (Playback C I)) :
    (p.contract label).test s a out = true ↔
      p.ready s a out.state = true ∧ out.signals = p.expected s a out.state := by
  simp [contract]

end Presentation
end Gamelib
