import Samples.Gameplay
namespace Samples

inductive Input where
  | confirm | cancel | menu | custom (name : String)
  deriving BEq, Repr

structure Route where
  input : Input
  toScreen : String
  deriving Repr

structure Screen where
  name : String
  routes : List Route
  deriving Repr

structure Flow where
  home : String
  screens : List Screen

def Flow.step (f : Flow) (src : String) (key : Input) : Option String := do
  let screen ← f.screens.find? (·.name == src)
  let route ← screen.routes.find? (·.input == key)
  return route.toScreen

def Flow.reachable (f : Flow) (goal : String) : Nat → String → Bool
  | 0, src => src == goal
  | n+1, src => src == goal || f.screens.any fun s =>
    s.name == src && s.routes.any fun r => f.reachable goal n r.toScreen

/-- A simple path in a finite screen graph has fewer edges than screens. -/
def Flow.valid (f : Flow) : Bool :=
  let existsScreen := fun name => f.screens.any (·.name == name)
  existsScreen f.home && uniqueBy Screen.name f.screens &&
    f.screens.all fun s =>
      uniqueBy Route.input s.routes && s.routes.all (fun r => existsScreen r.toScreen) &&
      f.reachable s.name f.screens.length f.home && f.reachable f.home f.screens.length s.name

inductive Cue where
  | ui (text : String) (color : Color) (durationMs : Nat)
  | animation (clip : String) (durationMs markerMs : Nat)
  | vfx (asset : String) (color : Color) (particles durationMs : Nat)
  | sound (asset : String) (gainDb : Int) (durationMs : Nat)
  | shake (durationMs : Nat)
  | haptic (durationMs : Nat)
  deriving BEq, Repr

structure Binding where
  event : Event
  delayMs : Nat
  cue : Cue
  deriving Repr

structure Settings where
  muted : Bool := false
  reduceMotion : Bool := false
  vibration : Bool := true

def Settings.allows (s : Settings) : Cue → Bool
  | .sound .. => !s.muted
  | .shake .. | .vfx .. => !s.reduceMotion
  | .haptic .. => s.vibration
  | _ => true

structure Budget where
  maxParticles : Nat
  maxDelayMs : Nat
  syncToleranceMs : Nat

def Cue.valid (b : Budget) : Cue → Bool
  | .ui t _ d => !t.isEmpty && d > 0
  | .animation clip d m => !clip.isEmpty && d > 0 && m ≤ d
  | .vfx asset _ n d => !asset.isEmpty && n > 0 && n ≤ b.maxParticles && d > 0
  | .sound asset _ d => !asset.isEmpty && d > 0
  | .shake d | .haptic d => d > 0

structure Presentation where
  flow : Flow
  bindings : List Binding
  budget : Budget

/-- Animation timing starts at action onset. Other feedback is relative to impact. -/
def Presentation.timeline (p : Presentation) (o : Outcome) (s : Settings) :
    List (Nat × Cue) :=
  p.bindings.filterMap fun b =>
    if o.events.contains b.event && s.allows b.cue then
      let start := match b.cue with
        | .animation .. => o.impactMs - o.state.skill.windupMs
        | _ => o.impactMs
      some (start + b.delayMs, b.cue)
    else none

def Presentation.synced (p : Presentation) (skill : Skill) : Bool :=
  p.bindings.all fun b => match b.cue with
    | .animation _ _ marker =>
      let t := b.delayMs + marker
      t ≤ skill.windupMs + p.budget.syncToleranceMs &&
        skill.windupMs ≤ t + p.budget.syncToleranceMs
    | _ => b.delayMs ≤ p.budget.maxDelayMs

def Presentation.hasText (p : Presentation) (e : Event) : Bool :=
  p.bindings.any fun b => b.event == e && match b.cue with
    | .ui t _ d => !t.isEmpty && d > 0
    | _ => false

end Samples
