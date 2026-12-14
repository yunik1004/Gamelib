import Samples.Design
namespace Samples

inductive Media where
  | sprite | model | texture | rig | animation | effect | font | music | sound | voice
  | script | shader | custom (kind : String)
  deriving BEq, Repr

structure Asset where
  key : String
  kind : Media
  direction : String
  dependencies : List String := []
  source : Option String := none
  deriving Repr

structure Widget where
  key : String
  left : Nat
  top : Nat
  width : Nat
  height : Nat
  label : String
  visual : Option String := none
  deriving Repr

structure Layout where
  screen : String
  width : Nat
  height : Nat
  widgets : List Widget

structure Resources where
  catalog : List Asset
  layouts : List Layout
  flow : Flow
  locales : List String
  translate : String → String → Option String

def Resources.has (r : Resources) (key : String) (kind : Media) : Bool :=
  r.catalog.any fun a => a.key == key && a.kind == kind

def Resources.supports (r : Resources) : Cue → Bool
  | .animation k .. => r.has k .animation
  | .sound k .. => r.has k .sound || r.has k .voice || r.has k .music
  | .vfx k .. => r.has k .effect
  | _ => true

def Resources.valid (r : Resources) : Bool :=
  r.flow.valid && uniqueBy Asset.key r.catalog && uniqueBy Layout.screen r.layouts &&
  (r.catalog.all fun a => !a.key.isEmpty && !a.direction.isEmpty &&
    a.dependencies.all fun k => k != a.key && r.catalog.any (·.key == k)) &&
  (r.flow.screens.all fun s => r.layouts.any (·.screen == s.name)) &&
  (r.layouts.all fun l =>
    r.flow.screens.any (·.name == l.screen) && l.width > 0 && l.height > 0 &&
    uniqueBy Widget.key l.widgets && l.widgets.all fun w =>
      w.width > 0 && w.height > 0 && w.left+w.width ≤ l.width && w.top+w.height ≤ l.height &&
      w.visual.all (fun k => r.has k .sprite) &&
      r.locales.all fun lang => (r.translate lang w.label).any (fun t => !t.isEmpty))

/-- Model command acceptance order independently of network transport. -/
structure Session (Player State : Type) where
  participants : List Player
  turn : Nat
  state : State

structure Command (Player Action : Type) where
  sender : Player
  turn : Nat
  action : Action

def Session.commit {P S A : Type} [BEq P] (s : Session P S)
    (commands : List (Command P A)) (resolve : S → List (P × A) → Option S) :
    Option (Session P S) := do
  guard (!s.participants.isEmpty && uniqueBy id s.participants &&
    commands.length == s.participants.length && commands.all (·.turn == s.turn))
  let inputs ← s.participants.mapM fun p => do
    let c ← commands.find? (·.sender == p)
    pure (p,c.action)
  let state ← resolve s.state inputs
  return { s with turn := s.turn + 1, state }

structure Weighted (α : Type) where
  value : α
  weight : Nat

/-- Map an external zero-based ticket to cumulative weights. -/
def pick {α : Type} : List (Weighted α) → Nat → Option α
  | [], _ => none
  | x :: xs, ticket => if ticket < x.weight then some x.value else pick xs (ticket-x.weight)

end Samples
