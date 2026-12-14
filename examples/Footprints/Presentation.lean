import Footprints.Interface
open Gamelib
namespace Footprints

inductive Trace where
  | boundary | untouched | outward | fur
  deriving Repr, DecidableEq

def traceFor : Result → Trace
  | .tooClose => .boundary
  | .wrongItem => .untouched
  | .tooFar => .outward
  | .trust => .fur

structure Contrast where
  main : Fin 10001
  hover : Fin 10001
  decor : Fin 10001
  deriving Repr

def contrastSpec : Requirement Contrast :=
  ⟨"DBT-ART01/02/06", fun c => c.main.val ≥ 3500 ∧
    5*c.hover.val = 6*c.main.val ∧ 4*c.decor.val = 3*c.main.val⟩

def marks (r : Result) : Asset Trace Contrast :=
  ⟨traceFor r,"TRACE-01",⟨3500,4200,2625⟩⟩

inductive Motion where
  | lick (count : Nat) | enter | rest | leave | press (count : Nat) | curl
  | paw (count gapMs : Nat) | sit | ears | groom | loaf | eyesClosed
  | breath | stop | sniff | sleep
  deriving Repr

abbrev Clip := Animation Nat Motion
def useItem (item : Item) : Clip := Sequence.animation <| match item with
  | .water => ⟨[(.lick 12,4800)],.rest⟩
  | .box => ⟨[(.enter,1500),(.rest,6000),(.leave,1500)],.rest⟩
  | .blanket => ⟨[(.press 4,4000),(.curl,5000)],.rest⟩
  | .ball => ⟨[(.paw 2 1200,4200)],.rest⟩

def posture (stage : Stage) : Clip := Sequence.animation <| match stage with
  | .wary => ⟨[(.sit,2000),(.ears,1000)],.breath⟩
  | .watch => ⟨[(.groom,4800)],.sit⟩
  | .stay => ⟨[(.loaf,2500),(.eyesClosed,600)],.breath⟩

inductive Sound where
  | step | sniff | lap | cardboard | fabric | paper | breath
  deriving Repr, DecidableEq
inductive Bus where
  | master | ambience | music | sfx
  deriving Repr, DecidableEq

def gain : Bus → Int
  | .master => -3
  | .ambience => -12
  | .music => -18
  | .sfx => -9

def slider (x : Nat) := min 100 (((x - 1512 + 6) / 12) * 5)

def itemSound : Item → Sound
  | .water => .lap
  | .box => .cardboard
  | .blanket => .fabric
  | .ball => .paper

structure Scene where
  clips : List Clip
  sound : Audio Sound Bus Int
  deriving Repr

def scene (n : Night) : Scene :=
  let i := n.placement.item
  let fx := fun sound => Audio.mk sound Bus.sfx (gain .sfx)
  match n.result with
  | .tooClose => ⟨[⟨[⟨0,.stop⟩]⟩],fx .step⟩
  | .wrongItem => ⟨[⟨[⟨0,.sniff⟩]⟩],fx .sniff⟩
  | .tooFar => ⟨[useItem i],fx (itemSound i)⟩
  | .trust => ⟨[useItem i,posture n.progress.stage],fx (itemSound i)⟩

inductive Output where
  | performance (s : Scene)
  | clue (t : Asset Trace Contrast)
  | finalSleep
  deriving Repr

def presentation : Event → Option Output
  | .settled n => some (.performance (scene n))
  | .traceShown n => some (.clue (marks n.result))
  | .sleep => some .finalSleep
  | _ => none

def render (phase : Phase) : Option Output :=
  match phase with
  | .observe n => presentation (.settled n)
  | .trace n => presentation (.traceShown n)
  | .sleeping => presentation .sleep
  | _ => none

end Footprints
