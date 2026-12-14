import Gamelib.Verification.Progress
namespace Gamelib

/-- Enumerate assignments with one legal destination per item and capacity one per slot. -/
def allocations {I S : Type} [DecidableEq S] (allowed : I → List S) :
    List I → List (List (I × S))
  | [] => [[]]
  | x :: xs =>
    let slots := (allowed x).eraseDups
    if slots.isEmpty then [] else
    (allocations allowed xs).flatMap fun a =>
      let occupied := a.map Prod.snd
      slots.filterMap fun s =>
        if occupied.contains s then none else some ((x,s)::a)

/-- Grow backwards from the goal set. The index of the first layer is an escape rank. -/
def layersTo {S : Type} [DecidableEq S] (states : List S) (next : S → List S)
    (known : List S) : Nat → List (List S)
  | 0 => [known]
  | n+1 =>
    let added := states.filter fun s => !known.contains s && (next s).any known.contains
    if added.isEmpty then [known] else known :: layersTo states next (added ++ known) n

def progressTo {S : Type} [DecidableEq S] (states : List S) (next : S → List S)
    (goal : S → Bool) : Progress S :=
  let ls := layersTo states next (states.filter goal) states.length
  ⟨states,next,goal,fun s => ls.findIdx (·.contains s)⟩

end Gamelib
