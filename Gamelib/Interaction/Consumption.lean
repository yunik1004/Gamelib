import Gamelib.Interaction.Basic

namespace Gamelib

structure KeyChange (K : Type) where
  key : K
  down : Bool
  deriving Repr, DecidableEq

structure Press (K : Type) where
  id : Nat
  key : K
  tick : Nat
  deriving Repr, DecidableEq

/-- Include the whole observation window. The inner interval scores on-time presses. -/
structure Prompt (K : Type) where
  key : K
  start : Nat
  target : Interval Nat
  stop : Nat
  begins : start ≤ target.first := by decide
  ends : target.last ≤ stop := by decide

inductive Judgment where
  | pending | early | hit | late | missed
  deriving DecidableEq, Repr

namespace Press
variable {K : Type} [DecidableEq K]

/-- IDs refer to original input positions. Equal timestamps retain source order. -/
def edges (events : Timeline Nat (KeyChange K)) (held : List K := []) : List (Press K) :=
  Id.run do
    let mut down := held.eraseDups
    let mut out := #[]
    for (e,i) in events.zipIdx.mergeSort (fun a b => a.1.atTime ≤ b.1.atTime) do
      let k := e.event.key
      if e.event.down then
        unless down.contains k do
          out := out.push ⟨i,k,e.atTime⟩
          down := k::down
      else down := down.erase k
    return out.toList

def remaining (xs : List (Press K)) (used : List Nat) :=
  xs.filter fun x => !used.contains x.id

omit [DecidableEq K] in
theorem unused (xs : List (Press K)) (used : List Nat) (x : Press K)
    (h : x ∈ remaining xs used) : x.id ∉ used := by
  simpa using (List.mem_filter.mp h).2

end Press

structure Judgments (K : Type) where
  results : List (Judgment × Option Nat)
  unused : List (Press K)
  unique : (results.filterMap Prod.snd).Nodup

namespace Prompt
variable {K : Type} [DecidableEq K]

private def score (p : Prompt K) (t : Nat) : Judgment :=
  if t < p.target.first then .early else if t ≤ p.target.last then .hit else .late

private def assign (now : Nat) (xs : List (Press K)) :
    List (Prompt K) → List (Judgment × Option Nat)
  | [] => []
  | p::ps =>
    match xs.find? (fun x => x.key == p.key && p.start ≤ x.tick && x.tick ≤ min now p.stop) with
    | none => (if now < p.stop then .pending else .missed,none) :: assign now xs ps
    | some x => (p.score x.tick,some x.id) :: assign now (Press.remaining xs [x.id]) ps

private theorem owned (now : Nat) (xs : List (Press K)) (ps : List (Prompt K)) :
    let ids := (assign now xs ps).filterMap Prod.snd
    ids.Nodup ∧ ∀ i ∈ ids, ∃ x ∈ xs, x.id = i := by
  induction ps generalizing xs with
  | nil => simp [assign]
  | cons p ps ih =>
    simp only [assign]
    split
    · simpa using ih xs
    · rename_i x hx
      obtain ⟨nd,sub⟩ := ih (Press.remaining xs [x.id])
      simp only [List.filterMap_cons,List.nodup_cons,List.mem_cons]
      refine ⟨⟨?_,nd⟩,?_⟩
      · intro h
        obtain ⟨y,hy,eq⟩ := sub _ h
        exact Press.unused xs [x.id] y hy (by simp [eq])
      · intro i hi
        rcases hi with rfl | hi
        · exact ⟨x,List.mem_of_find?_eq_some hx,rfl⟩
        · obtain ⟨y,hy,eq⟩ := sub _ hi
          exact ⟨y,(List.mem_filter.mp hy).1,eq⟩

/-- Earlier prompts have priority. Only presses observed by now enter the result. -/
def judge (ps : List (Prompt K)) (events : Timeline Nat (KeyChange K)) (now : Nat)
    (held : List K := []) : Judgments K :=
  let xs := (Press.edges events held).filter (·.tick ≤ now)
  let results := assign now xs ps
  ⟨results,Press.remaining xs (results.filterMap Prod.snd),(owned now xs ps).1⟩

end Prompt
end Gamelib

namespace Gamelib.KeyChange

/-- True when the key stays up throughout a closed interval. Include prior held state. -/
def quiet {K : Type} [DecidableEq K] (key : K) (span : Interval Nat)
    (events : Timeline Nat (KeyChange K)) (held : Bool := false) : Bool :=
  let relevant := (events.filter fun e => e.event.key == key && e.atTime ≤ span.last).mergeSort
    (fun a b => a.atTime ≤ b.atTime)
  let before := relevant.takeWhile (·.atTime < span.first)
  let down := (before.getLast?.map (·.event.down)).getD held
  !down && !(during span (fun e => e.down) relevant)

end Gamelib.KeyChange
