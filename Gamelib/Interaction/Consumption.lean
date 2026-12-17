import Gamelib.Core.Foundation.Types
import Gamelib.Interaction.Prompt
import Gamelib.Interaction.Rest
import Gamelib.Time.Order

namespace Gamelib

/-- Press prompts share exclusive ownership. Rests observe the original key state. -/
inductive InputCue (K : Type) where
  | press (prompt : Prompt K)
  | rest (key : K) (span : Interval Nat)

namespace InputCue
variable {K : Type} [DecidableEq K]

private def restWith (read : Interval Nat → Bool → Bool) (span : Interval Nat)
    (now : Nat) (held : Bool) : Judgment :=
  if h : span.first ≤ now then
    let seen : Interval Nat := ⟨span.first,min now span.last,Nat.le_min.mpr ⟨h,span.ordered⟩⟩
    if !read seen held then .missed
    else if now < span.last then .pending else .hit
  else .pending

/-- Fail on the first observed violation. Award a rest only at its final tick. -/
def judgeRest (key : K) (span : Interval Nat) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : Bool := false) : Judgment :=
  restWith (fun s h => KeyChange.quiet key s events h) span now held

theorem rest_hit_iff (key : K) (span : Interval Nat) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : Bool) :
    judgeRest key span events now held = .hit ↔
      span.last ≤ now ∧ KeyChange.quiet key span events held := by
  have := span.ordered
  by_cases done : span.last ≤ now
  · simp [judgeRest, restWith, done, show span.first ≤ now by omega, Nat.min_eq_right done,
      Nat.not_lt_of_le done]
  · simp [judgeRest, restWith, done, Nat.lt_of_not_ge done]
    grind

def prompts (cs : List (InputCue K)) : List (Prompt K) :=
  cs.filterMap fun
    | .press p => some p
    | .rest .. => none

private def merge (restResult : K → Interval Nat → Judgment) :
    List (InputCue K) → List (Judgment × Option Nat) → List (Judgment × Option Nat)
  | [], _ => []
  | .rest k s :: cs, rs => (restResult k s, none) :: merge restResult cs rs
  | .press _ :: cs, r :: rs => r :: merge restResult cs rs
  | .press _ :: _, [] => []

private def mergeRev (f : K → Interval Nat → Judgment) (acc : List (Judgment × Option Nat)) :
    List (InputCue K) → List (Judgment × Option Nat) → List (Judgment × Option Nat)
  | .rest k s :: cs, rs => mergeRev f ((f k s,none) :: acc) cs rs
  | .press _ :: cs, r :: rs => mergeRev f (r :: acc) cs rs
  | _, _ => acc.reverse

omit [DecidableEq K] in
private theorem mergeRev_eq (f : K → Interval Nat → Judgment) (acc : List (Judgment × Option Nat))
    (cs : List (InputCue K)) (rs : List (Judgment × Option Nat)) :
    mergeRev f acc cs rs = acc.reverse ++ merge f cs rs := by
  induction cs generalizing acc rs with
  | nil => simp [mergeRev,merge]
  | cons c cs ih =>
    cases c <;> cases rs <;> simp [mergeRev,merge,ih]

private def mergeTR (f : K → Interval Nat → Judgment) := mergeRev f []

@[csimp] private theorem merge_eq : @merge = @mergeTR := by
  funext K f cs rs
  simp [mergeTR,mergeRev_eq]

omit [DecidableEq K] in
private theorem merge_spec (f : K → Interval Nat → Judgment) (cs : List (InputCue K))
    (rs : List (Judgment × Option Nat)) (len : rs.length = (prompts cs).length) :
    (merge f cs rs).length = cs.length ∧
      (merge f cs rs).filterMap Prod.snd = rs.filterMap Prod.snd := by
  induction cs generalizing rs with
  | nil => simp [prompts] at len; simp [merge,len]
  | cons c cs ih =>
    cases c with
    | rest k s =>
      have h := ih rs (by simpa [prompts] using len)
      simp [merge,h]
    | press p =>
      cases rs with
      | nil => simp [prompts] at len
      | cons r rs =>
        have h := ih rs (by simpa [prompts] using len)
        simp [merge,h,List.filterMap_cons]

private def repeatedKeys (cs : List (InputCue K)) (now : Nat) : List K := Id.run do
  let mut seen := []
  let mut repeated := []
  for c in cs do
    if let .rest k s := c then
      if s.first ≤ now && !repeated.contains k then
        if seen.contains k then repeated := k :: repeated
        else seen := k :: seen
  return repeated

private def readCached (events : Timeline Nat (KeyChange K)) (k : K)
    (s : Interval Nat) (held : Bool) : List (K × KeyChange.Index K) → Bool
  | [] => KeyChange.quiet k s events held
  | (key,idx)::tail => if key = k then idx.quiet s held else readCached events k s held tail

private def restResult (events : Timeline Nat (KeyChange K)) (now : Nat) (held : List K)
    (cache : List (K × KeyChange.Index K)) (k : K) (s : Interval Nat) :=
  restWith (fun span h => readCached events k span h cache) s now (held.contains k)

private def combine (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : List K) (rs : List (Judgment × Option Nat)) :=
  merge (restResult events now held []) cs rs

private def combineCached (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : List K) (rs : List (Judgment × Option Nat)) :=
  let cache := (repeatedKeys cs now).map fun k => (k,KeyChange.index k events)
  merge (restResult events now held cache) cs rs

@[csimp] private theorem combine_eq : @combine = @combineCached := by
  funext K inst cs events now held rs
  have same (k : K) (s : Interval Nat) (h : Bool) (keys : List K) :
      readCached events k s h (keys.map fun x => (x,KeyChange.index x events)) =
        KeyChange.quiet k s events h := by
    induction keys with
    | nil => rfl
    | cons x keys ih =>
      rw [List.map_cons,readCached]
      split
      · subst x
        exact KeyChange.index_quiet ..
      · exact ih
  unfold combine combineCached
  apply congrArg (fun f => merge f cs rs)
  funext key span
  simp only [restResult,same,readCached]

/-- Judge in chart order. A press that violates a rest can still own a press prompt. -/
def judge (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K)) (now : Nat)
    (held : List K := []) : Judgments K :=
  let ps := Prompt.judge (prompts cs) events now held
  { results := combine cs events now held ps.results
    unused := ps.unused
    unique := by
      unfold combine
      rw [(merge_spec (restResult events now held []) cs ps.results (Prompt.judge_length ..)).2]
      exact ps.unique }

private def judgeObserved (cs : List (InputCue K)) (seen : List (Press K))
    (quiet : K → Interval Nat → Bool → Bool) (now : Nat) (held : List K) : Judgments K :=
  let ps := Prompt.judgePresses (prompts cs) seen now
  let rest := fun k span => restWith (quiet k) span now (held.contains k)
  { results := merge rest cs ps.results
    unused := ps.unused
    unique := by
      rw [(merge_spec rest cs ps.results (Prompt.judgePresses_length ..)).2]
      exact ps.unique }

/-- Reuse chronological fresh presses and a closed-interval rest query. Supply the same
initially held keys used to extract the presses. Future presses stay hidden. -/
def judgeWith (cs : List (InputCue K)) (presses : List (Press K))
    (quiet : K → Interval Nat → Bool → Bool) (now : Nat) (held : List K := []) : Judgments K :=
  judgeObserved cs (presses.takeWhile (·.tick ≤ now)) quiet now held

theorem judgeWith_edges (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : List K) :
    judgeWith cs (Press.edges events held) (fun k s h => KeyChange.quiet k s events h) now held =
      judge cs events now held := by
  unfold judgeWith
  rw [TimeOrder.takeWhile_eq_filter Press.tick _ now (Press.edges_ordered events held)]
  rfl

theorem judge_length (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : List K) :
    (judge cs events now held).results.length = cs.length :=
  (merge_spec (fun k s => judgeRest k s events now (held.contains k)) cs _
    (Prompt.judge_length (prompts cs) events now held)).1

/-- A replay hits every row if its press assignment and all its rests succeed. -/
theorem judge_hits (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : List K)
    (presses : ∀ r ∈ (Prompt.judge (prompts cs) events now held).results, r.1 = .hit)
    (rests : ∀ k s, rest k s ∈ cs → judgeRest k s events now (held.contains k) = .hit) :
    ∀ r ∈ (judge cs events now held).results, r.1 = .hit := by
  let f := fun k s => judgeRest k s events now (held.contains k)
  suffices ∀ rs : List (Judgment × Option Nat), (∀ r ∈ rs, r.1 = .hit) →
      ∀ r ∈ merge f cs rs, r.1 = .hit from this _ presses
  clear presses
  induction cs with
  | nil => simp [merge]
  | cons c cs ih =>
    specialize ih (fun k s m => rests k s (List.mem_cons_of_mem _ m))
    intro rs all
    cases c with
    | rest k s =>
      exact List.forall_mem_cons.mpr ⟨rests k s (by simp),ih rs all⟩
    | press p =>
      cases rs with
      | nil => simp [merge]
      | cons r rs =>
        obtain ⟨hit,tail⟩ := List.forall_mem_cons.mp all
        exact List.forall_mem_cons.mpr ⟨hit,ih rs tail⟩

theorem press_ids (cs : List (InputCue K)) (events : Timeline Nat (KeyChange K))
    (now : Nat) (held : List K) :
    (judge cs events now held).results.filterMap Prod.snd =
      (Prompt.judge (prompts cs) events now held).results.filterMap Prod.snd :=
  (merge_spec (fun k s => judgeRest k s events now (held.contains k)) cs _
    (Prompt.judge_length (prompts cs) events now held)).2

end InputCue
end Gamelib
