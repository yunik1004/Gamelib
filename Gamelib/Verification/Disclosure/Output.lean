import Gamelib.Core.Grouping.Ordered

/-! Check whether a sequence of outputs distinguishes scenarios too early. -/

namespace Gamelib.Disclosure

section Output

variable {S T P V : Type}

/-- Two scenarios that the permitted history cannot distinguish at this step. -/
structure Leak (T S : Type) where
  before : List T
  step : T
  left : S
  right : S
  deriving Repr, DecidableEq

variable (permit : T → S → P) (output : T → S → V) (cases : List S)

/-- At each checkpoint, equal permitted histories imply equal current outputs. -/
def Safe (steps : List T) : Prop :=
  ∀ pre t post, steps = pre ++ t :: post →
    ∀ x ∈ cases, ∀ y ∈ cases,
      (∀ u ∈ t :: pre, permit u x = permit u y) → output t x = output t y

/-- A renderer that only receives permitted data works for any scenario list. -/
theorem safe_render (render : T → P → V) (steps : List T) :
    Safe permit (fun t s => render t (permit t s)) cases steps := by
  intro pre t post _ x _ y _ same
  exact congrArg (render t) (same t (by simp))

/-- A successful check covers all earlier outputs for scenarios whose
permitted histories still agree at the end of the checked sequence. -/
theorem Safe.history {steps : List T} (safe : Safe permit output cases steps)
    {x y : S} (hx : x ∈ cases) (hy : y ∈ cases)
    (same : steps.map (fun t => permit t x) = steps.map (fun t => permit t y)) :
    steps.map (fun t => output t x) = steps.map (fun t => output t y) := by
  apply List.map_inj_left.mpr
  intro t mem
  obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp mem
  apply safe pre t post eq x hx y hy
  intro u seen
  apply List.map_inj_left.mp same
  rw [eq]
  rcases List.mem_cons.mp seen with rfl | earlier
  · simp
  · exact List.mem_append_left _ earlier

private def agrees (past : List T) (t : T) : Prop :=
  ∀ x ∈ cases, ∀ y ∈ cases,
    (∀ u ∈ t :: past, permit u x = permit u y) → output t x = output t y

private theorem safe_append (past : List T) (t : T) :
    Safe permit output cases (past ++ [t]) ↔
      Safe permit output cases past ∧ agrees permit output cases past t := by
  constructor
  · intro h
    refine ⟨?_,h past t [] rfl⟩
    intro pre u post eq
    exact h pre u (post ++ [t]) (by rw [eq,List.append_assoc]; rfl)
  · rintro ⟨prior,now⟩ pre u post eq
    have rev := List.reverse_reverse post
    cases h : post.reverse with
    | nil =>
      rw [h,List.reverse_nil] at rev
      subst post
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp eq
      exact now
    | cons v vs =>
      rw [h,List.reverse_cons] at rev
      rw [← rev,← List.cons_append,← List.append_assoc] at eq
      exact prior pre u vs.reverse (List.append_singleton_inj.mp eq).1

variable [Ord P] [DecidableEq V]

private def scan (past : List T) : List T → Option (Leak T S)
  | [] => none
  | t :: ts =>
    match keyConflict? (fun s => (t :: past).map (fun u => permit u s)) (output t) cases with
    | some (x,y) => some ⟨past.reverse,t,x,y⟩
    | none => scan (t :: past) ts

/-- Check the supplied order. Past disclosures remain available to the observer. -/
def firstLeak? (steps : List T) := scan permit output cases [] steps

variable [BEq P] [LawfulBEq P] [Std.TransOrd P] [Std.LawfulEqOrd P]

private theorem scan_spec (past steps : List T) (prior : Safe permit output cases past.reverse) :
    match scan permit output cases past steps with
    | none => Safe permit output cases (past.reverse ++ steps)
    | some w =>
      (∃ rest, past.reverse ++ steps = w.before ++ w.step :: rest) ∧
      Safe permit output cases w.before ∧ w.left ∈ cases ∧ w.right ∈ cases ∧
      (∀ u ∈ w.step :: w.before, permit u w.left = permit u w.right) ∧
      output w.step w.left ≠ output w.step w.right := by
  induction steps generalizing past with
  | nil => simpa [scan] using prior
  | cons t ts ih =>
    rw [scan]
    cases hit : keyConflict? (fun s => (t :: past).map (fun u => permit u s)) (output t) cases with
    | some pair =>
      obtain ⟨x,y⟩ := pair
      obtain ⟨hx,hy,equal,bad⟩ := keyConflict_some _ _ hit
      exact ⟨⟨ts,rfl⟩,prior,hx,hy,by simpa [List.map_inj_left] using equal,bad⟩
    | none =>
      have now : agrees permit output cases past.reverse t := by
        intro x hx y hy same
        apply (keyConflict_none _ _ _).mp hit x hx y hy
        exact List.map_inj_left.mpr (by simpa using same)
      have next : Safe permit output cases (t :: past).reverse := by
        rw [List.reverse_cons,safe_append]
        exact ⟨prior,now⟩
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih _ next

theorem firstLeak_some {steps : List T} {w : Leak T S}
    (hit : firstLeak? permit output cases steps = some w) :
    (∃ rest, steps = w.before ++ w.step :: rest) ∧
      Safe permit output cases w.before ∧ w.left ∈ cases ∧ w.right ∈ cases ∧
      (∀ u ∈ w.step :: w.before, permit u w.left = permit u w.right) ∧
      output w.step w.left ≠ output w.step w.right := by
  have spec := scan_spec permit output cases [] steps (by simp [Safe])
  unfold firstLeak? at hit
  rw [hit] at spec
  exact spec

theorem firstLeak_none_iff (steps : List T) :
    firstLeak? permit output cases steps = none ↔ Safe permit output cases steps := by
  constructor
  · intro clean
    have spec := scan_spec permit output cases [] steps (by simp [Safe])
    unfold firstLeak? at clean
    rw [clean] at spec
    exact spec
  · intro safe
    cases hit : firstLeak? permit output cases steps with
    | none => rfl
    | some w =>
      obtain ⟨⟨rest,eq⟩,_,left,right,agree,bad⟩ := firstLeak_some permit output cases hit
      exact (bad (safe _ _ rest eq _ left _ right agree)).elim

end Output

end Gamelib.Disclosure
