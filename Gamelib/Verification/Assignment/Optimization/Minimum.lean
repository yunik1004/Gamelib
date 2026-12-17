import Gamelib.Core.Foundation.Types
import Gamelib.Verification.Assignment.Optimization.Costs

namespace Gamelib.Assignment

variable {A : Type} (compatible : A → A → Bool)

private def withinBounds (limits : List (Limit A)) (rev : List A) (rows : List (List A)) :=
  limits.all fun b => b.measure.bound rev rows ≤ b.maximum

variable (required : List (CountRule A)) (limits : List (Limit A))
  (objective : Objective A) (accept : List A → Bool)

private def allowed (xs : List A) := (required.all fun r => r.accepts xs) &&
    ((limits.all fun b => b.accepts xs) && accept xs)

-- Compute the shared bound only once a solution exists. A better solution
-- from any sibling may make the rest of this row unnecessary.
private def scanRow (lower : Thunk Nat)
    (step : Option (List A × Nat) → A → Option (List A × Nat)) :
    List A → Option (List A × Nat) → Option (List A × Nat)
  | [], best => best
  | x :: row, best =>
    if best.any (fun p => p.2 ≤ lower.get) then best
    else scanRow lower step row (step best x)

private def explore : Nat → List (List A) → List A →
    Option (List A × Nat) → Option (List A × Nat)
  | _, [], rev, best =>
    let xs := rev.reverse
    if allowed required limits accept xs then
      let cost := objective.score xs
      if best.any (fun p => p.2 ≤ cost) then best else some (xs,cost)
    else best
  | 0, _ :: _, _, best => best
  | fuel+1, row :: rest, rev, best =>
    if countsPossible required rev (row :: rest) && withinBounds limits rev (row :: rest) then
      scanRow (Thunk.mk fun _ => objective.bound rev (row :: rest)) (fun acc x =>
        let next := rest.map (List.filter (compatible x))
        if next.any List.isEmpty then acc
        else explore fuel next (x :: rev) acc) row best
    else best

private def Candidate (rows : List (List A)) (rev ys : List A) : Prop :=
  ∃ xs, Valid compatible rows xs ∧ ys = rev.reverse ++ xs ∧ allowed required limits accept ys

private def Below (result : Option (List A × Nat)) (n : Nat) : Prop :=
  ∃ pair, result = some pair ∧ pair.2 ≤ n

private structure Improved (P : List A → Prop) (old result : Option (List A × Nat)) : Prop where
  source : result = old ∨ ∃ xs, result = some (xs,objective.score xs) ∧ P xs
  keep : ∀ n, Below old n → Below result n
  cover : ∀ xs, P xs → Below result (objective.score xs)

private theorem scanRow_improved (P : A → List A → Prop) (lower : Thunk Nat)
    (step : Option (List A × Nat) → A → Option (List A × Nat))
    (row : List A) (bound : ∀ x ∈ row, ∀ ys, P x ys → lower.get ≤ objective.score ys)
    (ok : ∀ acc x, Improved objective (P x) acc (step acc x))
    (best : Option (List A × Nat)) :
    Improved objective (fun ys => ∃ x ∈ row, P x ys) best (scanRow lower step row best) := by
  induction row generalizing best with
  | nil => exact ⟨Or.inl rfl,fun _ h => h,by simp⟩
  | cons x row ih =>
    rw [scanRow]
    split
    · rename_i stop
      refine ⟨Or.inl rfl,fun _ h => h,?_⟩
      rintro ys ⟨y,mem,pass⟩
      cases best <;> simp at stop
      exact ⟨_,rfl,Nat.le_trans stop (bound y mem _ pass)⟩
    have first := ok best x
    have rest := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy)) (step best x)
    refine ⟨?_,fun n h => rest.keep n (first.keep n h),?_⟩
    · rcases rest.source with eq | ⟨xs,eq,y,mem,pass⟩
      · rw [eq]
        rcases first.source with same | ⟨xs,hit,pass⟩
        · exact Or.inl same
        · exact Or.inr ⟨xs,hit,x,by simp,pass⟩
      · exact Or.inr ⟨xs,eq,y,List.mem_cons_of_mem _ mem,pass⟩
    · rintro ys ⟨y,mem,pass⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact rest.keep _ (first.cover _ pass)
      · exact rest.cover _ ⟨y,mem,pass⟩

private theorem explore_spec (fuel : Nat) (rows : List (List A)) (rev : List A)
    (best : Option (List A × Nat)) (len : rows.length = fuel) :
    Improved objective (Candidate compatible required limits accept rows rev) best
      (explore compatible required limits objective accept fuel rows rev best) := by
  induction fuel generalizing rows rev best with
  | zero =>
    simp at len
    subst rows
    have eq : Candidate compatible required limits accept [] rev =
        (fun ys => ys = rev.reverse ∧ allowed required limits accept ys) := by
      funext ys
      apply propext
      constructor
      · rintro ⟨xs,h,rfl,ok⟩
        cases xs with
        | nil => simpa using ok
        | cons => exact False.elim h.1
      · rintro ⟨rfl,ok⟩
        exact ⟨[],by simp [Valid,Picks],by simp,ok⟩
    rw [eq,explore]
    split
    · rename_i pass
      dsimp only
      split
      · rename_i stop
        refine ⟨Or.inl rfl,fun _ h => h,?_⟩
        rintro xs ⟨rfl,_⟩
        cases best <;> simp at stop
        exact ⟨_,rfl,stop⟩
      · rename_i better
        refine ⟨Or.inr ⟨_,rfl,rfl,pass⟩,?_,?_⟩
        · rintro n ⟨xs,rfl,le⟩
          simp at better
          exact ⟨_,rfl,by dsimp; omega⟩
        · rintro xs ⟨rfl,_⟩
          exact ⟨_,rfl,Nat.le_refl _⟩
    · rename_i fail
      exact ⟨Or.inl rfl,fun _ h => h,by rintro _ ⟨rfl,h⟩; contradiction⟩
  | succ fuel ih =>
    cases rows with
    | nil => simp at len
    | cons row rest =>
      rw [explore]
      split
      · let next := fun x => rest.map (List.filter (compatible x))
        have eq : Candidate compatible required limits accept (row :: rest) rev =
            (fun ys => ∃ x ∈ row, Candidate compatible required limits accept (next x) (x :: rev) ys) := by
          funext ys
          apply propext
          constructor
          · rintro ⟨xs,h,rfl,ok⟩
            cases xs with
            | nil => exact False.elim h.1
            | cons x xs =>
              obtain ⟨mem,tail⟩ := (valid_cons ..).mp h
              exact ⟨x,mem,xs,tail,by simp,ok⟩
          · rintro ⟨x,mem,xs,h,rfl,ok⟩
            exact ⟨x::xs,(valid_cons ..).mpr ⟨mem,h⟩,by simp,ok⟩
        rw [eq]
        apply scanRow_improved objective (fun x =>
          Candidate compatible required limits accept (next x) (x :: rev))
        · rintro x hx ys ⟨xs,h,rfl,_⟩
          have lower := objective.lower rev ((valid_cons compatible row rest x xs).mpr ⟨hx,h⟩).1
          simpa [Thunk.get] using lower
        intro acc x
        dsimp only
        split
        · rename_i empty
          refine ⟨Or.inl rfl,fun _ h => h,?_⟩
          rintro ys ⟨xs,h,_⟩
          have nonempty := valid_nonempty compatible h
          unfold next at nonempty
          simp [nonempty] at empty
        · exact ih _ _ _ (by simpa [next] using len)
      · rename_i no
        refine ⟨Or.inl rfl,fun _ h => h,?_⟩
        rintro ys ⟨xs,h,rfl,ok⟩
        have pass := (Bool.and_eq_true_iff.mp ok).1
        have possible := countsPossible_of_picks (rev := rev) (rules := required) h.1 (by
          simpa [CountRule.accepts,List.countP_append] using pass)
        have affordable : withinBounds limits rev (row :: rest) := by
          have fits := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
          simp only [withinBounds,Limit.accepts,List.all_eq_true,decide_eq_true_eq] at fits ⊢
          exact fun b mem => Nat.le_trans (b.measure.lower rev h.1) (fits b mem)
        simp [possible,affordable] at no

/-- Minimize the objective while enforcing inclusive limits, required counts, pairwise
compatibility and the final predicate. Keep the first assignment on ties. -/
def minimizeWithin (rows : List (List A)) (required : List (CountRule A))
    (limits : List (Limit A)) (objective : Objective A) (accept : List A → Bool := fun _ => true) :
    Option (List A × Nat) :=
  explore compatible required limits objective accept rows.length rows [] none

theorem minimizeWithin_spec (rows : List (List A)) (required : List (CountRule A))
    (limits : List (Limit A)) (objective : Objective A) (accept : List A → Bool) :
    let fits := fun xs => Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧
      (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) ∧ accept xs
    match minimizeWithin compatible rows required limits objective accept with
    | none => ∀ xs, ¬ fits xs
    | some (xs,total) =>
      fits xs ∧ total = objective.score xs ∧ ∀ ys, fits ys → total ≤ objective.score ys := by
  have spec := explore_spec compatible required limits objective accept rows.length rows [] none rfl
  have eq : Candidate compatible required limits accept rows [] =
      (fun xs => Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧
      (∀ b ∈ limits, b.measure.score xs ≤ b.maximum) ∧ accept xs) := by
    funext xs
    simp [Candidate,allowed,Limit.accepts]
    grind
  rw [eq] at spec
  unfold minimizeWithin
  dsimp only
  cases h : explore compatible required limits objective accept rows.length rows [] none <;> rw [h] at spec
  · intro xs ok
    obtain ⟨_,bad,_⟩ := spec.cover xs ok
    contradiction
  · rename_i xs
    obtain impossible | ⟨ys,hit,ok⟩ := spec.source
    · contradiction
    cases hit
    refine ⟨ok,rfl,?_⟩
    intro ys good
    simpa [Below] using spec.cover ys good

/-- Minimize the objective while enforcing required counts, pairwise
compatibility and the final predicate. Keep the first assignment on ties. -/
def minimizeWith (rows : List (List A)) (required : List (CountRule A))
    (objective : Objective A) (accept : List A → Bool := fun _ => true) :
    Option (List A × Nat) :=
  minimizeWithin compatible rows required [] objective accept

theorem minimizeWith_spec (rows : List (List A)) (required : List (CountRule A))
    (objective : Objective A) (accept : List A → Bool) :
    let fits := fun xs => Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧ accept xs
    match minimizeWith compatible rows required objective accept with
    | none => ∀ xs, ¬ fits xs
    | some (xs,total) =>
      fits xs ∧ total = objective.score xs ∧ ∀ ys, fits ys → total ≤ objective.score ys := by
  have spec := minimizeWithin_spec compatible rows required [] objective accept
  unfold minimizeWith
  cases h : minimizeWithin compatible rows required [] objective accept <;>
    rw [h] at spec <;> simpa using spec

/-- Minimize per-unit count penalties while enforcing required counts, pairwise
compatibility and the final predicate. Keep the first assignment on ties. -/
def balanceCounts (rows : List (List A)) (required : List (CountRule A))
    (prefs : List (CountCost A)) (accept : List A → Bool := fun _ => true) :
    Option (List A × Nat) :=
  minimizeWith compatible rows required (.counts prefs) accept

theorem balanceCounts_spec (rows : List (List A)) (required : List (CountRule A))
    (prefs : List (CountCost A)) (accept : List A → Bool) :
    let fits := fun xs => Valid compatible rows xs ∧ (∀ r ∈ required, r.accepts xs) ∧ accept xs
    match balanceCounts compatible rows required prefs accept with
    | none => ∀ xs, ¬ fits xs
    | some (xs,total) =>
      fits xs ∧ total = countCost prefs xs ∧ ∀ ys, fits ys → total ≤ countCost prefs ys := by
  exact minimizeWith_spec compatible rows required (.counts prefs) accept

end Gamelib.Assignment
