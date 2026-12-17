namespace Gamelib.Capacity

private def earlier (a b : Nat × Nat) :=
  if a.2 < b.2 || (a.2 == b.2 && b.1 < a.1) then b else a

/-- Return the earliest (tick, value) with maximum value. Rows may be unsorted. -/
def earliestMax (start : Nat × Nat) (rows : List (Nat × Nat)) :=
  rows.foldl earlier start

theorem earliestMax_spec (start : Nat × Nat) (rows : List (Nat × Nat)) :
    let p := earliestMax start rows
    p ∈ start :: rows ∧ ∀ q ∈ start :: rows, q.2 ≤ p.2 ∧ (q.2 = p.2 → p.1 ≤ q.1) := by
  induction rows generalizing start with
  | nil => simp [earliestMax]
  | cons x xs ih =>
    have h := ih (earlier start x)
    change earliestMax (earlier start x) xs ∈ start :: x :: xs ∧ _
    have best := h.2 _ List.mem_cons_self
    simp only [earliestMax,List.foldl_cons,earlier,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,beq_iff_eq] at h best ⊢
    split <;> rename_i choose
    all_goals
      simp only [choose,↓reduceIte] at h best
      refine ⟨?_,?_⟩
      · have mem := h.1
        simp only [List.mem_cons] at mem ⊢
        grind
      · intro q mem
        rcases List.mem_cons.mp mem with rfl | mem
        · omega
        rcases List.mem_cons.mp mem with rfl | mem
        · omega
        exact h.2 _ (List.mem_cons_of_mem _ mem)

/-- The winning row records the score at its own tick. -/
theorem earliestMax_score (score : Nat → Nat) (start : Nat) (rows : List (Nat × Nat))
    (valid : ∀ row ∈ rows, score row.1 = row.2) :
    let p := earliestMax (start,score start) rows
    score p.1 = p.2 := by
  have mem := (earliestMax_spec (start,score start) rows).1
  rcases List.mem_cons.mp mem with eq | m
  · dsimp only
    rw [eq]
  · exact valid _ m

theorem earliestMax_bound (score : Nat → Nat) (start : Nat) (rows : List (Nat × Nat))
    (valid : ∀ row ∈ rows, score row.1 = row.2) (t : Nat) (mem : t ∈ start :: rows.map Prod.fst) :
    let u := (earliestMax (start,score start) rows).1
    score t ≤ score u ∧ (score t = score u → u ≤ t) := by
  have present : (t,score t) ∈ (start,score start) :: rows := by
    rcases List.mem_cons.mp mem with rfl | m
    · exact List.mem_cons_self
    obtain ⟨⟨u,v⟩,h,rfl⟩ := List.mem_map.mp m
    exact List.mem_cons_of_mem _ (by rw [valid _ h]; exact h)
  dsimp only
  rw [earliestMax_score score start rows valid]
  exact (earliestMax_spec _ _).2 _ present

/-- Score each listed tick and the starting tick, retaining the earliest maximum. -/
def earliestMaxBy (score : Nat → Nat) (start : Nat) (ticks : List Nat) :=
  earliestMax (start,score start) (ticks.map fun t => (t,score t))

theorem earliestMaxBy_spec (score : Nat → Nat) (start : Nat) (ticks : List Nat) :
    let p := earliestMaxBy score start ticks
    p.1 ∈ start :: ticks ∧ score p.1 = p.2 ∧
      ∀ t ∈ start :: ticks, score t ≤ score p.1 ∧ (score t = score p.1 → p.1 ≤ t) := by
  let rows := ticks.map fun t => (t,score t)
  have times : rows.map Prod.fst = ticks := by simp [rows,Function.comp_def]
  have valid : ∀ row ∈ rows, score row.1 = row.2 := by simp [rows]
  refine ⟨?_,earliestMax_score score start rows valid,fun t mem =>
    earliestMax_bound score start rows valid t (by rwa [times])⟩
  have mem := List.mem_map_of_mem (f := Prod.fst) (earliestMax_spec (start,score start) rows).1
  rw [List.map_cons,times] at mem
  exact mem

private def scanScores (score : Nat → Nat) (start : Nat) (ticks : List Nat) :=
  let initial := score start
  ticks.foldl (fun best t => earlier best (t,if t = start then initial else score t)) (start,initial)

@[csimp] private theorem earliestMaxBy_fast : @earliestMaxBy = @scanScores := by
  funext score start ticks
  unfold earliestMaxBy earliestMax scanScores
  rw [List.foldl_map]
  have same (t : Nat) : (if t = start then score start else score t) = score t := by
    split <;> simp_all
  simp only [same]

end Gamelib.Capacity
