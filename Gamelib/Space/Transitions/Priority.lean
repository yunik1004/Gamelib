import Gamelib.Space.Transitions
import Std.Data.HashSet

/-! Give explicit transition rows priority over a fallback table. -/

namespace Gamelib.Transitions

variable {S A : Type} [DecidableEq S] [DecidableEq A]

private def selectRows (fallback : Transitions S A) (seen : List (S × A)) :
    Transitions S A → Transitions S A
  | [] => fallback.filter fun e => !seen.contains (e.source,e.action)
  | e :: rest =>
    let key := (e.source,e.action)
    if key ∈ seen then selectRows fallback seen rest
    else e :: selectRows fallback (key :: seen) rest

/-- Keep the first preferred row for each source and action, then all fallback
rows for the remaining keys. Preserve declaration order within each table.
The single pass over the fallback compares keys only against preferred keys. -/
def prioritize (preferred fallback : Transitions S A) :=
  selectRows fallback [] preferred

-- The reversed output also records the keys already claimed by preferred rows.
private def claimed (acc : Transitions S A) (e : Edge S A) :=
  acc.any fun x => e.source == x.source && e.action == x.action

private def collect (fallback acc : Transitions S A) : Transitions S A → Transitions S A
  | [] => acc.reverseAux (fallback.filter fun e => !claimed acc e)
  | e :: rest => collect fallback (if claimed acc e then acc else e :: acc) rest

private theorem collect_eq (preferred fallback acc : Transitions S A) :
    collect fallback acc preferred =
      acc.reverse ++ selectRows fallback (acc.map fun e => (e.source,e.action)) preferred := by
  induction preferred generalizing acc with
  | nil => simp only [collect,selectRows,List.reverseAux_eq,List.contains_map,claimed]; rfl
  | cons e rest ih =>
    have key : claimed acc e ↔ (e.source,e.action) ∈ acc.map fun x => (x.source,x.action) := by
      simp [claimed,List.mem_map]
      grind
    simp only [collect,selectRows,key]
    split <;> simp [ih]

private def prioritizeTR (preferred fallback : Transitions S A) := collect fallback [] preferred

@[csimp] private theorem prioritize_eq : @prioritize = @prioritizeTR := by
  funext S A s a preferred fallback
  simp [prioritizeTR,collect_eq,prioritize]

section Indexed
variable [Hashable S] [Hashable A]

private def collectIndexed (fallback : Transitions S A) (seen : Std.HashSet (S × A))
    (acc : Transitions S A) : Transitions S A → Transitions S A
  | [] => acc.reverseAux (fallback.filter fun e => !seen.contains (e.source,e.action))
  | e :: rest =>
    let (found,next) := seen.containsThenInsert (e.source,e.action)
    collectIndexed fallback next (if found then acc else e :: acc) rest

private theorem collectIndexed_eq (preferred fallback acc : Transitions S A)
    (seen : Std.HashSet (S × A)) (keys : List (S × A)) (same : ∀ k, k ∈ seen ↔ k ∈ keys) :
    collectIndexed fallback seen acc preferred = acc.reverse ++ selectRows fallback keys preferred := by
  induction preferred generalizing seen keys acc with
  | nil =>
    have eq (k : S × A) : seen.contains k = keys.contains k := by
      apply Bool.eq_iff_iff.mpr
      simp [same]
    simp only [collectIndexed,List.reverseAux_eq,selectRows,eq]
  | cons e rest ih =>
    simp only [collectIndexed,Std.HashSet.containsThenInsert_fst,Std.HashSet.containsThenInsert_snd,
      Std.HashSet.contains_iff_mem,same,selectRows]
    split
    · apply ih
      simp only [Std.HashSet.mem_insert,same]
      grind
    · rw [ih _ _ ((e.source,e.action) :: keys) (by
        simp only [Std.HashSet.mem_insert,same,List.mem_cons]
        grind)]
      simp

/-- Index the preferred source and action pairs once. Preserve the first preferred
row for each pair and every unshadowed fallback row in declaration order. -/
def prioritizeIndexed (preferred fallback : Transitions S A) :=
  collectIndexed fallback ∅ [] preferred

@[simp] theorem prioritizeIndexed_eq (preferred fallback : Transitions S A) :
    prioritizeIndexed preferred fallback = prioritize preferred fallback := by
  simpa [prioritizeIndexed,prioritize] using
    collectIndexed_eq preferred fallback [] ∅ [] (by simp)

end Indexed

@[simp] theorem prioritize_nil (fallback : Transitions S A) : prioritize [] fallback = fallback := by
  simp [prioritize,selectRows]

private theorem step_selectRows (preferred fallback : Transitions S A)
    (seen : List (S × A)) (s : S) (a : A) :
    (selectRows fallback seen preferred).step s a =
      if (s,a) ∈ seen then none else (preferred.step s a).or (fallback.step s a) := by
  induction preferred generalizing seen with
  | nil =>
    rw [selectRows]
    split
    · rename_i mem
      apply (step_eq_none_iff ..).mpr
      rintro e he rfl rfl
      simpa [mem] using (List.mem_filter.mp he).2
    · rename_i miss
      simp only [step,List.find?_filter,List.find?_nil,Option.map_none,Option.none_or]
      congr 2
      funext x
      simp
      grind
  | cons e rest ih =>
    rw [selectRows]
    have cons (xs : Transitions S A) :
        step (e :: xs) s a = if (e.source,e.action) = (s,a) then some e.target else xs.step s a := by
      simp [step,List.find?_cons]
      grind
    rw [cons]
    split
    · rw [ih]
      grind
    · rw [cons,ih]
      grind

theorem step_prioritize (preferred fallback : Transitions S A) (s : S) (a : A) :
    (prioritize preferred fallback).step s a = (preferred.step s a).or (fallback.step s a) := by
  simp [prioritize,step_selectRows]

theorem prioritize_deterministic (preferred fallback : Transitions S A)
    (h : fallback.deterministic) : (prioritize preferred fallback).deterministic := by
  simp only [prioritize,deterministic,decide_eq_true_eq] at *
  apply decide_eq_true
  generalize ([] : List (S × A)) = seen
  induction preferred generalizing seen with
  | nil =>
    rw [selectRows]
    exact h.sublist (List.filter_sublist.map _)
  | cons e rest ih =>
    rw [selectRows]
    split
    · apply ih
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih _⟩
      have miss := step_selectRows rest fallback ((e.source,e.action) :: seen) e.source e.action
      rw [ite_eq_left (by simp),step_eq_none_iff] at miss
      simp only [List.mem_map]
      grind

private theorem filter_selectRows (preferred fallback : Transitions S A)
    (hidden seen combined : List (S × A))
    (keys : ∀ k, k ∈ combined ↔ k ∈ seen ∨ k ∈ hidden) :
    (selectRows fallback seen preferred).filter
      (fun e => !hidden.contains (e.source,e.action)) =
      selectRows fallback combined preferred := by
  induction preferred generalizing seen combined with
  | nil =>
    simp only [selectRows,List.filter_filter]
    congr 1
    funext e
    simp [keys,Bool.and_comm]
  | cons e rest ih =>
    rw [selectRows,selectRows]
    by_cases old : (e.source,e.action) ∈ seen
    · rw [ite_eq_left old,ite_eq_left ((keys _).mpr (.inl old))]
      exact ih _ _ keys
    rw [ite_eq_right old,List.filter_cons]
    by_cases hide : (e.source,e.action) ∈ hidden
    · rw [ite_eq_left ((keys _).mpr (.inr hide)),ite_eq_right (by simp [hide])]
      apply ih
      simp only [keys,List.mem_cons]
      grind
    · rw [ite_eq_left (by simp [hide]),ite_eq_right (by simp [keys,old,hide])]
      congr 1
      apply ih
      simp only [keys,List.mem_cons]
      grind

/-- Stack two preference tables by listing the higher priority rows first.
This preserves the complete output order, including unshadowed fallback rows. -/
theorem prioritize_append (high low fallback : Transitions S A) :
    prioritize (high ++ low) fallback = prioritize high (prioritize low fallback) := by
  unfold prioritize
  suffices ∀ seen, selectRows fallback seen (high ++ low) =
      selectRows (selectRows fallback [] low) seen high from this []
  intro seen
  induction high generalizing seen with
  | nil =>
    rw [List.nil_append,selectRows]
    exact (filter_selectRows low fallback seen [] seen (by simp)).symm
  | cons e rest ih =>
    rw [List.cons_append,selectRows,selectRows]
    split <;> simp only [ih]

end Gamelib.Transitions
