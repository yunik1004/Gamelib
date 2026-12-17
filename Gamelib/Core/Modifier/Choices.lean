import Gamelib.Core.Modifier.Basic

/-! Enumerate stage choices and find attainable stat extremes with their traces. -/

namespace Gamelib.Modifier
/-- Choose exactly one alternative at each stage. An empty modifier list preserves the stat. -/
structure Choice (Id : Type) where
  id : Id
  changes : List Modifier
  deriving Repr, DecidableEq

abbrev Stage (Id : Type) := List (Choice Id)

/-- A final stat and the choices that produced it. -/
structure Result (Id : Type) where
  value : Rat
  private history : List (Choice Id × Rat)
  deriving Repr, DecidableEq

variable {Id : Type}

/-- Each choice and the stat immediately after it, in application order. -/
def Result.trace (r : Result Id) := r.history.reverse

namespace Internal

def advance (r : Result Id) (c : Choice Id) : Result Id :=
  let v := run r.value c.changes
  ⟨v,(c,v) :: r.history⟩

def expand (rs : List (Result Id)) (s : Stage Id) :=
  s.flatMap fun c => rs.map fun r => advance r c

end Internal

open Internal

/-- Enumerate all paths for small tables. The number of paths is the product of stage sizes. -/
def outcomes (base : Rat) (stages : List (Stage Id)) :=
  stages.foldl expand [⟨base,[]⟩]

structure Bounds (Id : Type) where
  low : Result Id
  high : Result Id
  deriving Repr, DecidableEq

private def Bounds.includeResult (b : Bounds Id) (r : Result Id) : Bounds Id :=
  ⟨if r.value < b.low.value then r else b.low, if b.high.value < r.value then r else b.high⟩

def Internal.select : List (Result Id) → Option (Bounds Id)
  | [] => none
  | r :: rs => some (rs.foldl Bounds.includeResult ⟨r,r⟩)

private def search (b : Bounds Id) : List (Stage Id) → Option (Bounds Id)
  | [] => some b
  | s :: ss =>
    match select (expand [b.low,b.high] s) with
    | none => none
    | some next => search next ss

/-- Exact attainable extremes and their traces. A stage with no alternatives gives no result. -/
def bounds (base : Rat) (stages : List (Stage Id)) :=
  search ⟨⟨base,[]⟩,⟨base,[]⟩⟩ stages

/-- Both extremes are attainable. Values strictly between them may be unreachable. -/
def Bounds.Exact (b : Bounds Id) (rs : List (Result Id)) :=
  b.low ∈ rs ∧ b.high ∈ rs ∧ ∀ r ∈ rs, b.low.value ≤ r.value ∧ r.value ≤ b.high.value

private theorem singleton (r : Result Id) : (Bounds.mk r r).Exact [r] := by
  simp [Bounds.Exact]

private theorem extend {b : Bounds Id} {rs : List (Result Id)} (h : b.Exact rs) (x : Result Id) :
    (b.includeResult x).Exact (x :: rs) := by
  obtain ⟨low,high,all⟩ := h
  simp only [Bounds.Exact,Bounds.includeResult,List.mem_cons]
  split <;> split <;> grind

private theorem fold_exact (xs : List (Result Id)) (b : Bounds Id) (rs : List (Result Id))
    (h : b.Exact rs) : (xs.foldl Bounds.includeResult b).Exact (xs ++ rs) := by
  induction xs generalizing b rs with
  | nil => exact h
  | cons x xs ih =>
    have next := ih _ _ (extend h x)
    simp only [List.foldl_cons,Bounds.Exact,List.mem_append,List.mem_cons] at next ⊢
    grind

theorem Internal.select_spec (rs : List (Result Id)) :
    match select rs with
    | none => rs = []
    | some b => b.Exact rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    have h := fold_exact rs _ _ (singleton r)
    rw [select]
    simp only [Bounds.Exact,List.mem_append,List.mem_cons] at h ⊢
    grind

theorem Internal.mem_expand (rs : List (Result Id)) (s : Stage Id) (x : Result Id) :
    x ∈ expand rs s ↔ ∃ c ∈ s, ∃ r ∈ rs, advance r c = x := by
  simp [expand]

/-- One choice per stage, with every recorded intermediate value recomputed from its predecessor. -/
def ValidTrace (base : Rat) : List (Stage Id) → List (Choice Id × Rat) → Rat → Prop
  | [], [], final => final = base
  | s :: ss, (c,y) :: tail, final =>
    c ∈ s ∧ y = run base c.changes ∧ ValidTrace y ss tail final
  | _, _, _ => False

private theorem path (stages : List (Stage Id)) (rs : List (Result Id)) (out : Result Id)
    (m : out ∈ stages.foldl expand rs) :
    ∃ r ∈ rs, ∃ tail, out.trace = r.trace ++ tail ∧ ValidTrace r.value stages tail out.value := by
  induction stages generalizing rs with
  | nil => exact ⟨out,m,[],by simp,rfl⟩
  | cons s ss ih =>
    obtain ⟨x,mem,tail,eq,ok⟩ := ih (expand rs s) m
    obtain ⟨c,choice,r,prior,rfl⟩ := (mem_expand ..).mp mem
    refine ⟨r,prior,(c,run r.value c.changes) :: tail,?_,choice,rfl,ok⟩
    simpa [Result.trace,advance] using eq

theorem outcomes_trace {base : Rat} {stages : List (Stage Id)} {r : Result Id}
    (m : r ∈ outcomes base stages) : ValidTrace base stages r.trace r.value := by
  obtain ⟨x,h,tail,eq,ok⟩ := path stages [⟨base,[]⟩] r m
  obtain rfl := List.mem_singleton.mp h
  rw [eq]
  exact ok

private theorem expanded {b next : Bounds Id} {rs : List (Result Id)} {s : Stage Id}
    (h : b.Exact rs) (chosen : next.Exact (expand [b.low,b.high] s)) :
    next.Exact (expand rs s) := by
  have sub : ∀ r ∈ expand [b.low,b.high] s, r ∈ expand rs s := by
    intro r m
    obtain ⟨c,mc,y,my,rfl⟩ := (mem_expand ..).mp m
    refine (mem_expand ..).mpr ⟨c,mc,y,?_,rfl⟩
    simp at my
    rcases my with rfl | rfl
    · exact h.1
    exact h.2.1
  refine ⟨sub _ chosen.1,sub _ chosen.2.1,?_⟩
  intro x mem
  obtain ⟨c,m,r,mr,rfl⟩ := (mem_expand ..).mp mem
  have low := chosen.2.2 (advance b.low c) ((mem_expand ..).mpr ⟨c,m,b.low,by simp,rfl⟩)
  have high := chosen.2.2 (advance b.high c) ((mem_expand ..).mpr ⟨c,m,b.high,by simp,rfl⟩)
  have inside := run_between c.changes (h.2.2 r mr).1 (h.2.2 r mr).2
  simp only [advance] at low high ⊢
  rcases inside with ha | ha
  · exact ⟨Rat.le_trans low.1 ha.1,Rat.le_trans ha.2 high.2⟩
  exact ⟨Rat.le_trans high.1 ha.1,Rat.le_trans ha.2 low.2⟩

private theorem empty_paths (ss : List (Stage Id)) : ss.foldl expand [] = [] := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have empty : expand [] s = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp [mem_expand])
    rw [List.foldl_cons,empty,ih]

private theorem search_spec (ss : List (Stage Id)) (b : Bounds Id) (rs : List (Result Id))
    (h : b.Exact rs) :
    match search b ss with
    | none => ss.foldl expand rs = []
    | some out => out.Exact (ss.foldl expand rs) := by
  induction ss generalizing b rs with
  | nil => exact h
  | cons s ss ih =>
    rw [search,List.foldl_cons]
    have chosen := select_spec (expand [b.low,b.high] s)
    cases eq : select (expand [b.low,b.high] s) with
    | some next =>
      rw [eq] at chosen
      exact ih _ _ (expanded h chosen)
    | none =>
      rw [eq] at chosen
      have empty : s = [] := by
        cases s with
        | nil => rfl
        | cons c cs => simp [expand] at chosen
      subst s
      exact empty_paths ss

theorem bounds_spec (base : Rat) (stages : List (Stage Id)) :
    match bounds base stages with
    | none => outcomes base stages = []
    | some b => b.Exact (outcomes base stages) :=
  search_spec stages _ _ (singleton ⟨base,[]⟩)

private theorem expand_empty (rs : List (Result Id)) (s : Stage Id) :
    expand rs s = [] ↔ rs = [] ∨ s = [] := by
  cases rs with
  | nil => simp [List.eq_nil_iff_forall_not_mem,mem_expand]
  | cons r rs => cases s <;> simp [expand]

theorem outcomes_empty (base : Rat) (stages : List (Stage Id)) :
    outcomes base stages = [] ↔ [] ∈ stages := by
  suffices ∀ rs : List (Result Id), stages.foldl expand rs = [] ↔ rs = [] ∨ [] ∈ stages by
    simpa [outcomes] using this [⟨base,[]⟩]
  induction stages with
  | nil => simp
  | cons s ss ih =>
    intro rs
    rw [List.foldl_cons,ih,expand_empty,List.mem_cons]
    simp [or_assoc,eq_comm]

theorem bounds_none_iff (base : Rat) (stages : List (Stage Id)) :
    bounds base stages = none ↔ [] ∈ stages := by
  rw [← outcomes_empty base]
  have h := bounds_spec base stages
  cases eq : bounds base stages with
  | none => rw [eq] at h; exact iff_of_true rfl h
  | some b =>
    rw [eq] at h
    exact iff_of_false (by simp) (fun empty => by
      have m := h.1
      rw [empty] at m
      contradiction)

end Gamelib.Modifier
