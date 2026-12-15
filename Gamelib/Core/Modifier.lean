import Std.Data.HashMap
import Gamelib.Core.Scale

namespace Gamelib

/-- An ordered change to a scalar stat. Only explicit rounding discards fractions. -/
inductive Modifier where
  | add (amount : Rat)
  | multiply (factor : Rat)
  | set (value : Rat)
  | atLeast (low : Rat)
  | atMost (high : Rat)
  | round (mode : Rounding)
  deriving Repr, DecidableEq

namespace Modifier

def apply : Modifier → Rat → Rat
  | .add a, x => x + a
  | .multiply a, x => x * a
  | .set a, _ => a
  | .atLeast a, x => max a x
  | .atMost a, x => min a x
  | .round .down, x => x.floor
  | .round .up, x => x.ceil

def run (base : Rat) : List Modifier → Rat
  | [] => base
  | m :: ms => run (m.apply base) ms

theorem run_append (x : Rat) (ms ns : List Modifier) :
    run x (ms ++ ns) = run (run x ms) ns := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih => exact ih _

private def Between (a b x : Rat) := (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

private theorem step (m : Modifier) {a b x : Rat} (lo : a ≤ x) (hi : x ≤ b) :
    Between (m.apply a) (m.apply b) (m.apply x) := by
  cases m with
  | add _ => exact Or.inl ⟨Rat.add_le_add_right.mpr lo,Rat.add_le_add_right.mpr hi⟩
  | multiply f =>
    rcases (Rat.le_total : 0 ≤ f ∨ f ≤ 0) with pos | neg
    · exact Or.inl ⟨Rat.mul_le_mul_of_nonneg_right lo pos,Rat.mul_le_mul_of_nonneg_right hi pos⟩
    have rev {y z : Rat} (le : y ≤ z) : z * f ≤ y * f := by
      apply Rat.neg_le_neg_iff.mp
      rw [← Rat.mul_neg,← Rat.mul_neg]
      exact Rat.mul_le_mul_of_nonneg_right le (by grind)
    exact Or.inr ⟨rev hi,rev lo⟩
  | set _ => exact Or.inl ⟨Rat.le_refl,Rat.le_refl⟩
  | atLeast _ => left; simp only [apply]; grind
  | atMost _ => left; simp only [apply]; grind
  | round mode =>
    cases mode with
    | down =>
      exact Or.inl ⟨Rat.intCast_le_intCast.mpr (Rat.floor_monotone lo),
        Rat.intCast_le_intCast.mpr (Rat.floor_monotone hi)⟩
    | up =>
      have mono {y z : Rat} (le : y ≤ z) : y.ceil ≤ z.ceil :=
        Rat.ceil_le_iff.mpr (Rat.le_trans le Rat.le_ceil)
      exact Or.inl ⟨Rat.intCast_le_intCast.mpr (mono lo),Rat.intCast_le_intCast.mpr (mono hi)⟩

private theorem between (ms : List Modifier) {a b x : Rat} (h : Between a b x) :
    Between (run a ms) (run b ms) (run x ms) := by
  induction ms generalizing a b x with
  | nil => exact h
  | cons m ms ih =>
    apply ih
    rcases h with h | h
    · exact step m h.1 h.2
    exact (step m h.1 h.2).symm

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

private def advance (r : Result Id) (c : Choice Id) : Result Id :=
  let v := run r.value c.changes
  ⟨v,(c,v) :: r.history⟩

private def expand (rs : List (Result Id)) (s : Stage Id) :=
  s.flatMap fun c => rs.map fun r => advance r c

/-- Enumerate all paths for small tables. The number of paths is the product of stage sizes. -/
def outcomes (base : Rat) (stages : List (Stage Id)) :=
  stages.foldl expand [⟨base,[]⟩]

structure Bounds (Id : Type) where
  low : Result Id
  high : Result Id
  deriving Repr, DecidableEq

private def Bounds.includeResult (b : Bounds Id) (r : Result Id) : Bounds Id :=
  ⟨if r.value < b.low.value then r else b.low, if b.high.value < r.value then r else b.high⟩

private def select : List (Result Id) → Option (Bounds Id)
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

private theorem select_spec (rs : List (Result Id)) :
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

private theorem mem_expand (rs : List (Result Id)) (s : Stage Id) (x : Result Id) :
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
  have inside := between c.changes (Or.inl (h.2.2 r mr))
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

/-- A choice may change the state available to later stages or reject the path.
The final predicate can require, for example, that a budget is spent exactly. -/
structure Policy (S Id : Type) where
  initial : S
  next : S → Choice Id → Option S
  accept : S → Bool := fun _ => true

namespace Policy
variable {S : Type} (p : Policy S Id)

/-- Replay the choices to recover the final state before checking acceptance. -/
def finish? (r : Result Id) : Option S :=
  (r.trace.map Prod.fst).foldlM p.next p.initial

def permits (r : Result Id) := (p.finish? r).any p.accept

private theorem finish_advance (r : Result Id) (c : Choice Id) :
    p.finish? (advance r c) = (p.finish? r).bind (fun s => p.next s c) := by
  simp [finish?,Result.trace,advance,List.foldlM_append]

private abbrev Rows (S Id : Type) := List (S × Result Id)

-- Every represented state keeps attainable endpoints enclosing every discarded value.
private def Covers (xs : Rows S Id) (P : S → Result Id → Prop) :=
  (∀ s r, (s,r) ∈ xs → P s r) ∧
  ∀ s r, P s r → ∃ l h, (s,l) ∈ xs ∧ (s,h) ∈ xs ∧ l.value ≤ r.value ∧ r.value ≤ h.value

private def Reach (rs : List (Result Id)) (s : S) (r : Result Id) :=
  r ∈ rs ∧ p.finish? r = some s

private def branch (xs : Rows S Id) (stage : Stage Id) : Rows S Id :=
  xs.flatMap fun (s,r) => stage.filterMap fun c =>
    (p.next s c).map fun t => (t,advance r c)

private theorem mem_branch (xs : Rows S Id) (stage : Stage Id) (t : S) (y : Result Id) :
    (t,y) ∈ p.branch xs stage ↔
      ∃ s r, (s,r) ∈ xs ∧ ∃ c ∈ stage, p.next s c = some t ∧ advance r c = y := by
  simp [branch,Option.map_eq_some_iff]
  grind

private theorem branch_covers {xs : Rows S Id} {rs : List (Result Id)} (stage : Stage Id)
    (h : Covers xs (p.Reach rs)) : Covers (p.branch xs stage) (p.Reach (expand rs stage)) := by
  constructor
  · intro t y m
    obtain ⟨s,r,mem,c,mc,step,rfl⟩ := (p.mem_branch ..).mp m
    obtain ⟨prior,eq⟩ := h.1 s r mem
    exact ⟨(mem_expand ..).mpr ⟨c,mc,r,prior,rfl⟩,by rw [finish_advance,eq]; exact step⟩
  rintro t y ⟨m,eq⟩
  obtain ⟨c,mc,r,prior,rfl⟩ := (mem_expand ..).mp m
  rw [finish_advance] at eq
  obtain ⟨s,prev,step⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨l,u,ml,mu,le,ge⟩ := h.2 s r ⟨prior,prev⟩
  have low := (p.mem_branch xs stage t (advance l c)).mpr ⟨s,l,ml,c,mc,step,rfl⟩
  have high := (p.mem_branch xs stage t (advance u c)).mpr ⟨s,u,mu,c,mc,step,rfl⟩
  rcases between c.changes (Or.inl ⟨le,ge⟩) with ord | rev
  · exact ⟨_,_,low,high,ord⟩
  exact ⟨_,_,high,low,rev⟩

variable [DecidableEq S] [Hashable S]

private def groups (xs : Rows S Id) : Std.HashMap S (List (Result Id)) :=
  xs.foldr (fun x m => m.alter x.1 (fun old => some (x.2 :: old.getD []))) ∅

private theorem groups_mem (xs : Rows S Id) (s : S) (r : Result Id) :
    r ∈ (groups xs)[s]?.getD [] ↔ (s,r) ∈ xs := by
  induction xs with
  | nil => simp [groups]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    unfold groups at *
    by_cases same : a = s <;>
      simp [Std.HashMap.getElem?_alter,same,ih] <;> grind

private def keep (xs : Rows S Id) : Rows S Id :=
  (groups xs).toList.flatMap fun (s,rs) =>
    match select rs with
    | none => []
    | some b => if b.low.value = b.high.value then [(s,b.low)] else [(s,b.low),(s,b.high)]

private theorem keep_covers (xs : Rows S Id) : Covers (keep xs) (fun s r => (s,r) ∈ xs) := by
  constructor
  · intro s r m
    obtain ⟨⟨t,rs⟩,entry,mem⟩ := List.mem_flatMap.mp m
    have eq := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp entry
    have spec := select_spec rs
    cases h : select rs with
    | none => simp [h] at mem
    | some b =>
      rw [h] at spec
      have either : (s,r) = (t,b.low) ∨ (s,r) = (t,b.high) := by
        by_cases eqv : b.low.value = b.high.value <;> simp [h,eqv] at mem <;> grind
      rcases either with e | e <;> cases e
      · exact (groups_mem ..).mp (by rw [eq]; exact spec.1)
      exact (groups_mem ..).mp (by rw [eq]; exact spec.2.1)
  intro s r m
  have mem := (groups_mem xs s r).mpr m
  cases eq : (groups xs)[s]? with
  | none => simp [eq] at mem
  | some rs =>
    have entry := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr eq
    have inside : r ∈ rs := by simpa [eq] using mem
    have spec := select_spec rs
    cases h : select rs with
    | none =>
      rw [h] at spec
      change rs = [] at spec
      simp [spec] at inside
    | some b =>
      rw [h] at spec
      obtain ⟨lo,hi⟩ := spec.2.2 r inside
      by_cases same : b.low.value = b.high.value
      · have low : (s,b.low) ∈ keep xs := List.mem_flatMap.mpr ⟨_,entry,by simp [h,same]⟩
        exact ⟨_,_,low,low,lo,by rw [same]; exact hi⟩
      exact ⟨b.low,b.high,List.mem_flatMap.mpr ⟨_,entry,by simp [h,same]⟩,
        List.mem_flatMap.mpr ⟨_,entry,by simp [h,same]⟩,lo,hi⟩

private theorem prune {xs : Rows S Id} {P : S → Result Id → Prop}
    (h : Covers xs P) : Covers (keep xs) P := by
  have kept := keep_covers xs
  refine ⟨fun s r m => h.1 _ _ (kept.1 s r m),?_⟩
  intro s r m
  obtain ⟨a,b,ma,mb,lo,hi⟩ := h.2 s r m
  obtain ⟨l,_,ml,_,ll,_⟩ := kept.2 _ _ ma
  obtain ⟨_,u,_,mu,_,uu⟩ := kept.2 _ _ mb
  exact ⟨l,u,ml,mu,Rat.le_trans ll lo,Rat.le_trans hi uu⟩

private def evaluate (xs : Rows S Id) (ss : List (Stage Id)) :=
  ss.foldl (fun prev stage => keep (p.branch prev stage)) xs

private theorem evaluate_covers (ss : List (Stage Id)) (xs : Rows S Id)
    (rs : List (Result Id)) (h : Covers xs (p.Reach rs)) :
    Covers (p.evaluate xs ss) (p.Reach (ss.foldl expand rs)) := by
  induction ss generalizing xs rs with
  | nil => exact h
  | cons stage ss ih => exact ih _ _ (prune (p.branch_covers stage h))

/-- Retain attainable low and high witnesses for each accepted final state.
A state with only one attainable value needs one witness. -/
def endpoints (base : Rat) (stages : List (Stage Id)) : List (S × Result Id) :=
  (p.evaluate [(p.initial,⟨base,[]⟩)] stages).filter (fun x => p.accept x.1)

/-- Exact extrema among permitted paths. Tied values can have more than one witness. -/
def bounds (base : Rat) (stages : List (Stage Id)) :=
  select ((p.endpoints base stages).map Prod.snd)

/-- Exhaustive reference for small tables. Rejected prefixes and final states are excluded. -/
def outcomes (base : Rat) (stages : List (Stage Id)) :=
  (Modifier.outcomes base stages).filter p.permits

theorem endpoints_spec (base : Rat) (stages : List (Stage Id)) :
    (∀ s r, (s,r) ∈ p.endpoints base stages →
      r ∈ p.outcomes base stages ∧ p.finish? r = some s) ∧
    ∀ r ∈ p.outcomes base stages, ∃ s l h, p.finish? r = some s ∧
      (s,l) ∈ p.endpoints base stages ∧ (s,h) ∈ p.endpoints base stages ∧
      l.value ≤ r.value ∧ r.value ≤ h.value := by
  let init : Result Id := ⟨base,[]⟩
  let xs := p.evaluate [(p.initial,init)] stages
  have start : Covers [(p.initial,init)] (p.Reach [init]) := by
    constructor
    · intro s r m
      simp at m
      obtain ⟨rfl,rfl⟩ := m
      exact ⟨by simp,rfl⟩
    · rintro s r ⟨m,eq⟩
      obtain rfl := List.mem_singleton.mp m
      change some p.initial = some s at eq
      cases eq
      exact ⟨init,init,by simp,by simp,Rat.le_refl,Rat.le_refl⟩
  have cov : Covers xs (p.Reach (Modifier.outcomes base stages)) :=
    p.evaluate_covers stages _ _ start
  constructor
  · intro s r m
    obtain ⟨mr,ok⟩ := List.mem_filter.mp m
    obtain ⟨mem,eq⟩ := cov.1 s r mr
    exact ⟨List.mem_filter.mpr ⟨mem,by simp [permits,eq,ok]⟩,eq⟩
  intro r m
  obtain ⟨mem,ok⟩ := List.mem_filter.mp m
  have existsState : ∃ s, p.finish? r = some s ∧ p.accept s := by
    cases eq : p.finish? r <;> simp [permits,eq] at ok ⊢
    exact ok
  obtain ⟨s,eq,accept⟩ := existsState
  obtain ⟨l,u,ml,mu,le,ge⟩ := cov.2 s r ⟨mem,eq⟩
  exact ⟨s,l,u,eq,List.mem_filter.mpr ⟨ml,accept⟩,List.mem_filter.mpr ⟨mu,accept⟩,le,ge⟩

theorem bounds_spec (base : Rat) (stages : List (Stage Id)) :
    match p.bounds base stages with
    | none => p.outcomes base stages = []
    | some b => b.Exact (p.outcomes base stages) := by
  let xs := (p.endpoints base stages).map Prod.snd
  obtain ⟨sound,complete⟩ := p.endpoints_spec base stages
  have sub : ∀ r ∈ xs, r ∈ p.outcomes base stages := by
    intro r m
    obtain ⟨⟨s,y⟩,mem,rfl⟩ := List.mem_map.mp m
    exact (sound s y mem).1
  have cover : ∀ r ∈ p.outcomes base stages, ∃ l h, l ∈ xs ∧
      h ∈ xs ∧ l.value ≤ r.value ∧ r.value ≤ h.value := by
    intro r m
    obtain ⟨s,l,u,_,ml,mu,le,ge⟩ := complete r m
    exact ⟨l,u,List.mem_map_of_mem ml,List.mem_map_of_mem mu,le,ge⟩
  have spec := select_spec xs
  change match select xs with
    | none => p.outcomes base stages = []
    | some b => b.Exact (p.outcomes base stages)
  cases eq : select xs with
  | none =>
    rw [eq] at spec
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r m
    obtain ⟨l,_,ml,_⟩ := cover r m
    change xs = [] at spec
    simp [spec] at ml
  | some b =>
    rw [eq] at spec
    refine ⟨sub _ spec.1,sub _ spec.2.1,?_⟩
    intro r m
    obtain ⟨l,u,ml,mu,le,ge⟩ := cover r m
    exact ⟨Rat.le_trans (spec.2.2 l ml).1 le,Rat.le_trans ge (spec.2.2 u mu).2⟩

theorem bounds_none_iff (base : Rat) (stages : List (Stage Id)) :
    p.bounds base stages = none ↔ p.outcomes base stages = [] := by
  have h := p.bounds_spec base stages
  cases eq : p.bounds base stages with
  | none => rw [eq] at h; exact iff_of_true rfl h
  | some b =>
    rw [eq] at h
    exact iff_of_false (by simp) (fun empty => by
      have m := h.1
      rw [empty] at m
      contradiction)

/-- Spend a shared budget across stages. Unspent units are allowed. -/
def budget (cap : Nat) (cost : Choice Id → Nat) : Policy Nat Id where
  initial := cap
  next left c := if cost c ≤ left then some (left - cost c) else none

private theorem spend (cost : Choice Id → Nat) (cs : List (Choice Id)) (n : Nat) :
    cs.foldlM (budget n cost).next n =
      if (cs.map cost).sum ≤ n then some (n - (cs.map cost).sum) else none := by
  induction cs generalizing n with
  | nil => simp [budget]
  | cons c cs ih =>
    rw [List.foldlM_cons,List.map_cons,List.sum_cons]
    by_cases h : cost c ≤ n
    · simp only [budget,h,↓reduceIte,Option.bind_eq_bind,Option.bind_some] at ih ⊢
      rw [ih]
      split <;> split <;> first | rfl | congr 1 <;> omega
    simp [budget,h,show ¬cost c + (cs.map cost).sum ≤ n by omega]

theorem budget_permits (cap : Nat) (cost : Choice Id → Nat) (r : Result Id) :
    (budget cap cost).permits r ↔ (r.trace.map fun x => cost x.1).sum ≤ cap := by
  unfold permits finish?
  rw [show (budget cap cost).initial = cap from rfl,spend,List.map_map]
  simp only [Function.comp_def]
  split <;> simp_all [budget]

end Policy

end Modifier

private def Tuning.checkBounds {Id : Type} (p : Tuning) (b : Option (Modifier.Bounds Id)) : Bool :=
  p.valid && match b with
  | none => false
  | some r => p.minimum ≤ r.low.value && r.high.value ≤ p.maximum

private theorem Tuning.checkBounds_iff {Id : Type} (p : Tuning) (b : Option (Modifier.Bounds Id))
    (rs : List (Modifier.Result Id))
    (spec : match b with | none => rs = [] | some pair => pair.Exact rs) :
    p.checkBounds b ↔ p.valid ∧ rs ≠ [] ∧
      ∀ r ∈ rs, p.minimum ≤ r.value ∧ r.value ≤ p.maximum := by
  cases b with
  | none =>
    change rs = [] at spec
    simp [checkBounds,spec]
  | some pair =>
    have nonempty : rs ≠ [] := fun eq => by
      have m := spec.1
      rw [eq] at m
      contradiction
    simp only [checkBounds,Bool.and_eq_true,decide_eq_true_eq]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨lo,hi⟩
      refine ⟨nonempty,?_⟩
      intro r m
      obtain ⟨a,c⟩ := spec.2.2 r m
      exact ⟨Rat.le_trans lo a,Rat.le_trans c hi⟩
    exact fun all => ⟨(all.2 _ spec.1).1,(all.2 _ spec.2.1).2⟩

/-- Require a valid base, a choice at every stage and all final values inside the tuning range. -/
def Tuning.validWith {Id : Type} (p : Tuning) (stages : List (Modifier.Stage Id)) : Bool :=
  p.checkBounds (Modifier.bounds p.initial stages)

theorem Tuning.validWith_iff {Id : Type} (p : Tuning) (stages : List (Modifier.Stage Id)) :
    p.validWith stages ↔ p.valid ∧ [] ∉ stages ∧
      ∀ r ∈ Modifier.outcomes p.initial stages, p.minimum ≤ r.value ∧ r.value ≤ p.maximum := by
  rw [validWith,checkBounds_iff _ _ _ (Modifier.bounds_spec ..),ne_eq,Modifier.outcomes_empty]

/-- Require a valid base, at least one permitted path and all permitted final values in range. -/
def Tuning.validUnder {S Id : Type} [DecidableEq S] [Hashable S] (p : Tuning)
    (policy : Modifier.Policy S Id) (stages : List (Modifier.Stage Id)) : Bool :=
  p.checkBounds (policy.bounds p.initial stages)

theorem Tuning.validUnder_iff {S Id : Type} [DecidableEq S] [Hashable S] (p : Tuning)
    (policy : Modifier.Policy S Id) (stages : List (Modifier.Stage Id)) :
    p.validUnder policy stages ↔ p.valid ∧ policy.outcomes p.initial stages ≠ [] ∧
      ∀ r ∈ policy.outcomes p.initial stages, p.minimum ≤ r.value ∧ r.value ≤ p.maximum :=
  p.checkBounds_iff _ _ (policy.bounds_spec ..)

end Gamelib
