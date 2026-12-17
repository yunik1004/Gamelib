import Gamelib.Core.Grouping.Hashed
import Gamelib.Core.Modifier.Policy

/-! Keep attainable low and high values per policy state and bound all accepted outcomes. -/

namespace Gamelib.Modifier.Policy
open Gamelib.Modifier.Internal
variable {Id S : Type} (p : Policy S Id)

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
  rcases run_between c.changes le ge with ord | rev
  · exact ⟨_,_,low,high,ord⟩
  exact ⟨_,_,high,low,rev⟩

variable [DecidableEq S] [Hashable S]

private def groups (xs : Rows S Id) : Std.HashMap S (List (Result Id)) :=
  groupValuesByKey Prod.fst Prod.snd xs

private theorem groups_mem (xs : Rows S Id) (s : S) (r : Result Id) :
    r ∈ (groups xs)[s]?.getD [] ↔ (s,r) ∈ xs := by
  rw [← Std.HashMap.getD_eq_getD_getElem?,groups,groupValuesByKey_lookup]
  simp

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

end Gamelib.Modifier.Policy
