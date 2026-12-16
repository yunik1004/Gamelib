import Gamelib.Verification.VariantPlan

namespace Gamelib.VariantPlan

/-- Price every visit, including the initial state, and each allowed transition. -/
structure Pricing (S A E V : Type) where
  visit : S → V → Nat := fun _ _ => 0
  change : S → A → Change S E → V → V → Nat := fun _ _ _ _ _ => 0
  finish : V → Bool := fun _ => true

structure Selection (V : Type) where
  first : V
  rest : List V
  cost : Nat
  deriving Repr, DecidableEq

variable {S A E V : Type} (p : VariantPlan S A E V) (game : System S A E)
  (price : Pricing S A E V)

def Selection.values (r : Selection V) := r.first :: r.rest

private def prepend (s : S) (a : A) (out : Change S E) (v : V) (tail : Selection V) :
    Selection V :=
  ⟨v,tail.values,price.visit s v + price.change s a out v tail.first + tail.cost⟩

/-- The choices cover the entire recording, meet the endpoint constraint and
carry exactly the sum of all visit and transition charges. -/
def Valid (s : S) : List A → Selection V → Prop
  | [], r => r.first ∈ p.available s ∧ price.finish r.first ∧
      r.rest = [] ∧ r.cost = price.visit s r.first
  | a :: rest, r => r.first ∈ p.available s ∧ ∃ out tail, game.step s a = some out ∧
      p.allows s a out r.first tail.first ∧ Valid out.state rest tail ∧
      r.rest = tail.values ∧
      r.cost = price.visit s r.first + price.change s a out r.first tail.first + tail.cost

private def extensions (s : S) (a : A) (out : Change S E) (tails : List (Selection V)) (v : V) :=
  (tails.filter fun t => p.allows s a out v t.first).map (prepend price s a out v)

private def rows (s : S) : List A → List (Selection V)
  | [] => ((p.available s).filter price.finish).map fun v => ⟨v,[],price.visit s v⟩
  | a :: rest =>
    match game.step s a with
    | none => []
    | some out =>
      let tails := rows out.state rest
      (p.available s).filterMap fun v => (p.extensions price s a out tails v).minOn? Selection.cost

private theorem best {xs : List (Selection V)} {x : Selection V} (mem : x ∈ xs) :
    ∃ r, xs.minOn? Selection.cost = some r ∧ r ∈ xs ∧ r.cost ≤ x.cost := by
  have someResult := List.isSome_minOn?_of_mem (f := Selection.cost) mem
  obtain ⟨r,h⟩ := Option.isSome_iff_exists.mp someResult
  have le := List.apply_get_minOn?_le_of_mem (f := Selection.cost) mem
  rw [Option.get_of_eq_some _ h] at le
  exact ⟨r,h,List.minOn?_mem h,le⟩

private theorem rows_spec (s : S) (path : List A) :
    (∀ r ∈ p.rows game price s path, p.Valid game price s path r) ∧
    ∀ r, p.Valid game price s path r →
      ∃ b ∈ p.rows game price s path, b.first = r.first ∧ b.cost ≤ r.cost := by
  induction path generalizing s with
  | nil =>
    constructor
    · intro r mem
      obtain ⟨v,h,rfl⟩ := List.mem_map.mp mem
      exact ⟨(List.mem_filter.mp h).1,(List.mem_filter.mp h).2,rfl,rfl⟩
    · rintro ⟨v,rest,cost⟩ h
      simp only [Valid] at h
      obtain ⟨ok,finish,rfl,rfl⟩ := h
      exact ⟨_,List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨ok,finish⟩,rfl⟩,rfl,Nat.le_refl _⟩
  | cons a rest ih =>
    cases step : game.step s a with
    | none => simp [rows,Valid,step]
    | some out =>
      rw [rows,step]
      dsimp only
      specialize ih out.state
      constructor
      · intro r mem
        obtain ⟨v,ok,hit⟩ := List.mem_filterMap.mp mem
        obtain ⟨tail,allowed,rfl⟩ := List.mem_map.mp (List.minOn?_mem hit)
        obtain ⟨m,edge⟩ := List.mem_filter.mp allowed
        exact ⟨ok,out,tail,step,edge,ih.1 _ m,rfl,rfl⟩
      · intro r valid
        obtain ⟨ok,_,tail,eq,edge,follow,_,cost⟩ := valid
        cases Option.some.inj (eq.symm.trans step)
        obtain ⟨b,mem,first,le⟩ := ih.2 tail follow
        have m : prepend price s a out r.first b ∈
            p.extensions price s a out (p.rows game price out.state rest) r.first :=
          List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨mem,by rw [first]; exact edge⟩,rfl⟩
        obtain ⟨chosen,hit,inside,cheap⟩ := best m
        refine ⟨chosen,List.mem_filterMap.mpr ⟨r.first,ok,hit⟩,?_,?_⟩
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp inside
          rfl
        · apply Nat.le_trans cheap
          simp only [prepend,first,cost]
          omega

/-- Keep one cheapest continuation per current variant. Catalog order breaks ties. -/
def minimize (path : List A) : Option (Selection V) :=
  (p.rows game price game.initial path).minOn? Selection.cost

theorem minimize_spec (path : List A) :
    match p.minimize game price path with
    | none => ∀ r, ¬ p.Valid game price game.initial path r
    | some b => p.Valid game price game.initial path b ∧
        ∀ r, p.Valid game price game.initial path r → b.cost ≤ r.cost := by
  have spec := p.rows_spec game price game.initial path
  unfold minimize
  cases h : (p.rows game price game.initial path).minOn? Selection.cost with
  | none =>
    intro r valid
    obtain ⟨_,mem,_⟩ := spec.2 r valid
    obtain ⟨_,eq,_⟩ := best mem
    simp [h] at eq
  | some b =>
    refine ⟨spec.1 b (List.minOn?_mem h),?_⟩
    intro r valid
    obtain ⟨_,mem,_,le⟩ := spec.2 r valid
    obtain ⟨_,eq,_,cheap⟩ := best mem
    cases Option.some.inj (eq.symm.trans h)
    exact Nat.le_trans cheap le

theorem exists_valid_iff (s : S) (path : List A) (first : V) :
    (∃ r, p.Valid game price s path r ∧ r.first = first) ↔
      first ∈ p.available s ∧ ∃ last, p.Follows game s first path last ∧ price.finish last := by
  induction path generalizing s first with
  | nil =>
    simp only [Follows,Valid]
    constructor
    · rintro ⟨r,⟨ok,finish,_⟩,rfl⟩
      exact ⟨ok,_,rfl,finish⟩
    · rintro ⟨ok,_,rfl,finish⟩
      exact ⟨⟨first,[],price.visit s first⟩,⟨ok,finish,rfl,rfl⟩,rfl⟩
  | cons a rest ih =>
    constructor
    · rintro ⟨r,valid,rfl⟩
      obtain ⟨ok,out,tail,step,edge,next,_⟩ := valid
      obtain ⟨mem,last,follow,finish⟩ := (ih out.state tail.first).mp ⟨tail,next,rfl⟩
      exact ⟨ok,last,⟨out,step,tail.first,mem,edge,follow⟩,finish⟩
    · rintro ⟨ok,last,follow,finish⟩
      obtain ⟨out,step,v,mem,edge,next⟩ := follow
      obtain ⟨tail,valid,rfl⟩ := (ih out.state v).mpr ⟨mem,last,next,finish⟩
      exact ⟨prepend price s a out first tail,⟨ok,out,tail,step,edge,valid,rfl,rfl⟩,rfl⟩

theorem minimize_isSome (path : List A) :
    (p.minimize game price path).isSome ↔
      ∃ last, p.Possible game path last ∧ price.finish last := by
  have spec := p.minimize_spec game price path
  cases h : p.minimize game price path with
  | none =>
    rw [h] at spec
    apply iff_of_false (by simp)
    rintro ⟨last,⟨first,ok,follow⟩,finish⟩
    obtain ⟨r,valid,_⟩ := (p.exists_valid_iff game price game.initial path first).mpr ⟨ok,last,follow,finish⟩
    exact spec r valid
  | some b =>
    rw [h] at spec
    obtain ⟨mem,last,follow,finish⟩ :=
      (p.exists_valid_iff game price game.initial path b.first).mp ⟨b,spec.1,rfl⟩
    exact iff_of_true rfl ⟨last,⟨b.first,mem,follow⟩,finish⟩

end Gamelib.VariantPlan
