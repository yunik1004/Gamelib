import Gamelib.Time.Capacity.Admission

namespace Gamelib.Capacity

/-- One selection with its total resource use and additive value. -/
structure Allocation (T : Type) where
  tasks : List T
  used : Nat
  score : Int
  deriving Repr, DecidableEq

variable {T : Type} (c : Capacity T) (value : T → Int)

def totalValue (tasks : List T) := (tasks.map value).sum

private def before (x y : Allocation T) :=
  x.used < y.used || (x.used == y.used && y.score ≤ x.score)

private theorem before_iff (x y : Allocation T) :
    before x y ↔ x.used < y.used ∨ (x.used = y.used ∧ y.score ≤ x.score) := by
  simp [before]

private def trim (above : Int → Bool) : List (Allocation T) → List (Allocation T)
  | [] => []
  | x :: xs =>
    if above x.score then x :: trim (x.score < ·) xs else trim above xs

private theorem trim_sublist (above : Int → Bool) (xs : List (Allocation T)) :
    (trim above xs).Sublist xs := by
  induction xs generalizing above with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [trim]
    split
    · exact (ih _).cons_cons x
    · exact (ih _).cons x

private theorem trim_order (above : Int → Bool)
    (mono : ∀ a b, above a → a < b → above b) {xs : List (Allocation T)}
    (sorted : xs.Pairwise (fun x y => before x y)) :
    (trim above xs).Pairwise (fun x y => x.used < y.used ∧ x.score < y.score) ∧
    ∀ x ∈ trim above xs, above x.score := by
  induction xs generalizing above with
  | nil => simp [trim]
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    rw [trim]
    split
    · rename_i yes
      obtain ⟨order,greater⟩ := ih (x.score < ·) (by simp; intros; omega) tail
      refine ⟨List.pairwise_cons.mpr ⟨?_,order⟩,?_⟩
      · intro y mem
        have le := (before_iff x y).mp (first y ((trim_sublist _ _).subset mem))
        have gt : x.score < y.score := of_decide_eq_true (greater y mem)
        omega
      · intro y mem
        rcases List.mem_cons.mp mem with rfl|mem
        · exact yes
        · exact mono _ _ yes (of_decide_eq_true (greater y mem))
    · exact ih above mono tail

private theorem trim_cover (above : Int → Bool) {xs : List (Allocation T)}
    (sorted : xs.Pairwise (fun x y => before x y)) {p : Allocation T}
    (mem : p ∈ xs) (passes : above p.score) :
    ∃ q ∈ trim above xs, q.used ≤ p.used ∧ p.score ≤ q.score := by
  induction xs generalizing above with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    rw [trim]
    split
    · rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨p,by simp,by omega,by omega⟩
      by_cases h : x.score < p.score
      · obtain ⟨q,m,ok⟩ := ih (x.score < ·) tail mem (decide_eq_true h)
        exact ⟨q,List.mem_cons_of_mem _ m,ok⟩
      · have le := (before_iff x p).mp (first p mem)
        exact ⟨x,by simp,by omega,by omega⟩
    · rcases List.mem_cons.mp mem with rfl|mem
      · contradiction
      · exact ih above tail mem passes

private def add (x : T) (p : Allocation T) : Allocation T :=
  ⟨x :: p.tasks,c.cost x + p.used,value x + p.score⟩

private def candidates (x : T) (ps : List (Allocation T)) :=
  ((ps.map (c.add value x)).filter (·.used ≤ c.limit)).merge ps before

private theorem candidates_order (x : T) {ps : List (Allocation T)}
    (h : ps.Pairwise (fun a b => a.used < b.used ∧ a.score < b.score)) :
    (c.candidates value x ps).Pairwise (fun a b => before a b) := by
  apply List.pairwise_merge
  · simp only [before_iff]; intros; omega
  · simp only [Bool.or_eq_true,before_iff]; intros; omega
  · apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact h.imp fun {a b} ab => (before_iff _ _).mpr (Or.inl (by simp [add,ab.1]))
  · exact h.imp fun {a b} ab => (before_iff _ _).mpr (Or.inl ab.1)

/-- Keep one choice for each increase in attainable value. On an exact tie
in score and cost, prefer the choice containing the earlier occurrence. -/
def frontier : List T → List (Allocation T)
  | [] => [⟨[],0,0⟩]
  | x :: xs => trim (fun _ => true) (c.candidates value x (frontier xs))

theorem frontier_order (tasks : List T) :
    (c.frontier value tasks).Pairwise (fun x y => x.used < y.used ∧ x.score < y.score) := by
  induction tasks with
  | nil => simp [frontier]
  | cons x xs ih => exact (trim_order (fun _ => true) (by simp) (c.candidates_order value x ih)).1

theorem frontier_valid {tasks : List T} {p : Allocation T} (h : p ∈ c.frontier value tasks) :
    p.tasks.Sublist tasks ∧ p.used = c.load p.tasks ∧ p.score = totalValue value p.tasks ∧
    p.used ≤ c.limit := by
  induction tasks generalizing p with
  | nil =>
    simp [frontier] at h
    subst p
    simp [load,totalValue]
  | cons x xs ih =>
    rw [frontier] at h
    have mem := (trim_sublist _ _).subset h
    rw [candidates,List.mem_merge] at mem
    rcases mem with added|old
    · obtain ⟨new,fit⟩ := List.mem_filter.mp added
      obtain ⟨q,m,rfl⟩ := List.mem_map.mp new
      obtain ⟨sub,cost,score,_⟩ := ih m
      refine ⟨sub.cons_cons x,?_,?_,of_decide_eq_true fit⟩
      · simp [add,cost,load]
      · simp [add,score,totalValue]
    · obtain ⟨sub,rest⟩ := ih old
      exact ⟨sub.cons x,rest⟩

/-- Every affordable sublist has a representative with at least its value
and no greater cost. This also covers budgets below the supplied limit. -/
theorem frontier_covers {tasks chosen : List T} (sub : chosen.Sublist tasks)
    (fit : c.load chosen ≤ c.limit) :
    ∃ p ∈ c.frontier value tasks, p.used ≤ c.load chosen ∧ totalValue value chosen ≤ p.score := by
  induction sub with
  | slnil => exact ⟨⟨[],0,0⟩,by simp [frontier],by simp [load,totalValue]⟩
  | @cons ys xs x _ ih =>
    obtain ⟨p,mem,cost,score⟩ := ih fit
    have inList : p ∈ c.candidates value x (c.frontier value xs) :=
      List.mem_merge.mpr (Or.inr mem)
    obtain ⟨q,m,lo,hi⟩ := trim_cover (fun _ => true)
      (c.candidates_order value x (c.frontier_order value xs)) inList rfl
    exact ⟨q,m,by omega,by omega⟩
  | @cons_cons ys xs x _ ih =>
    have costEq : c.load (x :: ys) = c.cost x + c.load ys := by simp [load]
    have scoreEq : totalValue value (x :: ys) = value x + totalValue value ys := by
      simp [totalValue]
    obtain ⟨p,mem,cost,score⟩ := ih (by omega)
    have inList : c.add value x p ∈ c.candidates value x (c.frontier value xs) := by
      apply List.mem_merge.mpr
      have fits : c.cost x + p.used ≤ c.limit := by omega
      exact Or.inl (List.mem_filter.mpr ⟨List.mem_map_of_mem mem,decide_eq_true fits⟩)
    obtain ⟨q,m,lo,hi⟩ := trim_cover (fun _ => true)
      (c.candidates_order value x (c.frontier_order value xs)) inList rfl
    simp only [add] at lo hi
    exact ⟨q,m,by omega,by omega⟩

/-- Reuse a frontier at a smaller budget without solving the selection again. -/
def Allocation.atMost (ps : List (Allocation T)) (budget : Nat) : Allocation T :=
  ((ps.filter (·.used ≤ budget)).getLast?).getD ⟨[],0,0⟩

def allocate (tasks : List T) := Allocation.atMost (c.frontier value tasks) c.limit

def Optimal (tasks : List T) (budget : Nat) (p : Allocation T) : Prop :=
  p.tasks.Sublist tasks ∧ p.used = c.load p.tasks ∧ p.score = totalValue value p.tasks ∧
  p.used ≤ budget ∧ ∀ other, other.Sublist tasks → c.load other ≤ budget →
    totalValue value other ≤ p.score ∧ (totalValue value other = p.score → p.used ≤ c.load other)

theorem frontier_optimal (tasks : List T) {budget : Nat} (le : budget ≤ c.limit) :
    c.Optimal value tasks budget (Allocation.atMost (c.frontier value tasks) budget) := by
  let ps := c.frontier value tasks
  let affordable := ps.filter (·.used ≤ budget)
  unfold Allocation.atMost
  cases last : affordable.getLast? with
  | none =>
    obtain ⟨p,mem,low,_⟩ := c.frontier_covers value (List.nil_sublist tasks) (by simp [load])
    have present : p ∈ affordable := List.mem_filter.mpr ⟨mem,by simp [load] at low; simp [low]⟩
    rw [List.getLast?_eq_none_iff.mp last] at present
    contradiction
  | some p =>
    obtain ⟨xs,eq⟩ := List.getLast?_eq_some_iff.mp last
    have present : p ∈ affordable := by simp [eq]
    obtain ⟨mem,fit⟩ := List.mem_filter.mp present
    obtain ⟨sub,cost,score,_⟩ := c.frontier_valid value mem
    refine ⟨sub,cost,score,of_decide_eq_true fit,?_⟩
    intro other included ok
    obtain ⟨q,m,lo,hi⟩ := c.frontier_covers value included (by omega)
    have found : q ∈ affordable := List.mem_filter.mpr ⟨m,decide_eq_true (by omega)⟩
    have order : affordable.Pairwise (fun x y => x.used < y.used ∧ x.score < y.score) :=
      (c.frontier_order value tasks).filter _
    rw [eq,List.pairwise_append] at order
    rw [eq,List.mem_append,List.mem_singleton] at found
    change totalValue value other ≤ p.score ∧ (totalValue value other = p.score → p.used ≤ _)
    rcases found with earlier|rfl
    · have := order.2.2 q earlier p (by simp)
      omega
    · omega

theorem allocate_optimal (tasks : List T) :
    c.Optimal value tasks c.limit (c.allocate value tasks) :=
  c.frontier_optimal value tasks (Nat.le_refl _)

private theorem perm_totals {xs ys : List T} (perm : xs.Perm ys) :
    c.load xs = c.load ys ∧ totalValue value xs = totalValue value ys := by
  induction perm with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => simp [load,totalValue] at *; omega
  | swap => simp [load,totalValue]; omega
  | trans _ _ ih jh => exact ⟨ih.1.trans jh.1,ih.2.trans jh.2⟩

/-- Compare with any affordable selection, even after reordering the inputs. -/
theorem allocate_compare {tasks reordered chosen : List T}
    (perm : reordered.Perm tasks) (sub : chosen.Sublist reordered) (fit : c.load chosen ≤ c.limit) :
    totalValue value chosen ≤ (c.allocate value tasks).score ∧
      (totalValue value chosen = (c.allocate value tasks).score →
        (c.allocate value tasks).used ≤ c.load chosen) := by
  obtain ⟨other,eq,inc⟩ := List.exists_perm_sublist sub perm
  obtain ⟨cost,score⟩ := c.perm_totals value eq
  rw [← cost,← score]
  exact (c.allocate_optimal value tasks).2.2.2.2 other inc (by omega)

theorem select_le_allocate (tasks : List T) (keys : List (T → T → Ordering)) :
    totalValue value (c.select tasks keys) ≤ (c.allocate value tasks).score :=
  (c.allocate_compare value (List.mergeSort_perm tasks (preferBy keys))
    (c.select_sublist tasks keys) (c.select_bound tasks keys)).1

end Gamelib.Capacity
