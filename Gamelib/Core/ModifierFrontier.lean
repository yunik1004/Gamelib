import Gamelib.Core.Modifier.Endpoints
import Gamelib.Core.Pareto
import Gamelib.Core.Frontier

namespace Gamelib.Modifier

variable {S Id : Type}

/-- Apply an additional stat's changes along the choices recorded by a result. -/
def Result.stat (r : Result Id) (base : Rat) (changes : Choice Id → List Modifier) :=
  runGroups base (fun entry => changes entry.1) r.trace

/-- Select the preferred direction for the primary stat. -/
inductive Objective where
  | maximize
  | minimize
  deriving Repr, DecidableEq

def Objective.prefers : Objective → Rat → Rat → Bool
  | .maximize, x, y => y ≤ x
  | .minimize, x, y => x ≤ y

namespace Policy

/-- Allow every choice and every final state. -/
def unrestricted : Policy Unit Id where
  initial := ()
  next _ _ := some ()

variable (p : Policy S Id)

/-- Carry an additional stat through the same choices as the primary stat. -/
def track (base : Rat) (changes : Choice Id → List Modifier) : Policy (S × Rat) Id where
  initial := (p.initial,base)
  next current c := (p.next current.1 c).map fun s =>
    (s,run current.2 (changes c))
  accept current := p.accept current.1

theorem finish_track (base : Rat) (changes : Choice Id → List Modifier) (r : Result Id) :
    (p.track base changes).finish? r = (p.finish? r).map (fun s => (s,r.stat base changes)) := by
  suffices ∀ (cs : List (Choice Id)) (s : S) (v : Rat),
      cs.foldlM (p.track base changes).next (s,v) =
        (cs.foldlM p.next s).map (fun t => (t,cs.foldl (fun x c => run x (changes c)) v)) from
    by simpa only [finish?,track,Result.stat,runGroups,List.foldl_map] using
      this (r.trace.map Prod.fst) p.initial base
  intro cs
  induction cs with
  | nil => intros; rfl
  | cons c cs ih =>
    intro s v
    cases eq : p.next s c with
    | none => simp [track,eq]
    | some t => simpa [track,eq] using ih t (run v (changes c))

theorem track_permits (base : Rat) (changes : Choice Id → List Modifier) (r : Result Id) :
    (p.track base changes).permits r = p.permits r := by
  unfold permits
  rw [finish_track]
  cases p.finish? r <;> rfl

theorem track_outcomes (x v : Rat) (changes : Choice Id → List Modifier)
    (stages : List (Stage Id)) :
    (p.track v changes).outcomes x stages = p.outcomes x stages := by
  unfold outcomes
  exact List.filter_congr fun r _ => p.track_permits v changes r

variable (goal : Objective) (better : S → S → Bool)

/-- Weak dominance requires agreement on the primary stat and the state comparison. -/
def dominates (a b : S × Result Id) :=
  goal.prefers a.2.value b.2.value && better a.1 b.1

private theorem dominates_refl (refl : ∀ s, better s s) (x : S × Result Id) :
    dominates goal better x x := by
  cases goal <;> simp [dominates,Objective.prefers,refl]

private theorem dominates_trans
    (trans : ∀ {s t u}, better s t → better t u → better s u)
    {x y z : S × Result Id} (a : dominates goal better x y)
    (b : dominates goal better y z) : dominates goal better x z := by
  simp only [dominates,Bool.and_eq_true] at *
  refine ⟨?_,trans a.2 b.2⟩
  cases goal <;> simp only [Objective.prefers,decide_eq_true_eq] at * <;> grind

variable [DecidableEq S] [Hashable S]

/-- Compare final states only after every stage has run. Equivalent outcomes share a witness. -/
def frontier (base : Rat) (stages : List (Stage Id)) :=
  Pareto.frontier (dominates goal better) (p.endpoints base stages)

theorem frontier_sound (base : Rat) (stages : List (Stage Id)) {s : S} {r : Result Id}
    (m : (s,r) ∈ p.frontier goal better base stages) :
    r ∈ p.outcomes base stages ∧ p.finish? r = some s :=
  (p.endpoints_spec base stages).1 s r (Pareto.subset _ _ m)

theorem frontier_pairwise (base : Rat) (stages : List (Stage Id)) :
    (p.frontier goal better base stages).Pairwise
      (fun x y => ¬dominates goal better x y ∧ ¬dominates goal better y x) :=
  Pareto.pairwise _ _

/-- Every permitted path has a representative at least as good on all criteria. -/
theorem frontier_covers (refl : ∀ s, better s s)
    (trans : ∀ {s t u}, better s t → better t u → better s u)
    (base : Rat) (stages : List (Stage Id)) {s : S} {r : Result Id}
    (m : r ∈ p.outcomes base stages) (eq : p.finish? r = some s) :
    ∃ y ∈ p.frontier goal better base stages, dominates goal better y (s,r) := by
  obtain ⟨t,l,u,state,ml,mu,lo,hi⟩ := (p.endpoints_spec base stages).2 r m
  rw [eq] at state
  cases state
  have rep : ∃ x ∈ p.endpoints base stages, dominates goal better x (s,r) := by
    cases goal with
    | maximize => exact ⟨_,mu,by simp [dominates,Objective.prefers,hi,refl]⟩
    | minimize => exact ⟨_,ml,by simp [dominates,Objective.prefers,lo,refl]⟩
  obtain ⟨x,mx,le⟩ := rep
  obtain ⟨y,my,h⟩ := Pareto.covers (dominates goal better) (dominates_refl goal better refl)
    (dominates_trans goal better trans) _ x mx
  exact ⟨y,my,dominates_trans goal better trans h le⟩

/-- No permitted path strictly improves on a returned witness. -/
theorem frontier_optimal (refl : ∀ s, better s s)
    (trans : ∀ {s t u}, better s t → better t u → better s u)
    (base : Rat) (stages : List (Stage Id)) {s : S} {r : Result Id} {x : S × Result Id}
    (selected : x ∈ p.frontier goal better base stages)
    (m : r ∈ p.outcomes base stages) (eq : p.finish? r = some s)
    (le : dominates goal better (s,r) x) : dominates goal better x (s,r) := by
  obtain ⟨y,my,h⟩ := p.frontier_covers goal better refl trans base stages m eq
  have same := Pareto.eq_of_pairwise _ (p.frontier_pairwise goal better base stages)
    my selected (dominates_trans goal better trans h le)
  exact same ▸ h

variable (other : Objective) (base initial : Rat) (changes : Choice Id → List Modifier)
  (stages : List (Stage Id))

private def compareStat (a b : S × Rat) := other.prefers a.2 b.2

/-- Each pair contains the secondary stat and a primary result with the shared choice trace. -/
def tradeoffs :=
  ((p.track initial changes).frontier goal (compareStat other) base stages).map
    (fun x => (x.1.2,x.2))

private def cost : Objective → Rat → Rat
  | .maximize, x => -x
  | .minimize, x => x

private def indexedTradeoffs :=
  (Pareto.frontierRat (fun x => cost goal x.2.value) (fun x => cost other x.1.2)
    ((p.track initial changes).endpoints base stages)).map (fun x => (x.1.2,x.2))

@[csimp] private theorem tradeoffs_fast : @tradeoffs = @indexedTradeoffs := by
  funext S Id p goal dec hash other base initial changes stages
  unfold tradeoffs frontier indexedTradeoffs
  rw [Pareto.frontierRat_eq]
  have eq (o : Objective) (x y : Rat) :
      o.prefers x y = decide (cost o x ≤ cost o y) := by
    cases o with
    | minimize => rfl
    | maximize => simp [cost,Objective.prefers,Rat.neg_le_neg_iff]
  congr 1
  apply Pareto.frontier_congr
  intro a _ b _
  unfold dominates compareStat
  rw [eq,eq]

theorem tradeoffs_sound {y : Rat} {r : Result Id}
    (m : (y,r) ∈ p.tradeoffs goal other base initial changes stages) :
    r ∈ p.outcomes base stages ∧ y = r.stat initial changes := by
  obtain ⟨⟨⟨s,v⟩,x⟩,mem,eq⟩ := List.mem_map.mp m
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  obtain ⟨valid,finish⟩ := (p.track initial changes).frontier_sound goal
    (compareStat other) base stages mem
  rw [track_outcomes] at valid
  rw [finish_track] at finish
  cases h : p.finish? x <;> simp [h] at finish
  exact ⟨valid,finish.2.symm⟩

theorem tradeoffs_pairwise :
    (p.tradeoffs goal other base initial changes stages).Pairwise fun a b =>
      ¬(goal.prefers a.2.value b.2.value ∧ other.prefers a.1 b.1) ∧
      ¬(goal.prefers b.2.value a.2.value ∧ other.prefers b.1 a.1) := by
  rw [tradeoffs,List.pairwise_map]
  exact ((p.track initial changes).frontier_pairwise goal (compareStat other) base stages).imp
    (by simp [dominates,compareStat])

theorem tradeoffs_cover {r : Result Id} (m : r ∈ p.outcomes base stages) :
    ∃ y ∈ p.tradeoffs goal other base initial changes stages,
      goal.prefers y.2.value r.value ∧ other.prefers y.1 (r.stat initial changes) := by
  have permit := (List.mem_filter.mp m).2
  obtain ⟨s,hs⟩ : ∃ s, p.finish? r = some s := by
    cases h : p.finish? r with
    | none => simp [permits,h] at permit
    | some s => exact ⟨s,rfl⟩
  have refl : ∀ s : S × Rat, compareStat other s s := by
    cases other <;> simp [compareStat,Objective.prefers]
  have trans : ∀ {a b c : S × Rat}, compareStat other a b → compareStat other b c →
      compareStat other a c := by
    cases other <;> simp [compareStat,Objective.prefers] <;> intros <;> grind
  obtain ⟨x,mx,h⟩ := (p.track initial changes).frontier_covers goal (compareStat other)
    refl trans base stages (r := r) (by rw [track_outcomes]; exact m)
      (by rw [finish_track,hs]; rfl)
  exact ⟨_,List.mem_map_of_mem mx,by simpa [dominates,compareStat] using h⟩

end Policy
end Gamelib.Modifier
