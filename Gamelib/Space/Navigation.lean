import Std.Data.HashMap
import Gamelib.Space.Network
import Gamelib.Logic.Ranking
import Gamelib.Space.Transitions

/-! Select signals by directed distance, remember them until expiry and check fact gates. -/

namespace Gamelib

/-- A signal reaches nodes at most `radius` edges from its origin. -/
structure Stimulus (Node : Type) where
  id : String
  origin : Node
  radius : Nat
  deriving Repr

/-- Select the nearest signal that reaches the observer. Break distance ties by
ascending ID and keep input order when both keys match. -/
def perceive {N : Type} [DecidableEq N] (g : Network N) (atNode : N)
    (signals : List (Stimulus N)) : Option (Stimulus N) :=
  let reached := signals.filterMap fun s =>
    (g.distance s.origin atNode s.radius).map fun d => (d,s)
  ((reached.mergeSort (preferBy [ascending Prod.fst,ascending (fun x => x.2.id)])).head?).map Prod.snd

private def nearer {N : Type} : (Nat × Stimulus N) → (Nat × Stimulus N) → Bool :=
  preferBy [ascending Prod.fst,ascending (fun x => x.2.id)]

private theorem nearer_iff {N : Type} (a b : Nat × Stimulus N) :
    nearer a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.id ≤ b.2.id) := by
  cases h : compare a.1 b.1 with
  | lt =>
    have lt := Nat.compare_eq_lt.mp h
    simp [nearer,preferBy,byKeys,ascending,h,lt]
  | gt =>
    have gt := Nat.compare_eq_gt.mp h
    simp [nearer,preferBy,byKeys,ascending,h,Nat.le_of_lt gt,Nat.ne_of_gt gt]
  | eq =>
    have eq := Nat.compare_eq_eq.mp h
    simp only [nearer,preferBy,byKeys,ascending,eq, Nat.lt_irrefl, true_and, false_or]
    cases e : compare a.2.id b.2.id <;> simp [← Std.LawfulOrderOrd.isLE_compare,e]

private theorem nearer_trans {N : Type} (a b c : Nat × Stimulus N)
    (ab : nearer a b) (bc : nearer b c) : nearer a c := by
  rw [nearer_iff] at *
  rcases ab with h | ⟨h,ab⟩ <;> rcases bc with k | ⟨k,bc⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨h.trans k,Std.le_trans ab bc⟩

private theorem nearer_total {N : Type} (a b : Nat × Stimulus N) :
    (nearer a b || nearer b a) = true := by
  rw [Bool.or_eq_true,nearer_iff,nearer_iff]
  rcases Nat.lt_trichotomy a.1 b.1 with h | h | h
  · exact .inl (.inl h)
  · simp only [h,Nat.lt_irrefl, true_and, false_or]; exact Std.le_total
  · exact .inr (.inl h)

/-- Choose the first reachable signal in distance and ID order. -/
theorem perceive_eq_bestBy? {N : Type} [DecidableEq N] (g : Network N) (atNode : N)
    (signals : List (Stimulus N)) :
    perceive g atNode signals =
      (bestBy? (preferBy [ascending Prod.fst, ascending (fun x => x.2.id)])
        (signals.filterMap fun s =>
          (g.distance s.origin atNode s.radius).map fun d => (d,s))).map Prod.snd := by
  erw [bestBy?_eq_head?_mergeSort (nearer_trans (N := N)) nearer_total]
  rfl

/-- The chosen signal belongs to the input and reaches the listener. Every other
audible signal is farther away or has an equal distance and no smaller ID. -/
theorem perceive_spec {N : Type} [DecidableEq N] (g : Network N) (atNode : N)
    {signals : List (Stimulus N)} {s : Stimulus N} (found : perceive g atNode signals = some s) :
    s ∈ signals ∧ ∃ d, g.distance s.origin atNode s.radius = some d ∧
      ∀ t ∈ signals, ∀ e, g.distance t.origin atNode t.radius = some e →
        d < e ∨ (d = e ∧ s.id ≤ t.id) := by
  rw [perceive_eq_bestBy?, Option.map_eq_some_iff] at found
  obtain ⟨⟨d,winner⟩, best, rfl⟩ := found
  obtain ⟨mem, first⟩ := bestBy?_spec (nearer_trans (N := N)) nearer_total best
  obtain ⟨a, ha, eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨v, hv, eq⟩ := Option.map_eq_some_iff.mp eq
  cases eq
  refine ⟨ha, d, hv, ?_⟩
  intro t ht e reached
  exact (nearer_iff _ _).mp (first (e,t) (List.mem_filterMap.mpr
    ⟨t, ht, by simp [reached]⟩))

-- Fuse distance lookup with selection so only one candidate stays live.
@[inline] private def consider {N : Type} (distance : Stimulus N → Option Nat)
    (current : Option (Nat × Stimulus N)) (s : Stimulus N) :=
  match distance s with
  | none => current
  | some d =>
    let x := (d,s)
    some (current.elim x (fun y => if nearer y x then y else x))

private def perceiveScan {N : Type} [DecidableEq N] (g : Network N) (atNode : N)
    (signals : List (Stimulus N)) : Option (Stimulus N) :=
  let lookup := fun s : Stimulus N => g.distance s.origin atNode s.radius
  (signals.foldl (fun best s => consider lookup best s) none).map Prod.snd

@[csimp] private theorem perceive_fast : @perceive = @perceiveScan := by
  funext N inst g atNode signals
  rw [perceive_eq_bestBy?, bestBy?, List.foldl_filterMap]
  unfold perceiveScan
  congr 2
  funext current s
  simp only [consider]
  cases g.distance s.origin atNode s.radius <;> rfl

section Indexed
variable {N : Type} [DecidableEq N] [Hashable N]

private def extendRadius (radii : Std.HashMap N Nat) (s : Stimulus N) :=
  radii.alter s.origin fun old => some (max (old.getD 0) s.radius)

private theorem radius_bound (signals : List (Stimulus N)) {s : Stimulus N} (mem : s ∈ signals) :
    ∃ r, (signals.foldl extendRadius (∅ : Std.HashMap N Nat))[s.origin]? = some r ∧ s.radius ≤ r := by
  obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp mem
  clear mem
  rw [List.foldl_append, List.foldl_cons]
  suffices ∀ m : Std.HashMap N Nat, (∃ r, m[s.origin]? = some r ∧ s.radius ≤ r) →
      ∃ r, (after.foldl extendRadius m)[s.origin]? = some r ∧ s.radius ≤ r by
    apply this
    simp [extendRadius, Nat.le_max_right]
  induction after with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro m h
    rw [List.foldl_cons]
    apply ih
    simp only [extendRadius, Std.HashMap.getElem?_alter]
    split
    · obtain ⟨r, hr, bound⟩ := h
      rename_i eq
      simp [eq_of_beq eq, hr]
      omega
    · exact h

/-- Search once per distinct origin, up to its largest radius. Each signal still
uses its own inclusive radius. The final scan preserves input order on ties. -/
def perceiveIndexed (g : Network N) (atNode : N) (signals : List (Stimulus N)) :
    Option (Stimulus N) :=
  let radii := signals.foldl extendRadius (∅ : Std.HashMap N Nat)
  let distances := radii.map fun src r => g.distanceIndexed src atNode r
  let lookup := fun s : Stimulus N =>
    (distances.getD s.origin none).filter fun d => decide (d ≤ s.radius)
  (signals.foldl (fun best s => consider lookup best s) none).map Prod.snd

/-- Grouping distance searches by origin selects the same signal as separate searches. -/
@[simp] theorem perceiveIndexed_eq (g : Network N) (atNode : N) (signals : List (Stimulus N)) :
    perceiveIndexed g atNode signals = perceive g atNode signals := by
  rw [perceive_fast]
  have agree (f h : Stimulus N → Option Nat) (xs : List (Stimulus N)) (acc)
      (same : ∀ x ∈ xs, f x = h x) :
      xs.foldl (consider f) acc = xs.foldl (consider h) acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      have eq : consider f acc x = consider h acc x := by
        simp only [consider, same x List.mem_cons_self]
      rw [List.foldl_cons, List.foldl_cons, eq]
      exact ih _ fun y hy => same y (List.mem_cons_of_mem _ hy)
  unfold perceiveIndexed perceiveScan
  apply congrArg (Option.map Prod.snd)
  apply agree
  intro s mem
  obtain ⟨r, hr, bound⟩ := radius_bound signals mem
  simp only [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_map, hr,
    Option.map_some, Option.getD_some, Network.distanceIndexed_eq]
  exact g.distance_restrict s.origin atNode bound

end Indexed

/-- No signal reaches the observer within its own radius. -/
theorem perceive_eq_none_iff {N : Type} [DecidableEq N] (g : Network N) (atNode : N)
    (signals : List (Stimulus N)) :
    perceive g atNode signals = none ↔
      ∀ s ∈ signals, g.distance s.origin atNode s.radius = none := by
  have empty {T : Type} (xs : List T) (le : T → T → Bool) :
      xs.mergeSort le = [] ↔ xs = [] := by
    constructor
    · intro h
      exact (h ▸ (List.mergeSort_perm xs le).symm : xs.Perm []).eq_nil
    · intro h; subst xs; simp
  simp only [perceive, Option.map_eq_none_iff, List.head?_eq_none_iff, empty,
    List.filterMap_eq_nil_iff]

/-- A value with an exclusive expiration tick on the caller's clock. -/
structure Memory (Value : Type) where
  value : Value
  expires : Nat

/-- Return the value strictly before expiration. -/
def Memory.recall {V : Type} (m : Memory V) (now : Nat) : Option V :=
  if now < m.expires then some m.value else none

theorem Memory.recall_eq_none_iff {V : Type} (m : Memory V) (now : Nat) :
    m.recall now = none ↔ m.expires ≤ now := by
  simp [Memory.recall]

/-- Conditions shared by narrative choices, unlocks and interface controls. -/
structure Gate (Fact : Type) where
  required : List Fact := []
  forbidden : List Fact := []
  alternatives : List (List Fact) := []

/-- Require every required fact and reject any forbidden fact. With no alternatives
there is no further condition. An empty path also passes the alternative check. -/
def Gate.opened {F : Type} [DecidableEq F] (g : Gate F) (known : List F) : Bool :=
  g.required.all known.contains && !g.forbidden.any known.contains &&
  (g.alternatives.isEmpty || g.alternatives.any (fun path => path.all known.contains))

theorem Gate.opened_iff {F : Type} [DecidableEq F] (g : Gate F) (known : List F) :
    g.opened known = true ↔
      (∀ fact ∈ g.required, fact ∈ known) ∧ (∀ fact ∈ g.forbidden, fact ∉ known) ∧
      (g.alternatives = [] ∨ ∃ path ∈ g.alternatives, ∀ fact ∈ path, fact ∈ known) := by
  simp [opened, and_assoc]

namespace Transitions
variable {S A : Type} [DecidableEq S] (edges : Transitions S A)

/-- All declared edges. Check determinism before using this graph to reason about step. -/
def network : Network S := ⟨fun s => (edges.filter (·.source == s)).map Edge.target⟩

end Transitions
end Gamelib
