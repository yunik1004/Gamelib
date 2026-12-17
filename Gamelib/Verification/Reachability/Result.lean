
/-! Interpret shortest paths, exclusion bounds and endpoint diagnostics. -/

namespace Gamelib

inductive RouteResult (A : Type) where
  | found (path : List A)
  | unreachable
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

/-- A shortest route to a state with a diagnostic. Neither states nor diagnostics
are part of the path. Only states participate in the search index. -/
inductive RouteReport (S A D : Type) where
  | found (path : List A) (state : S) (issue : D)
  | unreachable
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

/-- Forget the endpoint and diagnostic while keeping the search outcome. -/
def RouteReport.route {S A D : Type} : RouteReport S A D → RouteResult A
  | .found path _ _ => .found path
  | .unreachable => .unreachable
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

namespace RouteReport
variable {S A D F : Type}

/-- Return the diagnostic only when the search found a failing state.
Inspect the route to distinguish a cutoff from an exhaustive search. -/
def diagnostic : RouteReport S A D → Option D
  | .found _ _ d => some d
  | _ => none

/-- Relabel a diagnostic without changing the path, endpoint or search status. -/
def map (f : D → F) : RouteReport S A D → RouteReport S A F
  | .found path s d => .found path s (f d)
  | .unreachable => .unreachable
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

@[simp] theorem route_map (f : D → F) (report : RouteReport S A D) :
    (report.map f).route = report.route := by cases report <;> rfl

@[simp] theorem diagnostic_map (f : D → F) (report : RouteReport S A D) :
    (report.map f).diagnostic = report.diagnostic.map f := by cases report <;> rfl

@[simp] theorem map_id (report : RouteReport S A D) : report.map id = report := by
  cases report <;> rfl

theorem map_map {G : Type} (f : D → F) (g : F → G) (report : RouteReport S A D) :
    (report.map f).map g = report.map (g ∘ f) := by cases report <;> rfl

end RouteReport

/-- The shortest path, exclusion and cutoff guarantees for a path predicate. -/
def RouteResult.Spec {A : Type} (valid : List A → Prop) (limit : Nat) : RouteResult A → Prop
  | .found path => valid path ∧ path.length ≤ limit ∧
      ∀ other, valid other → path.length ≤ other.length
  | .unreachable => ∀ path, ¬ valid path
  | .cutoff => ∀ path, valid path → limit < path.length
  | .invalidCertificate => True

theorem RouteResult.Spec.transfer {A : Type} {p q : List A → Prop} {limit : Nat}
    {result : RouteResult A} (h : RouteResult.Spec p limit result)
    (equiv : ∀ path, p path ↔ q path) : RouteResult.Spec q limit result := by
  rwa [← show p = q from funext fun path => propext (equiv path)]

/-- A search rules out witnesses of length at most n. A shortest witness excludes
strictly shorter paths. A cutoff includes the limit. A failed certificate proves nothing. -/
def RouteResult.ExcludesThrough {A : Type} (result : RouteResult A) (limit n : Nat) : Prop :=
  match result with
  | .found path => n < path.length
  | .unreachable => True
  | .cutoff => n ≤ limit
  | .invalidCertificate => False

instance {A : Type} (result : RouteResult A) (limit n : Nat) :
    Decidable (result.ExcludesThrough limit n) := by
  cases result <;> unfold RouteResult.ExcludesThrough <;> infer_instance

/-- Any shorter trace also fits a certified exclusion bound. -/
theorem RouteResult.ExcludesThrough.mono {A : Type} {result : RouteResult A} {limit n k : Nat}
    (h : result.ExcludesThrough limit n) (le : k ≤ n) : result.ExcludesThrough limit k := by
  cases result with
  | found _ => exact Nat.lt_of_le_of_lt le h
  | cutoff => exact Nat.le_trans le h
  | unreachable | invalidCertificate => exact h

theorem RouteResult.Spec.excludes {A : Type} {p : List A → Prop} {limit n : Nat}
    {result : RouteResult A} (h : RouteResult.Spec p limit result)
    (bound : result.ExcludesThrough limit n) {xs : List A} (len : xs.length ≤ n) : ¬ p xs := by
  intro hit
  cases result with
  | unreachable => exact h xs hit
  | invalidCertificate => exact False.elim bound
  | found path => exact Nat.not_lt_of_ge (Nat.le_trans (h.2.2 xs hit) len) bound
  | cutoff => exact Nat.not_lt_of_ge (Nat.le_trans len bound) (h xs hit)

end Gamelib
