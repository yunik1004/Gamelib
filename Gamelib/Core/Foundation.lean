namespace Gamelib

/-- A phantom type distinguishes references or units. -/
structure Key (Kind : Type) where
  name : String

structure Quantity (UnitTag : Type) (Scalar : Type := Nat) where
  value : Scalar

/-- Closed bounds for ordered quantities, including times and counts. -/
structure Interval (Time : Type) [LE Time] where
  first : Time
  last : Time
  ordered : first ≤ last

def Interval.contains {T : Type} [LE T] (i : Interval T) (t : T) : Prop :=
  i.first ≤ t ∧ t ≤ i.last

instance {T : Type} [LE T] [DecidableLE T] (i : Interval T) (t : T) :
    Decidable (i.contains t) := by unfold Interval.contains; infer_instance

variable {U A : Type}

-- Phantom tags carry no runtime data and need no instances of their own.
instance : Hashable (Key U) := ⟨fun k => hash k.name⟩
instance [Hashable A] : Hashable (Quantity U A) := ⟨fun q => hash q.value⟩

instance : DecidableEq (Key U)
  | ⟨a⟩, ⟨b⟩ => decidable_of_iff (a = b) (by simp)

instance [DecidableEq A] : DecidableEq (Quantity U A)
  | ⟨a⟩, ⟨b⟩ => decidable_of_iff (a = b) (by simp)

instance : Repr (Key U) where
  reprPrec k _ := "{ name := " ++ repr k.name ++ " }"

instance [Repr A] : Repr (Quantity U A) where
  reprPrec q _ := "{ value := " ++ repr q.value ++ " }"

instance [Add A] : Add (Quantity U A) := ⟨fun a b => ⟨a.value + b.value⟩⟩
instance [LE A] : LE (Quantity U A) := ⟨fun a b => a.value ≤ b.value⟩
instance [LE A] [DecidableLE A] : DecidableLE (Quantity U A) :=
  fun a b => inferInstanceAs (Decidable (a.value ≤ b.value))

structure Property (Subject Value : Type) where
  name : String
  read : Subject → Value

structure Requirement (Subject : Type) where
  label : String
  holds : Subject → Prop

def Requirement.both (a b : Requirement A) : Requirement A :=
  ⟨a.label ++ " ∧ " ++ b.label, fun x => a.holds x ∧ b.holds x⟩

def Requirement.when (condition : A → Prop) (r : Requirement A) : Requirement A :=
  ⟨r.label, fun x => condition x → r.holds x⟩

def Property.satisfies {V : Type} (p : Property A V) (test : V → Prop) : Requirement A :=
  ⟨p.name, fun x => test (p.read x)⟩

structure Check (Subject : Type) where
  message : String
  test : Subject → Bool

def Requirement.toCheck (r : Requirement A) [DecidablePred r.holds] : Check A :=
  ⟨r.label, fun x => decide (r.holds x)⟩

theorem Requirement.check_iff (r : Requirement A) [DecidablePred r.holds] (x : A) :
    r.toCheck.test x = true ↔ r.holds x := by simp [toCheck]

namespace Check
variable {S T : Type}

/-- Lift a check on one subsystem to a shared model. -/
def on (rule : Check S) (read : T → S) : Check T :=
  ⟨rule.message, fun x => rule.test (read x)⟩

def when (rule : Check S) (guard : S → Bool) : Check S :=
  ⟨rule.message, fun x => !guard x || rule.test x⟩

def failures (rules : List (Check S)) (s : S) :=
  (rules.filter fun r => !r.test s).map Check.message

theorem failures_iff (rules : List (Check S)) (s : S) :
    failures rules s = [] ↔ ∀ r ∈ rules, r.test s = true := by
  simp [failures, List.filter_eq_nil_iff]

def toRequirement (rule : Check S) : Requirement S := ⟨rule.message,fun s => rule.test s⟩

end Check

theorem eraseDups_nodup_of_lawful {K : Type} [BEq K] [LawfulBEq K] (keys : List K) : keys.eraseDups.Nodup := by
  suffices ∀ seen : List K, seen.Nodup →
      (List.eraseDupsBy.loop (· == ·) keys seen).Nodup from this [] (by simp)
  induction keys with
  | nil => intro seen nd; exact List.pairwise_reverse.mpr (nd.imp fun h => Ne.symm h)
  | cons k ks ih =>
    intro seen unique
    rw [List.eraseDupsBy.loop]
    cases h : seen.any (k == ·)
    · apply ih
      simp at h
      exact List.nodup_cons.mpr ⟨fun mem => h k mem rfl,unique⟩
    · exact ih seen unique

theorem eraseDups_nodup {K : Type} [DecidableEq K] (keys : List K) : keys.eraseDups.Nodup :=
  eraseDups_nodup_of_lawful keys

theorem filter_eraseDups {A : Type} [BEq A] [LawfulBEq A]
    (keep : A → Bool) (xs : List A) :
    xs.eraseDups.filter keep = (xs.filter keep).eraseDups := by
  suffices ∀ seen : List A, (List.eraseDupsBy.loop (· == ·) xs seen).filter keep =
      List.eraseDupsBy.loop (· == ·) (xs.filter keep) (seen.filter keep) from this []
  induction xs with
  | nil => simp [List.eraseDupsBy.loop]
  | cons x xs ih =>
    intro seen
    rw [List.eraseDupsBy.loop]
    cases hx : keep x with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hx])]
      split <;> simp [ih,hx]
    | true =>
      have same : (seen.filter keep).any (x == ·) = seen.any (x == ·) := by
        apply Bool.eq_iff_iff.mpr
        simp [hx]
      rw [List.filter_cons_of_pos hx,List.eraseDupsBy.loop,same]
      split <;> simp [ih,hx]

theorem sum_le_of_nodup_subset {K : Type} [DecidableEq K] (price : K → Nat) {xs ys : List K} (nd : xs.Nodup)
    (sub : xs ⊆ ys) : (xs.map price).sum ≤ (ys.map price).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons k xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have perm := List.perm_cons_erase (sub (List.mem_cons_self ..))
    rw [(perm.map price).sum_nat,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    apply Nat.add_le_add_left
    apply ih rest
    intro key mem
    have ne : key ≠ k := by rintro rfl; contradiction
    exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ mem))

end Gamelib
