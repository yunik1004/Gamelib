import Gamelib.Core.Foundation.Lists
import Gamelib.Simulation.Exchange.Basic
import Gamelib.Simulation.Dynamics.Basic

namespace Gamelib

/-- Named slots with per-kind limits. A zero limit forbids the item. -/
structure SlotBag (S K : Type) where
  slots : List S
  limit : S → K → Nat

namespace SlotBag

abbrev Cell (K : Type) := Option (K × Nat)
abbrev State (S K : Type) := S → Cell K

inductive Edit where
  | move (units : Nat)
  | swap
  deriving DecidableEq, Repr

structure Action (S : Type) where
  src : S
  dst : S
  edit : Edit
  deriving DecidableEq, Repr

inductive Fault (S : Type) where
  | unknown (slot : S)
  | sameSlot
  | quantity
  | differentKind
  | invalid (slot : S)
  deriving DecidableEq, Repr

variable {S K : Type} (bag : SlotBag S K)

/-- Empty slots are valid. Store a positive count in every occupied slot. -/
def accepts (slot : S) : Cell K → Bool
  | none => true
  | some (k,n) => 0 < n && n ≤ bag.limit slot k

def valid (s : State S K) := bag.slots.all fun i => bag.accepts i (s i)

variable [DecidableEq S]

/-- Project to the count ledger in slot order. Repeated slot IDs count once. -/
def items (s : State S K) := bag.slots.eraseDups.filterMap s

variable [DecidableEq K]

private def propose (a : Action S) (x y : Cell K) : Except (Fault S) (Cell K × Cell K) :=
  match a.edit, x with
  | .swap, _ => .ok (y,x)
  | .move _, none => .error .quantity
  | .move n, some (k,u) =>
    if n = 0 ∨ n > u then .error .quantity
    else
      let left := if n = u then none else some (k,u-n)
      match y with
      | none => .ok (left, some (k,n))
      | some (j,v) =>
        if k = j then .ok (left, some (k,v+n)) else .error .differentKind

/-- Move an exact quantity or exchange whole cells. Only the two named slots
participate. A failed edit returns no replacement state. -/
def applyEdit (s : State S K) (a : Action S) : Except (Fault S) (State S K) :=
  if a.src ∉ bag.slots then .error (.unknown a.src)
  else if a.dst ∉ bag.slots then .error (.unknown a.dst)
  else if a.src = a.dst then .error .sameSlot
  else match propose a (s a.src) (s a.dst) with
    | .error f => .error f
    | .ok (x,y) =>
      if !bag.accepts a.src x then .error (.invalid a.src)
      else if !bag.accepts a.dst y then .error (.invalid a.dst)
      else .ok fun i => if i = a.src then x else if i = a.dst then y else s i

private def count (k : K) : Cell K → Nat
  | none => 0
  | some (j,n) => if j = k then n else 0

omit [DecidableEq S] in
private theorem propose_count {x y u v : Cell K} {a : Action S}
    (h : propose a x y = .ok (u,v)) (k : K) :
    count k u + count k v = count k x + count k y := by
  unfold propose at h
  split at h
  · cases h
    exact Nat.add_comm _ _
  · contradiction
  · split at h
    · contradiction
    · dsimp only at h
      split at h
      · cases h
        split <;> simp [count] <;> split <;> omega
      · split at h
        · rename_i eq
          subst_vars
          cases h
          split <;> simp [count] <;> split <;> omega
        · contradiction

variable {bag} {s t : State S K} {a : Action S}

private theorem effects (h : bag.applyEdit s a = .ok t) :
    a.src ∈ bag.slots ∧ a.dst ∈ bag.slots ∧ a.src ≠ a.dst ∧
    bag.accepts a.src (t a.src) ∧ bag.accepts a.dst (t a.dst) ∧
    (∀ i, i ≠ a.src → i ≠ a.dst → t i = s i) ∧
    ∀ k, count k (t a.src) + count k (t a.dst) =
      count k (s a.src) + count k (s a.dst) := by
  unfold applyEdit at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i ne
  split at h <;> try contradiction
  rename_i step
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  simp [Ne.symm ne]
  grind [propose_count]

theorem unchanged (h : bag.applyEdit s a = .ok t) (i : S) (src : i ≠ a.src)
    (dst : i ≠ a.dst) : t i = s i :=
  (effects h).2.2.2.2.2.1 i src dst

theorem valid_after (h : bag.applyEdit s a = .ok t) (ok : bag.valid s) :
    bag.valid t := by
  obtain ⟨_, _, _, left, right, same, _⟩ := effects h
  apply List.all_eq_true.mpr
  intro i hi
  by_cases hs : i = a.src
  · exact hs.symm ▸ left
  by_cases hd : i = a.dst
  · exact hd.symm ▸ right
  rw [same i hs hd]
  exact List.all_eq_true.mp ok i hi

omit [DecidableEq S] in
private theorem sum_count (ids : List S) (state : State S K) (k : K) :
    Exchange.amount (ids.filterMap state) k = (ids.map fun i => count k (state i)).sum := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    unfold Exchange.amount at *
    cases c : state i with
    | none => simp [c, count, ih]
    | some p =>
      obtain ⟨j,n⟩ := p
      by_cases e : j = k <;> simp [c, count, e, ih]

theorem conserved (h : bag.applyEdit s a = .ok t) :
    Exchange.amount (bag.items t) = Exchange.amount (bag.items s) := by
  obtain ⟨src, dst, ne, _, _, same, pair⟩ := effects h
  let ids := bag.slots.eraseDups
  let rest := (ids.erase a.src).erase a.dst
  have first := List.perm_cons_erase (show a.src ∈ ids from List.mem_eraseDups.mpr src)
  have second := List.perm_cons_erase
    ((List.mem_erase_of_ne (Ne.symm ne)).mpr (show a.dst ∈ ids from List.mem_eraseDups.mpr dst))
  have perm : ids.Perm (a.src :: a.dst :: rest) := first.trans (second.cons _)
  have nd := perm.nodup_iff.mp (eraseDups_nodup _)
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  funext k
  have untouched : (rest.map fun i => count k (t i)) = rest.map fun i => count k (s i) := by
    apply List.map_congr_left
    intro i hi
    rw [same i (by grind) (by grind)]
  unfold items
  rw [sum_count, sum_count, (perm.map fun i => count k (t i)).sum_nat,
    (perm.map fun i => count k (s i)).sum_nat]
  simp only [List.map_cons, List.sum_cons, untouched, ← Nat.add_assoc, pair]

/-- Emit one action per accepted edit. Invalid actions stop replay. -/
def system (bag : SlotBag S K) (initial : State S K) :
    System (State S K) (Action S) (Action S) where
  initial := initial
  step s a := (bag.applyEdit s a).toOption.map fun t => ⟨t,[a]⟩

theorem replay {initial : State S K} {path : List (Action S)}
    {out : Change (State S K) (Action S)}
    (ok : bag.valid s) (h : (bag.system initial).runFrom s path = some out) :
    bag.valid out.state ∧ Exchange.amount (bag.items out.state) = Exchange.amount (bag.items s) ∧
    out.signals = path := by
  induction path generalizing s out with
  | nil => simp [System.runFrom] at h; subst out; exact ⟨ok,rfl,rfl⟩
  | cons a path ih =>
    cases step : bag.applyEdit s a with
    | error f => simp [System.runFrom,system,Except.toOption,step] at h
    | ok t =>
      cases tail : (bag.system initial).runFrom t path with
      | none => simp [system,Except.toOption] at tail; simp [System.runFrom,system,Except.toOption,step,tail] at h
      | some r =>
        obtain ⟨valid, countEq, events⟩ := ih (valid_after step ok) tail
        simp [system,Except.toOption] at tail
        simp [System.runFrom,system,Except.toOption,step,tail] at h
        subst out
        exact ⟨valid, countEq.trans (conserved step), by simp [events]⟩

end SlotBag
end Gamelib
