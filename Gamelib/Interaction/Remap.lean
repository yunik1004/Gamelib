import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Assignment.Path
import Gamelib.Interaction.Binding

namespace Gamelib.Binding

inductive RemapIssue (S I A : Type) where
  | unmapped (index : Nat) (state : S) (input : I)
  | disabled (index : Nat) (state : S) (action : A)
  | unavailable (index : Nat) (state : S) (action : A)
  deriving Repr, DecidableEq

variable {C I K A S E : Type} (source : Binding C I A) (target : Binding C K A)
  (game : System S A E) (context : S → C) (keys : List K)

/-- The same actions execute in the same states, including steps with identical effects. -/
inductive Matches : S → List I → List K → Prop where
  | nil (s : S) : Matches s [] []
  | cons {s : S} {i : I} {k : K} {a : A} {out : Change S E} {xs : List I} {ys : List K} :
    source.resolve (context s) i = some a →
    target.resolve (context s) k = some a →
    game.step s a = some out →
    Matches out.state xs ys → Matches s (i :: xs) (k :: ys)

theorem Matches.run {s : S} {xs : List I} {ys : List K}
    (h : source.Matches target game context s xs ys) :
    ∃ out, (source.controller game context).runFrom s xs = some out ∧
      (target.controller game context).runFrom s ys = some out := by
  induction h with
  | nil s => exact ⟨⟨s,[]⟩,rfl,rfl⟩
  | @cons s i k a out xs ys old new step _ ih =>
    obtain ⟨tail,left,right⟩ := ih
    exact ⟨⟨tail.state,out.signals ++ tail.signals⟩,by
      simp [System.runFrom,controller,old,step] at left ⊢
      simp [left],by
      simp [System.runFrom,controller,new,step] at right ⊢
      simp [right]⟩

variable [DecidableEq A]

private def remapFrom (s : S) (index : Nat) (rev : List K) :
    List I → Except (RemapIssue S I A) (List K)
  | [] => .ok rev.reverse
  | i :: rest =>
    match source.resolve (context s) i with
    | none => .error (.unmapped index s i)
    | some a =>
      match game.step s a with
      | none => .error (.disabled index s a)
      | some out =>
        match keys.find? (fun k => target.resolve (context s) k == some a) with
        | none => .error (.unavailable index s a)
        | some k => remapFrom out.state (index+1) (k :: rev) rest

/-- Translate a replay using the first available target key per action.
Failures identify the first failing input, counting from one. -/
def remap (xs : List I) :=
  source.remapFrom target game context keys game.initial 1 [] xs

private theorem remapFrom_sound {s : S} {index : Nat} {rev : List K} {xs : List I} {ys : List K}
    (hit : source.remapFrom target game context keys s index rev xs = .ok ys) :
    ∃ zs, ys = rev.reverse ++ zs ∧ (∀ k ∈ zs, k ∈ keys) ∧
      source.Matches target game context s xs zs := by
  induction xs generalizing s index rev with
  | nil =>
    simp [remapFrom] at hit
    exact ⟨[],by simp [hit],by simp,.nil s⟩
  | cons i rest ih =>
    rw [remapFrom] at hit
    split at hit
    · contradiction
    rename_i a old
    split at hit
    · contradiction
    rename_i out step
    split at hit
    · contradiction
    rename_i k found
    obtain ⟨zs,eq,allowed,matchTail⟩ := ih hit
    have new : target.resolve (context s) k = some a := by
      simpa using List.find?_some found
    exact ⟨k :: zs,by simpa using eq, List.forall_mem_cons.mpr
      ⟨List.mem_of_find?_eq_some found,allowed⟩,.cons old new step matchTail⟩

theorem remap_sound {xs : List I} {ys : List K}
    (hit : source.remap target game context keys xs = .ok ys) :
    (∀ k ∈ ys, k ∈ keys) ∧ source.Matches target game context game.initial xs ys := by
  obtain ⟨zs,eq,allowed,steps⟩ := source.remapFrom_sound target game context keys hit
  change ys = zs at eq
  subst ys
  exact ⟨allowed,steps⟩

theorem remap_replay {xs : List I} {ys : List K}
    (hit : source.remap target game context keys xs = .ok ys) :
    ∃ out, (source.controller game context).replay xs = some out ∧
      (target.controller game context).replay ys = some out :=
  (source.remap_sound target game context keys hit).2.run

private theorem remapFrom_complete {xs : List I} {ys : List K} {s : S}
    (steps : source.Matches target game context s xs ys) (allowed : ∀ k ∈ ys, k ∈ keys)
    (index : Nat) (rev : List K) :
    ∃ zs, source.remapFrom target game context keys s index rev xs = .ok zs := by
  induction steps generalizing index rev with
  | nil => exact ⟨_,rfl⟩
  | @cons s i k a out xs ys old new step _ ih =>
    obtain ⟨mem,tail⟩ := List.forall_mem_cons.mp allowed
    rw [remapFrom,old]
    simp only [step]
    split
    · rename_i miss
      have no := List.find?_eq_none.mp miss k mem
      simp [new] at no
    · exact ih tail _ _

/-- Failure rules out every target sequence over the supplied keys with the same actions. -/
theorem remap_iff (xs : List I) :
    (∃ ys, source.remap target game context keys xs = .ok ys) ↔
      ∃ ys, (∀ k ∈ ys, k ∈ keys) ∧ source.Matches target game context game.initial xs ys := by
  constructor
  · rintro ⟨ys,hit⟩
    exact ⟨ys,source.remap_sound target game context keys hit⟩
  · rintro ⟨ys,allowed,steps⟩
    exact source.remapFrom_complete target game context keys steps allowed 1 []

/-- Every enabled action at a reachable state has an input in the target control set. -/
def Covers : Prop :=
  ∀ s, game.Reachable s → ∀ a out, game.step s a = some out →
    ∃ k ∈ keys, target.resolve (context s) k = some a

omit [DecidableEq A] in
private theorem matches_of_covers (covers : target.Covers game context keys)
    {s : S} (reachable : game.Reachable s) {xs : List I} {out : Change S E}
    (run : (source.controller game context).runFrom s xs = some out) :
    ∃ ys, (∀ k ∈ ys, k ∈ keys) ∧ source.Matches target game context s xs ys := by
  induction xs generalizing s out with
  | nil => exact ⟨[],by simp,.nil s⟩
  | cons i rest ih =>
    rw [System.runFrom] at run
    cases old : source.resolve (context s) i with
    | none => simp [controller,old] at run
    | some a =>
      cases step : game.step s a with
      | none => simp [controller,old,step] at run
      | some next =>
        have head : (source.controller game context).step s i = some next := by
          simp [controller,old,step]
        obtain ⟨k,mem,new⟩ := covers s reachable a next step
        cases tail : (source.controller game context).runFrom next.state rest with
        | none => simp [head,tail] at run
        | some result =>
          obtain ⟨ys,allowed,steps⟩ := ih (.next reachable step) tail
          exact ⟨k :: ys,List.forall_mem_cons.mpr ⟨mem,allowed⟩,.cons old new step steps⟩

theorem remap_of_covers (covers : target.Covers game context keys)
    {xs : List I} {out : Change S E}
    (run : (source.controller game context).replay xs = some out) :
    ∃ ys, source.remap target game context keys xs = .ok ys ∧
      (target.controller game context).replay ys = some out := by
  obtain ⟨ys,hit⟩ := (source.remap_iff target game context keys xs).mpr
    (source.matches_of_covers target game context keys covers .start run)
  obtain ⟨other,eq,ok⟩ := source.remap_replay target game context keys hit
  rw [run] at eq
  cases eq
  exact ⟨ys,hit,ok⟩

private theorem remap_append {s : S} {prior : List I} {before : Change S E}
    (run : (source.controller game context).runFrom s prior = some before)
    (index : Nat) (rev : List K) (rest : List I) :
    source.remapFrom target game context keys s index rev (prior ++ rest) =
      match source.remapFrom target game context keys s index rev prior with
      | .error err => .error err
      | .ok ys => source.remapFrom target game context keys before.state
          (index + prior.length) ys.reverse rest := by
  induction prior generalizing s before index rev with
  | nil =>
    simp [System.runFrom] at run
    subst before
    simp [remapFrom]
  | cons i xs ih =>
    rw [System.runFrom] at run
    cases old : source.resolve (context s) i with
    | none => simp [controller,old] at run
    | some a =>
      cases step : game.step s a with
      | none => simp [controller,old,step] at run
      | some next =>
        have head : (source.controller game context).step s i = some next := by
          simp [controller,old,step]
        cases tail : (source.controller game context).runFrom next.state xs with
        | none => simp [head,tail] at run
        | some out =>
          simp [head,tail] at run
          subst before
          simp only [List.cons_append,remapFrom,old,step,List.length_cons]
          split
          · rfl
          · rw [show index + (xs.length + 1) = index + 1 + xs.length by omega]
            exact ih tail _ _

/-- Extend an accepted source recording by one enabled input. Earlier failures persist.
A successful prefix needs only the new state's key lookup. -/
theorem remap_snoc {prior : List I} {i : I} {before out : Change S E} {a : A}
    (run : (source.controller game context).replay prior = some before)
    (old : source.resolve (context before.state) i = some a)
    (act : game.step before.state a = some out) :
    source.remap target game context keys (prior ++ [i]) =
      match source.remap target game context keys prior with
      | .error err => .error err
      | .ok ys =>
        match keys.find? (fun k => target.resolve (context before.state) k == some a) with
        | none => .error (.unavailable (prior.length + 1) before.state a)
        | some k => .ok (ys ++ [k]) := by
  unfold remap
  rw [source.remap_append target game context keys (s := game.initial) run]
  split
  · rfl
  · simp [remapFrom,old,act,Nat.add_comm]

-- An empty row rules out every translation of a rejected source recording.
private def alternatives (s : S) : List I → List (List K)
  | [] => []
  | i :: rest =>
    match source.resolve (context s) i with
    | none => [[]]
    | some a =>
      match game.step s a with
      | none => [[]]
      | some out =>
        keys.filter (fun k => target.resolve (context s) k == some a) ::
          alternatives out.state rest

private theorem alternatives_iff (s : S) (xs : List I) (ys : List K) :
    Assignment.Picks (source.alternatives target game context keys s xs) ys ↔
      (∀ k ∈ ys, k ∈ keys) ∧ source.Matches target game context s xs ys := by
  induction xs generalizing s ys with
  | nil =>
    cases ys with
    | nil => exact iff_of_true trivial ⟨by simp,.nil _⟩
    | cons => exact iff_of_false (by simp [alternatives,Assignment.Picks]) (by rintro ⟨_,h⟩; cases h)
  | cons i rest ih =>
    constructor
    · intro picks
      cases ys with
      | nil => unfold alternatives at picks; split at picks <;> first | contradiction | split at picks <;> contradiction
      | cons k ys =>
        rw [alternatives] at picks
        split at picks
        · simp [Assignment.Picks] at picks
        rename_i a old
        split at picks
        · simp [Assignment.Picks] at picks
        rename_i out step
        obtain ⟨mem,new⟩ := List.mem_filter.mp picks.1
        obtain ⟨allowed,tail⟩ := (ih _ _).mp picks.2
        exact ⟨List.forall_mem_cons.mpr ⟨mem,allowed⟩,.cons old (eq_of_beq new) step tail⟩
    · rintro ⟨allowed,matchKeys⟩
      cases matchKeys with
      | cons old new step tail =>
        obtain ⟨mem,more⟩ := List.forall_mem_cons.mp allowed
        rw [alternatives,old]
        simp only [step]
        exact ⟨List.mem_filter.mpr ⟨mem,by simp [new]⟩,(ih _ _).mpr ⟨more,tail⟩⟩

variable (cost : Option K → K → Option Nat)

/-- Translate an entire recording at minimum cost. A missing cost forbids the key change. -/
def remapCheapest (xs : List I) :=
  Assignment.cheapestPath cost (source.alternatives target game context keys game.initial xs)

theorem remapCheapest_spec (xs : List I) :
    let valid := fun ys => (∀ k ∈ ys, k ∈ keys) ∧ source.Matches target game context game.initial xs ys
    match source.remapCheapest target game context keys cost xs with
    | none => ∀ ys, valid ys → Assignment.pathCost cost none ys = none
    | some (ys,n) => valid ys ∧ Assignment.pathCost cost none ys = some n ∧
      ∀ zs m, valid zs → Assignment.pathCost cost none zs = some m → n ≤ m := by
  have spec := Assignment.cheapestPath_spec cost
    (source.alternatives target game context keys game.initial xs)
  unfold remapCheapest
  cases h : Assignment.cheapestPath cost (source.alternatives target game context keys game.initial xs)
    <;> rw [h] at spec <;> simpa only [alternatives_iff] using spec

theorem remapCheapest_replay {xs : List I} {ys : List K} {n : Nat}
    (hit : source.remapCheapest target game context keys cost xs = some (ys,n)) :
    ∃ out, (source.controller game context).replay xs = some out ∧
      (target.controller game context).replay ys = some out := by
  have spec := source.remapCheapest_spec target game context keys cost xs
  rw [hit] at spec
  exact spec.1.2.run

end Gamelib.Binding
