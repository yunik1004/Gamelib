import Gamelib.Interaction.Buffer
import Gamelib.Logic.Bands.Fitting

namespace Gamelib.InputBuffer

/-- Restrictions on queue capacity and on individual action lifetimes. -/
structure Bounds (A : Type) where
  capacity : Band Unit := ⟨"capacity",0,none,()⟩
  limits : List (Band A) := []

variable {S A E : Type}

namespace Bounds

def accepts (b : Bounds A) (lifetime : A → Nat) (capacity : Nat) :=
  b.capacity.accepts capacity && b.limits.all (fun r => r.accepts (lifetime r.output))

/-- Combine restrictions from independent recordings. -/
def combine (b c : Bounds A) : Bounds A :=
  ⟨b.capacity.intersect c.capacity,b.limits ++ c.limits⟩

theorem combine_iff (b c : Bounds A) (lifetime : A → Nat) (capacity : Nat) :
    (b.combine c).accepts lifetime capacity ↔
      b.accepts lifetime capacity ∧ c.accepts lifetime capacity := by
  simp only [combine,accepts,Bool.and_eq_true,Band.intersect_accepts,List.all_append]
  grind

theorem empty (lifetime : A → Nat) (capacity : Nat) :
    ({} : Bounds A).accepts lifetime capacity := by simp [accepts,Band.accepts]

/-- Intersect just the restrictions that apply to this action. -/
def forAction [DecidableEq A] (b : Bounds A) (a : A) : Band A :=
  (b.limits.filter (fun r => r.output == a)).foldl Band.intersect ⟨"lifetime",0,none,a⟩

theorem accepts_iff [DecidableEq A] (b : Bounds A) (lifetime : A → Nat) (capacity : Nat) :
    b.accepts lifetime capacity ↔ b.capacity.accepts capacity ∧
      ∀ a, (b.forAction a).accepts (lifetime a) := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true,forAction,Band.fold_accepts]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro ok a
    refine ⟨by simp [Band.accepts],?_⟩
    intro r m
    obtain ⟨hr,eq⟩ := List.mem_filter.mp m
    rw [← eq_of_beq eq]
    exact ok r hr
  · intro ok r m
    exact (ok r.output).2 r (List.mem_filter.mpr ⟨m,by simp⟩)

private def reported (t : Nat) (r : Report A E) : Band A :=
  let age := t - r.request.atTime
  match r.outcome with
  | .expired => ⟨"expired",0,some age,r.request.event⟩
  | _ => ⟨"live",age,none,r.request.event⟩

private def observed (i : Timed Nat (Input A)) (out : Change (State S A) (Report A E)) :
    Bounds A :=
  match i.event with
  | .cancel => {}
  | _ =>
    let n := out.state.pending.length
    let stop := if out.signals.any Report.overflowed then some (n+1) else none
    ⟨⟨"capacity",n,stop,()⟩,
      (out.state.pending.map fun x => ⟨"pending",i.atTime - x.atTime,none,x.event⟩) ++
      out.signals.map (reported i.atTime)⟩

private theorem reported_iff (t : Nat) (r : Report A E) (other : A → Nat) :
    (reported t r).accepts (other (reported t r).output) ↔
      (r.outcome = .expired ↔ r.request.atTime + other r.request.event < t) := by
  cases r with
  | mk x u o => cases o <;> simp [reported,Band.accepts] <;> omega

end Bounds

variable (game : System S (Timed Nat A) E) (lifetime : A → Nat) (capacity : Nat)
  (other : A → Nat) (cap : Nat)

private theorem step_iff (s : State S A) (i : Timed Nat (Input A))
    (out : Change (State S A) (Report A E))
    (hit : (system game lifetime capacity).step s i = some out) :
    (Bounds.observed i out).accepts other cap ↔
      (system game other cap).step s i = some out := by
  simp only [system] at hit ⊢
  split at hit
  · contradiction
  rename_i le
  rw [ite_eq_right le]
  split at hit
  · rename_i h
    cases hit
    simp [Bounds.observed,h,Bounds.empty]
  · rename_i h
    cases hit
    cases eq : i.event with
    | cancel => contradiction
    | tick | submit =>
      simp only [Bounds.observed,eq,Option.some.injEq,dispatch_eq_iff,Bounds.accepts,
        Bool.and_eq_true,List.all_append,List.all_eq_true,
        List.forall_mem_map,Bounds.reported_iff]
      apply and_congr
      · generalize dispatch _ _ _ _ _ _ = out
        cases ht : out.signals.any Report.overflowed <;> simp [Band.accepts] <;> omega
      · apply and_congr_left
        intro _
        simp [Band.accepts,Nat.sub_le_iff_le_add,Nat.add_comm]

/-- Reference recording with a queue snapshot and reports after each input. -/
def recordFrom (s : State S A) :
    Timeline Nat (Input A) → Option (List (Change (State S A) (Report A E)))
  | [] => some []
  | i :: xs => do
    let out ← (system game lifetime capacity).step s i
    let rest ← recordFrom out.state xs
    return out :: rest

-- Keep long recordings off the call stack, including late timestamp failures.
private def recordLoop (s : State S A) (rev : List (Change (State S A) (Report A E))) :
    Timeline Nat (Input A) → Option (List (Change (State S A) (Report A E)))
  | [] => some rev.reverse
  | i :: xs =>
    match (system game lifetime capacity).step s i with
    | none => none
    | some out => recordLoop out.state (out :: rev) xs

private def recordTR (s : State S A) := recordLoop game lifetime capacity s []

@[csimp] private theorem recordFrom_fast : @recordFrom = @recordTR := by
  funext S A E game lifetime capacity s xs
  have loop (rev : List (Change (State S A) (Report A E))) :
      recordLoop game lifetime capacity s rev xs =
        (recordFrom game lifetime capacity s xs).map (rev.reverse ++ ·) := by
    induction xs generalizing s rev with
    | nil => simp [recordLoop,recordFrom]
    | cons i xs ih =>
      rw [recordLoop,recordFrom]
      cases (system game lifetime capacity).step s i with
      | none => rfl
      | some out =>
        simp only [ih,Option.bind_eq_bind,Option.bind_some]
        cases recordFrom game lifetime capacity out.state xs <;> simp
  simpa [recordTR] using (loop []).symm

private def gather (s : State S A) (acc : Bounds A) :
    Timeline Nat (Input A) → Option (Bounds A)
  | [] => some acc
  | i :: xs =>
    match (system game lifetime capacity).step s i with
    | none => none
    | some out => gather out.state ((Bounds.observed i out).combine acc) xs

/-- Compute all settings that preserve the per-input recording. A backward
timestamp invalidates the recording. No search over candidate values is needed. -/
def profile (inputs : Timeline Nat (Input A)) :=
  gather game lifetime capacity {game := game.initial} {} inputs

private theorem gather_spec (s : State S A) (acc : Bounds A) (inputs : Timeline Nat (Input A)) :
    match gather game lifetime capacity s acc inputs, recordFrom game lifetime capacity s inputs with
    | none,none => True
    | some bounds,some trace =>
      ∀ other cap, bounds.accepts other cap ↔ acc.accepts other cap ∧
        recordFrom game other cap s inputs = some trace
    | _,_ => False := by
  induction inputs generalizing s acc with
  | nil => simp [gather,recordFrom]
  | cons i xs ih =>
    rw [gather,recordFrom]
    cases h : (system game lifetime capacity).step s i with
    | none => simp
    | some out =>
      let next := (Bounds.observed i out).combine acc
      have tail := ih out.state next
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases g : gather game lifetime capacity out.state next xs <;>
        cases r : recordFrom game lifetime capacity out.state xs <;>
        rw [g,r] at tail
      · trivial
      · contradiction
      · contradiction
      · intro other cap
        rw [tail,Bounds.combine_iff,step_iff game lifetime capacity other cap s i out h,
          recordFrom]
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq,List.cons.injEq]
        grind

theorem profile_spec (inputs : Timeline Nat (Input A)) :
    let start : State S A := {game := game.initial}
    match profile game lifetime capacity inputs, recordFrom game lifetime capacity start inputs with
    | none,none => True
    | some bounds,some trace =>
      ∀ other cap, bounds.accepts other cap ↔ recordFrom game other cap start inputs = some trace
    | _,_ => False := by
  simpa only [profile,Bounds.empty,true_and] using
    gather_spec game lifetime capacity {game := game.initial} {} inputs

/-- The smallest capacity and all smallest lifetimes work simultaneously
whenever any settings satisfy the combined restrictions. -/
theorem Bounds.minimum [DecidableEq A] (b : Bounds A) (ok : b.accepts lifetime capacity) :
    b.accepts (fun a => (b.forAction a).first) b.capacity.first ∧
    b.capacity.first ≤ capacity ∧ ∀ a, (b.forAction a).first ≤ lifetime a := by
  have least {O : Type} (r : Band O) (n : Nat) (hit : r.accepts n) :
      r.accepts r.first ∧ r.first ≤ n := by
    cases h : r.stop <;> simp [Band.accepts,h] at hit ⊢ <;> omega
  obtain ⟨size,times⟩ := (b.accepts_iff ..).mp ok
  rw [b.accepts_iff]
  exact ⟨⟨(least _ _ size).1,fun a => (least _ _ (times a)).1⟩,
    (least _ _ size).2,fun a => (least _ _ (times a)).2⟩

private theorem run_eq (s : State S A) (inputs : Timeline Nat (Input A))
    (eq : recordFrom game lifetime capacity s inputs = recordFrom game other cap s inputs)
    (valid : (recordFrom game lifetime capacity s inputs).isSome) :
    (system game lifetime capacity).runFrom s inputs = (system game other cap).runFrom s inputs := by
  induction inputs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨trace,first⟩ := Option.isSome_iff_exists.mp valid
    have second := eq.symm.trans first
    rw [recordFrom] at first second
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
      at first second
    obtain ⟨out,h,ys,f,rfl⟩ := first
    obtain ⟨out',k,zs,g,same⟩ := second
    cases same
    have tail := ih _ (f.trans g.symm) (by rw [f]; rfl)
    rw [System.runFrom,System.runFrom,h,k]
    simp only [Option.bind_eq_bind,Option.bind_some,tail]

theorem profile_replay {inputs : Timeline Nat (Input A)} {b : Bounds A}
    (h : profile game lifetime capacity inputs = some b) (ok : b.accepts other cap) :
    (system game lifetime capacity).replay inputs = (system game other cap).replay inputs := by
  have spec := profile_spec game lifetime capacity inputs
  dsimp only at spec
  rw [h] at spec
  cases eq : recordFrom game lifetime capacity {game := game.initial} inputs <;> rw [eq] at spec
  · contradiction
  · exact run_eq game lifetime capacity other cap {game := game.initial} inputs
      (eq.trans (((spec other cap).mp ok).symm)) (by simp [eq])

inductive Setting (A : Type) where
  | capacity
  | lifetime (action : A)
  deriving DecidableEq, Repr

namespace Bounds
variable {L : Type} [DecidableEq A] (profiles : List (L × Bounds A))

private def label {O : Type} (name : L) (r : Band O) : Band L :=
  ⟨r.label,r.first,r.stop,name⟩

/-- Retain the recording label and the original range for every restriction. -/
def constraints : List (Setting A × Band L) :=
  profiles.flatMap fun (name,b) =>
    (.capacity,label name b.capacity) ::
      b.limits.map fun r => (.lifetime r.output,label name r)

private def value (times : A → Nat) (size : Nat) : Setting A → Nat
  | .capacity => size
  | .lifetime a => times a

omit [DecidableEq A] in
theorem constraints_iff (values : Setting A → Nat) :
    (∀ k r, (k,r) ∈ constraints profiles → r.accepts (values k)) ↔
      ∀ p ∈ profiles, p.2.accepts (fun a => values (.lifetime a)) (values .capacity) := by
  constructor
  · intro all p m
    obtain ⟨name,b⟩ := p
    rw [accepts,Bool.and_eq_true,List.all_eq_true]
    exact ⟨all .capacity (label name b.capacity) (List.mem_flatMap.mpr ⟨_,m,by simp⟩),
      fun r mr => all (.lifetime r.output) (label name r)
        (List.mem_flatMap.mpr ⟨_,m,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,mr,rfl⟩)⟩)⟩
  · intro all k r m
    obtain ⟨⟨name,b⟩,mem,h⟩ := List.mem_flatMap.mp m
    have ok := all _ mem
    rw [accepts,Bool.and_eq_true,List.all_eq_true] at ok
    rcases List.mem_cons.mp h with eq | rest
    · cases eq
      exact ok.1
    · obtain ⟨x,mx,eq⟩ := List.mem_map.mp rest
      cases eq
      exact ok.2 x mx

/-- Return the nearest simultaneous settings, or two disjoint restrictions
with the labels of the recordings that imposed them. -/
def tune (times : A → Nat) (size : Nat) :
    Except (Setting A × Band L × Band L) ((A → Nat) × Nat) :=
  (Band.fit (constraints profiles) (value times size)).map fun values =>
    (fun a => values (.lifetime a),values .capacity)

theorem tune_spec (times : A → Nat) (size : Nat) :
    let fits := fun f n => ∀ p ∈ profiles, p.2.accepts f n
    match tune profiles times size with
    | .error (k,r,s) =>
      (k,r) ∈ constraints profiles ∧ (k,s) ∈ constraints profiles ∧
      (∀ n, ¬ (r.accepts n ∧ s.accepts n)) ∧ ∀ f n, ¬ fits f n
    | .ok (f,n) => fits f n ∧ ∀ g m, fits g m →
      (m ≠ n → (n-size)+(size-n) < (m-size)+(size-m)) ∧
      ∀ a, g a ≠ f a → (f a-times a)+(times a-f a) < (g a-times a)+(times a-g a) := by
  intro fits
  have spec := Band.fit_spec (constraints profiles) (value times size)
  unfold tune
  cases h : Band.fit (constraints profiles) (value times size) <;> rw [h] at spec
  · rename_i issue
    obtain ⟨k,r,s⟩ := issue
    obtain ⟨first,second,bad⟩ := spec
    refine ⟨first,second,bad,?_⟩
    intro f n ok
    have all := (constraints_iff profiles (value f n)).mpr ok
    exact bad _ ⟨all _ _ first,all _ _ second⟩
  · rename_i settings
    refine ⟨(constraints_iff profiles settings).mp spec.1,?_⟩
    intro g m ok
    have all := (constraints_iff profiles (value g m)).mpr ok
    exact ⟨spec.2 .capacity m (all .capacity),
      fun a => spec.2 (.lifetime a) (g a) (all (.lifetime a))⟩

end Bounds
end Gamelib.InputBuffer
