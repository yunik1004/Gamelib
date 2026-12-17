import Gamelib.Verification.Reachability.Search
import Gamelib.Verification.Response
import Gamelib.Interaction.Remap

namespace Gamelib.Binding
variable {C I K A S E M F : Type} (source : Binding C I A) (target : Binding C K A)
  (game : System S A E) (context : S → C) (keys : List K) (policy : System M K F)

/-- The target can execute the same actions while its key sequence obeys the policy. -/
def CanFollow (xs : List I) : Prop :=
  ∃ ys, (∀ k ∈ ys, k ∈ keys) ∧ source.Matches target game context game.initial xs ys ∧
    ∃ out, policy.replay ys = some out

def PolicyGap (inputs xs : List I) : Prop :=
  (∀ i ∈ xs, i ∈ inputs) ∧
  (∃ out, (source.controller game context).replay xs = some out) ∧
  ¬ source.CanFollow target game context keys policy xs

variable [DecidableEq A] [DecidableEq M]

private def advance (c : C) (action : Option A) (states : List M) : List M :=
  (keys.flatMap fun k =>
    if target.resolve c k == action then
      states.filterMap fun m => (policy.step m k).map Change.state
    else []).eraseDups

private theorem advance_iff (c : C) (a : A) (ms : List M) (t : M) :
    t ∈ target.advance keys policy c (some a) ms ↔
      ∃ k ∈ keys, target.resolve c k = some a ∧
        ∃ m ∈ ms, ∃ out, policy.step m k = some out ∧ out.state = t := by
  simp [advance,List.mem_filterMap,Option.map_eq_some_iff]

-- The game follows the source. Each surviving policy state represents at least
-- one translation of the entire prefix, independent of which keys led to it.
private def monitor : System (S × List M) I Empty where
  initial := (game.initial,[policy.initial])
  step p i := ((source.controller game context).step p.1 i).map fun out =>
    let c := context p.1
    ⟨(out.state,target.advance keys policy c (source.resolve c i) p.2),[]⟩

private def followsFrom (s : S) (ms : List M) (xs : List I) :=
  ∃ ys, (∀ k ∈ ys, k ∈ keys) ∧ source.Matches target game context s xs ys ∧
    ∃ m ∈ ms, ∃ t, policy.endpoint m ys = some t

private theorem follows_cons {s : S} {i : I} {xs : List I} {a : A} {out : Change S E}
    (old : source.resolve (context s) i = some a) (step : game.step s a = some out)
    (ms : List M) :
    source.followsFrom target game context keys policy s ms (i :: xs) ↔
    source.followsFrom target game context keys policy out.state
      (target.advance keys policy (context s) (some a) ms) xs := by
  constructor
  · rintro ⟨_,allowed,actions,m,mem,t,run⟩
    cases actions with
    | @cons _ _ k b next _ ys resolve bound move tail =>
      rw [old] at resolve
      cases resolve
      rw [step] at move
      cases move
      obtain ⟨use,more⟩ := List.forall_mem_cons.mp allowed
      rw [System.endpoint] at run
      split at run
      · contradiction
      rename_i result hit
      exact ⟨ys,more,tail,result.state,(target.advance_iff ..).mpr
        ⟨k,use,bound,m,mem,result,hit,rfl⟩,t,run⟩
  · rintro ⟨ys,allowed,actions,p,mem,t,run⟩
    obtain ⟨k,use,bound,m,prior,result,hit,rfl⟩ := (target.advance_iff ..).mp mem
    exact ⟨k :: ys,List.forall_mem_cons.mpr ⟨use,allowed⟩,.cons old bound step actions,
      m,prior,t,by simp [System.endpoint,hit,run]⟩

private theorem blocked (s : S) (ms : List M) (xs : List I) :
    (∃ t, (source.monitor target game context keys policy).endpoint (s,ms) xs = some (t,[])) ↔
    (∃ t, (source.controller game context).endpoint s xs = some t) ∧
      ¬ source.followsFrom target game context keys policy s ms xs := by
  induction xs generalizing s ms with
  | nil =>
    have empty : source.followsFrom target game context keys policy s ms [] ↔ ms ≠ [] := by
      constructor
      · rintro ⟨_,_,_,m,mem,_⟩ rfl
        contradiction
      · intro ne
        obtain ⟨m,mem⟩ := List.exists_mem_of_ne_nil _ ne
        exact ⟨[],by simp,.nil s,m,mem,m,rfl⟩
    simp [System.endpoint,empty]
  | cons i xs ih =>
    cases move : (source.controller game context).step s i with
    | none => simp [System.endpoint,monitor,move]
    | some out =>
      obtain ⟨a,old,step⟩ : ∃ a, source.resolve (context s) i = some a ∧
          game.step s a = some out := by
        simpa [controller,bind,Option.bind_eq_some_iff] using move
      rw [source.follows_cons target game context keys policy old step ms]
      simpa only [System.endpoint,monitor,move,Option.map_some,old] using
        ih out.state (target.advance keys policy (context s) (some a) ms)

section Search
variable [BEq S] [Hashable S] [Hashable M] [DecidableEq I]

/-- Find a shortest accepted source recording that no policy-compliant target sequence
can reproduce. Policy transitions consume target keys, including the first key. -/
def findPolicyGap (inputs : List I) (limit : Nat) :=
  (source.monitor target game context keys policy).findRoute inputs limit (fun p => p.2.isEmpty)

theorem findPolicyGap_sound [LawfulBEq S] {inputs : List I} {limit : Nat} {result : RouteResult I}
    (hit : source.findPolicyGap target game context keys policy inputs limit = result) :
    RouteResult.Spec (source.PolicyGap target game context keys policy inputs) limit result := by
  have cert := (source.monitor target game context keys policy).findRoute_sound
    (actions := inputs) (limit := limit) (goal := fun p => p.2.isEmpty) hit
  apply RouteResult.Spec.transfer cert
  intro xs
  have iff := source.blocked target game context keys policy game.initial [policy.initial] xs
  simp only [System.endpoint_eq,followsFrom,Option.map_eq_some_iff,List.mem_singleton] at iff
  simp [System.Reaches,System.replay,PolicyGap,CanFollow,monitor] at iff ⊢
  intro _
  constructor
  · rintro ⟨out,run,empty⟩
    obtain ⟨⟨_,p,ok,_⟩,lost⟩ := iff.mp ⟨out.state.1,out,run,Prod.ext rfl empty⟩
    exact ⟨⟨p,ok⟩,lost⟩
  · rintro ⟨⟨out,run⟩,lost⟩
    obtain ⟨_,p,ok,eq⟩ := iff.mpr ⟨⟨_,out,run,rfl⟩,lost⟩
    exact ⟨p,ok,congrArg Prod.snd eq⟩

/-- Exhaustive coverage supplies a policy-compliant replay with the same final game
state and ordered signals for every accepted recording over the supplied inputs. -/
theorem replay_of_no_policy_gap [LawfulBEq S] {inputs xs : List I} {limit : Nat}
    (hit : source.findPolicyGap target game context keys policy inputs limit = .unreachable)
    (allowed : ∀ i ∈ xs, i ∈ inputs) {out : Change S E}
    (run : (source.controller game context).replay xs = some out) :
    ∃ ys, (∀ k ∈ ys, k ∈ keys) ∧ source.Matches target game context game.initial xs ys ∧
      (target.controller game context).replay ys = some out ∧ (policy.replay ys).isSome := by
  have cert := source.findPolicyGap_sound target game context keys policy hit
  have can : source.CanFollow target game context keys policy xs :=
    Classical.byContradiction fun no => cert xs ⟨allowed,⟨out,run⟩,no⟩
  obtain ⟨ys,used,steps,final,accepted⟩ := can
  obtain ⟨next,left,right⟩ := steps.run
  have eq : next = out := Option.some.inj (left.symm.trans run)
  exact ⟨ys,used,steps,eq ▸ right,by simp [accepted]⟩

section Transitions
variable (cost : Option K → K → Option Nat)

/-- Enforce forbidden key transitions without imposing a cap on the sum of costs. -/
def transitionPolicy : System (Option K) K Empty where
  initial := none
  step prev k := (cost prev k).map fun _ => ⟨some k,[]⟩

private theorem transition_run (prev : Option K) (ys : List K) :
    (∃ out, (transitionPolicy cost).runFrom prev ys = some out) ↔
      ∃ n, Assignment.pathCost cost prev ys = some n := by
  induction ys generalizing prev with
  | nil => simp [System.runFrom,Assignment.pathCost]
  | cons k rest ih =>
    rw [System.runFrom,Assignment.pathCost]
    cases h : cost prev k with
    | none => simp [transitionPolicy,h]
    | some n =>
      have tail := ih (some k)
      simp [transitionPolicy,h,Option.bind_eq_some_iff] at tail ⊢
      rw [tail]
      exact ⟨fun ⟨a,h⟩ => ⟨_,a,h,rfl⟩,fun ⟨_,a,h,_⟩ => ⟨a,h⟩⟩

omit [BEq S] [Hashable S] [DecidableEq I] in
theorem canFollow_transitions (xs : List I) :
    source.CanFollow target game context keys (transitionPolicy cost) xs ↔
      (source.remapCheapest target game context keys cost xs).isSome := by
  have spec := source.remapCheapest_spec target game context keys cost xs
  cases h : source.remapCheapest target game context keys cost xs <;> rw [h] at spec
  · apply iff_of_false _ (by simp)
    rintro ⟨ys,allowed,actions,run⟩
    obtain ⟨n,paid⟩ := (transition_run cost none ys).mp run
    rw [spec ys ⟨allowed,actions⟩] at paid
    contradiction
  · rename_i pair
    obtain ⟨ys,n⟩ := pair
    exact iff_of_true ⟨ys,spec.1.1,spec.1.2,(transition_run cost none ys).mpr ⟨n,spec.2.1⟩⟩ rfl

/-- Reject forbidden transitions and presses that exceed the remaining effort budget. -/
def effortPolicy (budget : Nat) : System (Option K × Nat) K Empty where
  initial := (none,budget)
  step p k := do
    let n ← cost p.1 k
    if n ≤ p.2 then some ⟨(some k,p.2-n),[]⟩ else none

private theorem effort_run (prev : Option K) (budget left : Nat) (ys : List K) :
    (∃ out, (effortPolicy cost budget).runFrom (prev,left) ys = some out) ↔
      ∃ n, Assignment.pathCost cost prev ys = some n ∧ n ≤ left := by
  induction ys generalizing prev left with
  | nil => simp [System.runFrom,Assignment.pathCost]
  | cons k rest ih =>
    rw [System.runFrom,Assignment.pathCost]
    cases h : cost prev k with
    | none => simp [effortPolicy,h]
    | some n =>
      by_cases ok : n ≤ left
      · have tail := ih (some k) (left-n)
        simp [effortPolicy,h,ok,Option.bind_eq_some_iff] at tail ⊢
        rw [tail]
        constructor
        · rintro ⟨m,eq,le⟩
          exact ⟨_,⟨m,eq,rfl⟩,by omega⟩
        · rintro ⟨_,⟨m,eq,rfl⟩,le⟩
          exact ⟨m,eq,by omega⟩
      · simp [effortPolicy,h,ok,Option.bind_eq_some_iff]
        grind

omit [BEq S] [Hashable S] [DecidableEq I] in
theorem canFollow_effort (budget : Nat) (xs : List I) :
    source.CanFollow target game context keys (effortPolicy cost budget) xs ↔
      (source.remapCheapest target game context keys cost xs).any (fun p => p.2 ≤ budget) := by
  have spec := source.remapCheapest_spec target game context keys cost xs
  cases h : source.remapCheapest target game context keys cost xs <;> rw [h] at spec
  · apply iff_of_false _ (by simp)
    rintro ⟨ys,allowed,actions,run⟩
    obtain ⟨n,paid,_⟩ := (effort_run cost none budget budget ys).mp run
    rw [spec ys ⟨allowed,actions⟩] at paid
    contradiction
  · rename_i pair
    obtain ⟨ys,n⟩ := pair
    simp only [Option.any_some,decide_eq_true_eq]
    constructor
    · rintro ⟨zs,allowed,actions,run⟩
      obtain ⟨m,paid,le⟩ := (effort_run cost none budget budget zs).mp run
      exact Nat.le_trans (spec.2.2 zs m ⟨allowed,actions⟩ paid) le
    · exact fun le => ⟨ys,spec.1.1,spec.1.2,
        (effort_run cost none budget budget ys).mpr ⟨n,spec.2.1,le⟩⟩

end Transitions
end Search
/-- Choose one key immediately, retaining only the current game and policy states. -/
def live (inputs : List I) : ResponseGame (S × M) I K where
  inputs := inputs
  keys := keys
  enabled p i := ((source.controller game context).step p.1 i).isSome
  step p i k := do
    let a ← source.resolve (context p.1) i
    let out ← game.step p.1 a
    if target.resolve (context p.1) k == some a then
      let next ← policy.step p.2 k
      return (out.state,next.state)
    else none

variable [DecidableEq S] [DecidableEq I]

/-- Running the online replies preserves actions and game effects, and each key
is accepted by the policy. Future source inputs do not enter the reply function. -/
theorem live_replay {inputs xs : List I} {safe : List (S × M)}
    (ok : (source.live target game context keys policy inputs).Safe (· ∈ safe))
    {s : S} {m : M} (mem : (s,m) ∈ safe)
    (allowed : ∀ i ∈ xs, i ∈ inputs) {out : Change S E}
    (run : (source.controller game context).runFrom s xs = some out) :
    ∃ ys t, (source.live target game context keys policy inputs).respond safe (s,m) xs =
        some (ys,(out.state,t)) ∧
      (out.state,t) ∈ safe ∧ (∀ k ∈ ys, k ∈ keys) ∧
      source.Matches target game context s xs ys ∧
      (target.controller game context).runFrom s ys = some out ∧
      policy.endpoint m ys = some t := by
  let g := source.live target game context keys policy inputs
  induction xs generalizing s m out with
  | nil =>
    simp [System.runFrom] at run
    subst out
    exact ⟨[],m,rfl,mem,by simp,.nil s,rfl,rfl⟩
  | cons i xs ih =>
    obtain ⟨use,more⟩ := List.forall_mem_cons.mp allowed
    rw [System.runFrom] at run
    cases first : (source.controller game context).step s i with
    | none => simp [first] at run
    | some change =>
      obtain ⟨a,old,move⟩ : ∃ a, source.resolve (context s) i = some a ∧
          game.step s a = some change := by
        simpa [controller,bind,Option.bind_eq_some_iff] using first
      obtain ⟨k,key,⟨u,v⟩,reply,step,keep⟩ := g.reply_exists ok mem (i := i) use
        (by simp [g,live,first])
      cases next : policy.step m k with
      | none => simp [g,live,old,next] at step
      | some result =>
        simp [g,live,old,move,next] at step
        obtain ⟨bound,rfl,rfl⟩ := step
        cases tail : (source.controller game context).runFrom change.state xs with
        | none => simp [first,tail] at run
        | some rest =>
          simp [first,tail] at run
          subst out
          obtain ⟨ys,t,seq,last,used,matchTail,replay,finish⟩ := ih keep more tail
          refine ⟨k :: ys,t,?_,last,List.forall_mem_cons.mpr ⟨key,used⟩,
            .cons old bound move matchTail,?_,by simp [System.endpoint,next,finish]⟩
          · rw [ResponseGame.respond,reply]
            simp [seq]
          · have head : (target.controller game context).step s k = some change := by
              simp [controller,bound,move]
            simp [System.runFrom,head,replay]

/-- A ready controller handles every accepted recording, even if the exploration
limit was shorter than that recording. -/
theorem synthesized_replay [Hashable S] [Hashable M] {inputs xs : List I} {safe : List (S × M)}
    {limit : Nat}
    (hit : (source.live target game context keys policy inputs).synthesize
      (game.initial,policy.initial) limit = .ready safe)
    (allowed : ∀ i ∈ xs, i ∈ inputs) {out : Change S E}
    (run : (source.controller game context).replay xs = some out) :
    ∃ ys t, (source.live target game context keys policy inputs).respond safe
        (game.initial,policy.initial) xs = some (ys,(out.state,t)) ∧
      (out.state,t) ∈ safe ∧ (∀ k ∈ ys, k ∈ keys) ∧
      source.Matches target game context game.initial xs ys ∧
      (target.controller game context).replay ys = some out ∧
      policy.endpoint policy.initial ys = some t := by
  have spec := (source.live target game context keys policy inputs).synthesize_spec
    (game.initial,policy.initial) limit
  rw [hit] at spec
  exact source.live_replay target game context keys policy spec.2.1 spec.1 allowed run

end Gamelib.Binding
