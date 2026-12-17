import Gamelib.Verification.LoopRoute.Basic
import Gamelib.Verification.Reachability.Search

/-! Find a shortest replay that exceeds a consecutive input limit. -/

namespace Gamelib

namespace System
variable {S A E : Type} (m : System S A E) (keep : S → A → Change S E → Bool)

private def consecutive : System (S × Nat) A Unit where
  initial := (m.initial,0)
  step current a := do
    let c ← m.step current.1 a
    return ⟨(c.state,if keep current.1 a c then current.2 + 1 else 0),[]⟩

private theorem count_setup (s t : S) (xs : List A) (n : Nat)
    (run : m.endpoint s xs = some t) :
    ∃ k, (m.consecutive keep).endpoint (s,n) xs = some (t,k) := by
  induction xs generalizing s n with
  | nil => simp [endpoint] at run; subst t; exact ⟨n,rfl⟩
  | cons a rest ih =>
    cases h : m.step s a with
    | none => simp [endpoint,h] at run
    | some c =>
      simp [endpoint,h] at run
      simp [endpoint,consecutive,h]
      exact ih _ _ run

private theorem count_run (s t : S) (xs : List A) (n : Nat)
    (run : (m.loopSteps keep).endpoint s xs = some t) :
    (m.consecutive keep).endpoint (s,n) xs = some (t,n + xs.length) := by
  induction xs generalizing s n with
  | nil => simp [endpoint] at run; subst t; rfl
  | cons a rest ih =>
    cases h : m.step s a with
    | none => simp [endpoint,loopSteps,h] at run
    | some c =>
      cases k : keep s a c with
      | false => simp [endpoint,loopSteps,h,Option.filter,k] at run
      | true =>
        have tail := ih c.state (n+1) (by simpa [endpoint,loopSteps,h,Option.filter,k] using run)
        simpa [endpoint,consecutive,h,k,Nat.add_assoc,Nat.add_comm 1] using tail

private theorem count_split (path : List A) (t : S) (n : Nat)
    (endAt : (m.consecutive keep).endpoint (m.initial,0) path = some (t,n)) :
    ∃ xs ys s, path = xs ++ ys ∧ n = ys.length ∧
      m.endpoint m.initial xs = some s ∧ (m.loopSteps keep).endpoint s ys = some t := by
  rw [← List.reverse_reverse path] at endAt ⊢
  generalize path.reverse = rev at endAt ⊢
  induction rev generalizing t n with
  | nil =>
    simp [endpoint] at endAt
    exact ⟨[],[],m.initial,rfl,endAt.2.symm,rfl,by simp [endpoint,endAt.1]⟩
  | cons a rev ih =>
    rw [List.reverse_cons] at endAt ⊢
    generalize rev.reverse = path at endAt ih ⊢
    rw [endpoint_append] at endAt
    cases prev : (m.consecutive keep).endpoint (m.initial,0) path with
    | none => simp [prev] at endAt
    | some p =>
      obtain ⟨u,d⟩ := p
      obtain ⟨xs,ys,s,rfl,rfl,start,run⟩ := ih _ _ prev
      rw [prev] at endAt
      cases h : m.step u a with
      | none => simp [endpoint,consecutive,h] at endAt
      | some c =>
        cases test : keep u a c <;> simp [endpoint,consecutive,h,test] at endAt
        · obtain ⟨rfl,rfl⟩ := endAt
          refine ⟨_,[],c.state,by rw [List.append_nil],rfl,?_,rfl⟩
          rw [endpoint_append,endpoint_append,start]
          simp [m.endpoint_of_loopSteps keep _ _ _ run,endpoint,h]
        · obtain ⟨rfl,rfl⟩ := endAt
          refine ⟨xs,ys ++ [a],s,List.append_assoc ..,by simp,start,?_⟩
          rw [endpoint_append,run]
          simp [endpoint,loopSteps,h,Option.filter,test]

variable [DecidableEq S] [Hashable S] (actions : List A)
variable [DecidableEq A]

/-- Find a shortest replay ending in more than cap consecutive qualifying
steps. The limit counts all inputs, including setup. -/
def findRunOver (cap limit : Nat) :=
  (m.consecutive keep).findRoute actions limit (fun p => cap < p.2)

theorem findRunOver_sound (cap limit : Nat) :
    RouteResult.Spec (m.ExceedsRun keep actions cap) limit
      (m.findRunOver keep actions cap limit) := by
  let tracker := m.consecutive keep
  have spec : RouteResult.Spec (tracker.Reaches actions (fun p => cap < p.2)) limit
      (m.findRunOver keep actions cap limit) := tracker.findRoute_sound rfl
  apply spec.transfer
  intro path
  constructor
  · rintro ⟨keys,out,run,over⟩
    have reached : tracker.endpoint tracker.initial path = some out.state := by
      rw [endpoint_eq,show tracker.runFrom tracker.initial path = some out from run]
      rfl
    obtain ⟨xs,ys,s,rfl,len,start,finish⟩ :=
      m.count_split keep path out.state.1 out.state.2 reached
    exact ⟨xs,ys,rfl,len ▸ of_decide_eq_true over,keys,s,_,start,finish⟩
  · rintro ⟨xs,ys,rfl,over,keys,s,t,start,finish⟩
    obtain ⟨n,first⟩ := m.count_setup keep _ _ _ 0 start
    have reached : tracker.endpoint tracker.initial (xs ++ ys) = some (t,n + ys.length) := by
      rw [endpoint_append,show tracker.endpoint tracker.initial xs = some (s,n) from first]
      exact m.count_run keep _ _ _ _ finish
    rw [endpoint_eq] at reached
    obtain ⟨out,replay,eq⟩ := Option.map_eq_some_iff.mp reached
    exact ⟨keys,out,replay,by simp [eq]; omega⟩

/-- A shortest witness ends on the first excess input. Its last cap + 1
inputs all qualify, and no shorter replay exceeds the cap. -/
theorem findRunOver_found {cap limit : Nat} {path : List A}
    (hit : m.findRunOver keep actions cap limit = .found path) :
    (∃ setup run, path = setup ++ run ∧ run.length = cap + 1 ∧ m.HasRun keep actions setup run) ∧
      ∀ shorter : List A, shorter.length < path.length → ¬m.ExceedsRun keep actions cap shorter := by
  have spec := m.findRunOver_sound keep actions cap limit
  rw [hit] at spec
  obtain ⟨⟨xs,ys,rfl,over,valid⟩,_,best⟩ := spec
  refine ⟨?_,fun shorter lt bad => Nat.not_le_of_lt lt (best shorter bad)⟩
  have bound : ys.length ≤ cap + 1 := by
    have shorter : m.ExceedsRun keep actions cap (xs ++ ys.take (cap+1)) :=
      ⟨xs,_,rfl,by simp; omega,valid.take m keep _⟩
    have le := best _ shorter
    simp at le
    omega
  exact ⟨xs,ys,rfl,by omega,valid⟩

theorem findRunOver_unreachable {cap limit : Nat}
    (clear : m.findRunOver keep actions cap limit = .unreachable)
    {setup run : List A} (ok : m.HasRun keep actions setup run) : run.length ≤ cap := by
  have spec := m.findRunOver_sound keep actions cap limit
  rw [clear] at spec
  exact Nat.le_of_not_gt fun over => spec _ ⟨setup,run,rfl,over,ok⟩

theorem findRunOver_cutoff {cap limit : Nat}
    (stop : m.findRunOver keep actions cap limit = .cutoff)
    {setup run : List A} (ok : m.HasRun keep actions setup run)
    (short : setup.length + run.length ≤ limit) : run.length ≤ cap := by
  have spec := m.findRunOver_sound keep actions cap limit
  rw [stop] at spec
  apply Nat.le_of_not_gt
  intro over
  have long := spec _ ⟨setup,run,rfl,over,ok⟩
  simp at long
  omega

end System
end Gamelib
