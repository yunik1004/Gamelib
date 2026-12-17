import Gamelib.Simulation.Dynamics.Basic

/-! Validate recorded loops and qualifying runs without exploring the state space. -/

namespace Gamelib

namespace System
variable {S A E : Type} (m : System S A E) (keep : S → A → Change S E → Bool)

/-- Restrict the steps allowed during the repeated part of a replay. -/
def loopSteps : System S A E :=
  {m with step := fun s a => (m.step s a).filter (keep s a)}

def Loops (actions setup loop : List A) : Prop :=
  (∀ a ∈ setup ++ loop, a ∈ actions) ∧ loop ≠ [] ∧
    ∃ s, m.endpoint m.initial setup = some s ∧ (m.loopSteps keep).endpoint s loop = some s

theorem endpoint_of_loopSteps (s t : S) (xs : List A)
    (ok : (m.loopSteps keep).endpoint s xs = some t) : m.endpoint s xs = some t := by
  induction xs generalizing s with
  | nil => exact ok
  | cons a rest ih =>
    cases h : m.step s a with
    | none => simp [endpoint,loopSteps,h] at ok
    | some c =>
      cases k : keep s a c <;> simp [endpoint,loopSteps,h,Option.filter,k] at ok ⊢
      exact ih _ ok

/-- An unrestricted setup followed by consecutive steps satisfying keep. -/
def HasRun (actions setup run : List A) : Prop :=
  (∀ a ∈ setup ++ run, a ∈ actions) ∧
    ∃ s t, m.endpoint m.initial setup = some s ∧ (m.loopSteps keep).endpoint s run = some t

/-- The replay ends with more than the permitted number of consecutive
qualifying inputs. Earlier nonqualifying steps reset the counter. -/
def ExceedsRun (actions : List A) (cap : Nat) (path : List A) : Prop :=
  ∃ setup run, path = setup ++ run ∧ cap < run.length ∧ m.HasRun keep actions setup run

/-- Any prefix of a qualifying run still qualifies after the same setup. -/
theorem HasRun.take {actions setup run : List A} (h : m.HasRun keep actions setup run) (n : Nat) :
    m.HasRun keep actions setup (run.take n) := by
  obtain ⟨keys,s,t,start,finish⟩ := h
  rw [← List.take_append_drop n run,endpoint_append] at finish
  obtain ⟨u,sub,_⟩ := Option.bind_eq_some_iff.mp finish
  refine ⟨?_,s,u,start,sub⟩
  intro a mem
  apply keys
  rcases List.mem_append.mp mem with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_of_mem_take h)

private theorem repeat_endpoint {s : S} {loop : List A}
    (cycle : (m.loopSteps keep).endpoint s loop = some s) (n : Nat) :
    (m.loopSteps keep).endpoint s (List.replicate n loop).flatten = some s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,endpoint_append,cycle]
    exact ih

theorem Loops.repeatable {actions setup loop : List A} (h : m.Loops keep actions setup loop)
    (n : Nat) :
    m.endpoint m.initial (setup ++ (List.replicate n loop).flatten) = m.endpoint m.initial setup := by
  obtain ⟨s,start,cycle⟩ := h.2.2
  rw [endpoint_append,start]
  exact m.endpoint_of_loopSteps keep _ _ _ (m.repeat_endpoint keep cycle n)

/-- Repeating a checked loop preserves the step predicate on every copy. -/
theorem Loops.repeatRun {actions setup loop : List A} (h : m.Loops keep actions setup loop)
    (n : Nat) : m.HasRun keep actions setup (List.replicate n loop).flatten := by
  obtain ⟨allowed,_,s,start,cycle⟩ := h
  refine ⟨?_,s,s,start,m.repeat_endpoint keep cycle n⟩
  intro a mem
  apply allowed
  rcases List.mem_append.mp mem with left | right
  · exact List.mem_append_left _ left
  · obtain ⟨xs,copies,key⟩ := List.mem_flatten.mp right
    exact List.mem_append_right _ (List.eq_of_mem_replicate copies ▸ key)

theorem Loops.arbitrarilyLong {actions setup loop : List A}
    (h : m.Loops keep actions setup loop) (n : Nat) :
    ∃ run, m.HasRun keep actions setup run ∧ n ≤ run.length := by
  refine ⟨_,h.repeatRun m keep n,?_⟩
  have pos := List.length_pos_iff.mpr h.2.1
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.length_append]
    omega

/-- A qualifying run may end partway through the last repetition. -/
theorem Loops.exactRun {actions setup loop : List A}
    (h : m.Loops keep actions setup loop) (n : Nat) :
    ∃ run, m.HasRun keep actions setup run ∧ run.length = n := by
  obtain ⟨run,ok,le⟩ := h.arbitrarilyLong m keep n
  exact ⟨_,ok.take m keep n,by simp [Nat.min_eq_left le]⟩

/-- A repeatable loop witnesses a violation of every finite cap.
The replay includes the setup and exactly one more qualifying input than the cap. -/
theorem Loops.exceedsRun {actions setup loop : List A}
    (h : m.Loops keep actions setup loop) (cap : Nat) :
    ∃ path, m.ExceedsRun keep actions cap path ∧ path.length = setup.length + cap + 1 := by
  obtain ⟨run,ok,len⟩ := h.exactRun m keep (cap+1)
  exact ⟨setup ++ run,⟨setup,run,rfl,by omega,ok⟩,by simp [len,Nat.add_assoc]⟩

private def runEndpoints? [DecidableEq A] (actions setup run : List A) : Option (S × S) := do
  guard (setup.all (actions.contains ·) && run.all (actions.contains ·))
  let s ← m.endpoint m.initial setup
  let t ← (m.loopSteps keep).endpoint s run
  return (s,t)

variable [DecidableEq A] (actions setup : List A)

private theorem runEndpoints_some (run : List A) (s t : S) :
    m.runEndpoints? keep actions setup run = some (s,t) ↔
      (∀ a ∈ setup ++ run, a ∈ actions) ∧
      m.endpoint m.initial setup = some s ∧ (m.loopSteps keep).endpoint s run = some t := by
  simp [runEndpoints?,guard,Option.bind_eq_some_iff,List.all_eq_true]
  grind

/-- Check a recorded setup and run. Only the run must satisfy the predicate.
An empty run is valid after any accepted setup over the listed inputs. -/
def checkRun (run : List A) : Bool :=
  (m.runEndpoints? keep actions setup run).isSome

theorem checkRun_iff (run : List A) :
    m.checkRun keep actions setup run ↔ m.HasRun keep actions setup run := by
  simp only [checkRun,Option.isSome_iff_exists,Prod.exists,runEndpoints_some,HasRun]
  grind

variable [DecidableEq S]

/-- Check that a nonempty qualifying run returns to the state after setup.
The setup may use any accepted transition over the listed inputs. -/
def checkLoop (loop : List A) : Bool :=
  !loop.isEmpty && (m.runEndpoints? keep actions setup loop).any fun (s,t) => s == t

theorem checkLoop_iff (loop : List A) :
    m.checkLoop keep actions setup loop ↔ m.Loops keep actions setup loop := by
  simp [checkLoop,Option.any_eq_true,runEndpoints_some,Loops]
  grind

end System
end Gamelib
