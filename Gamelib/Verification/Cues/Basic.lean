import Gamelib.Core.Foundation.Types
import Gamelib.Presentation.Feedback.Plan

/-! Build response plans, number trigger occurrences and locate diagnostics. -/

namespace Gamelib

/-- The clock marks the last fully recorded tick. -/
structure CueRecording (E C I : Type) where
  through : Nat
  trace : Timeline Nat (Cue E C I)
  closed : Bool := false
  deriving Repr, DecidableEq

namespace CuePlan
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

def recordingIssues (r : CueRecording E C I) :=
  if r.closed then plan.issues r.through r.trace else plan.liveIssues r.through r.trace

end CuePlan

/-- One channel's response to a trigger kind. -/
structure CueResponse (C I : Type) where
  channel : C
  variants : List I
  delay : Interval Nat
  count : Interval Nat

/-- Choose response rules by trigger kind. Each occurrence supplies its own ID. -/
structure CueProgram (K C I : Type) where
  catalog : Catalog I C
  responses : K → List (CueResponse C I)

/-- Rule failures refer to the expected trigger. Output failures refer to the
cause claimed by the output, which may be absent from the trigger stream. -/
def CueIssue.cause? {I E : Type} (issue : CueIssue I)
    (rule output : Nat → Option E) : Option E :=
  match issue with
  | .variant i .. | .noVariants i | .unfinished i _ | .count i _ => rule i
  | .future i | .binding i _ | .unexpected i => output i

/-- Resolve a batch of diagnostics against the plan and trace that produced it.
Keep invalid indices as missing causes instead of dropping their diagnostics. -/
def CuePlan.locate {E C I : Type} (plan : CuePlan E C I)
    (trace : Timeline Nat (Cue E C I)) (issues : List (CueIssue I)) :=
  let rules := plan.rules.toArray
  let outputs := trace.toArray
  issues.map fun issue => (issue,issue.cause?
    (fun i => rules[i]?.map (·.trigger.event))
    (fun i => outputs[i]?.map (·.event.cause)))

theorem CuePlan.locate_eq {E C I : Type} (plan : CuePlan E C I)
    (trace : Timeline Nat (Cue E C I)) (issues : List (CueIssue I)) :
    plan.locate trace issues = issues.map fun issue => (issue,issue.cause?
      (fun i => plan.rules[i]?.map (·.trigger.event))
      (fun i => trace[i]?.map (·.event.cause))) := by
  simp [locate]

namespace CueProgram
variable {E K C I F : Type} (program : CueProgram K C I)

/-- Bind responses to the actual occurrence ID and tick, in trigger order. -/
def plan (triggers : Timeline Nat (E × K)) : CuePlan E C I where
  catalog := program.catalog
  rules := triggers.flatMap fun t =>
    (program.responses t.event.2).map fun r =>
      ⟨⟨t.atTime,t.event.1⟩,r.channel,r.variants,r.delay,r.count⟩

/-- Number signals before selection. The ID is the position in the unfiltered
stream, even if several signals have the same kind and timestamp. -/
def occurrences (select : F → Option K) (signals : Timeline Nat F) (start := 0) :
    Timeline Nat (Nat × K) :=
  (signals.zipIdx start).filterMap fun (s,i) =>
    (select s.event).map fun k => ⟨s.atTime,i,k⟩

theorem occurrences_append (select : F → Option K) (xs ys : Timeline Nat F) (start : Nat) :
    occurrences select (xs ++ ys) start =
      occurrences select xs start ++ occurrences select ys (start + xs.length) := by
  simp only [occurrences,List.zipIdx_append,List.filterMap_append]

theorem mem_occurrences (select : F → Option K) (signals : Timeline Nat F)
    (start t id : Nat) (kind : K) :
    ⟨t,id,kind⟩ ∈ occurrences select signals start ↔
      start ≤ id ∧ ∃ event, signals[id-start]? = some ⟨t,event⟩ ∧ select event = some kind := by
  simp only [occurrences,List.mem_filterMap,Prod.exists,List.mem_zipIdx_iff_le_and_getElem?_sub,
    Option.map_eq_some_iff,Timed.mk.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨time,event⟩,i,⟨le,atIndex⟩,k,ok,rfl,rfl,rfl⟩
    exact ⟨le,event,atIndex,ok⟩
  · rintro ⟨le,event,h,ok⟩
    exact ⟨⟨t,event⟩,id,⟨le,h⟩,kind,ok,rfl,rfl,rfl⟩

theorem occurrences_ordered (select : F → Option K) (signals : Timeline Nat F) (start : Nat) :
    ((occurrences select signals start).map (·.event.1)).Pairwise (· < ·) := by
  induction signals generalizing start with
  | nil => simp [occurrences]
  | cons s ss ih =>
    rw [show s :: ss = [s] ++ ss from rfl,occurrences_append,List.map_append]
    have small : ∀ i ∈ (occurrences select ss (start+1)).map (·.event.1), start < i := by
      intro i h
      obtain ⟨⟨t,j,k⟩,mem,rfl⟩ := List.mem_map.mp h
      exact ((mem_occurrences select ss (start+1) t j k).mp mem).1
    have one : (occurrences select [s] start).map (·.event.1) =
        if (select s.event).isSome then [start] else [] := by
      cases h : select s.event <;> simp [occurrences,List.zipIdx_cons,h]
    rw [one]
    split
    · exact List.pairwise_cons.mpr ⟨small,ih _⟩
    · exact ih _

/-- Generate cue rules whose trigger IDs refer to the original signal stream. -/
def planSignals (select : F → Option K) (signals : Timeline Nat F) (start := 0) :=
  program.plan (occurrences select signals start)

theorem planSignals_append (select : F → Option K) (xs ys : Timeline Nat F) (start : Nat) :
    (program.planSignals select (xs ++ ys) start).rules =
      (program.planSignals select xs start).rules ++
      (program.planSignals select ys (start + xs.length)).rules := by
  simp only [planSignals,occurrences_append,plan,List.flatMap_append]

end CueProgram
end Gamelib
