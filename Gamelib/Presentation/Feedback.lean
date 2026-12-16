import Gamelib.Time.Schedule
import Gamelib.Presentation.Representation

/-!
# Check responses to game events

A cue identifies its triggering occurrence, output channel and asset.
Use `Gamelib.CuePlan.issues` to find missing bindings, timing failures and
unexpected outputs. A recording can satisfy several overlapping rules with
one cue. Give repeated triggers distinct occurrence IDs when each one needs
a separate response.
-/

namespace Gamelib

/-- An asset can support more than one channel. Duplicate IDs remain ambiguous. -/
structure Catalog (Id Channel : Type) where
  entries : List (Id × List Channel)

inductive BindingIssue where
  | missing | ambiguous | wrongChannel
  deriving DecidableEq, Repr

variable {I C E : Type} [DecidableEq I] [DecidableEq C]

/-- Resolve all rows for a single asset ID. Duplicate rows remain ambiguous. -/
def Catalog.resolve (rows : List (I × List C)) (channel : C) : Option BindingIssue :=
  match rows with
  | [] => some .missing
  | [(_, channels)] => if channels.contains channel then none else some .wrongChannel
  | _ => some .ambiguous

def Catalog.issue (catalog : Catalog I C) (key : I) (channel : C) : Option BindingIssue :=
  Catalog.resolve (catalog.entries.filter (·.1 == key)) channel

/-- A response to one trigger occurrence. Use distinct occurrence IDs for repeated inputs. -/
structure Cue (Event Channel Id : Type) where
  cause : Event
  channel : Channel
  asset : Id
  deriving DecidableEq, Repr

/-- Count accepted variants within an inclusive delay range. A maximum of zero forbids a cue. -/
structure CueRule (Event Channel Id : Type) where
  trigger : Timed Nat Event
  channel : Channel
  variants : List Id
  delay : Interval Nat
  count : Interval Nat

namespace CueRule
variable [DecidableEq E] (r : CueRule E C I)

def accepts (c : Timed Nat (Cue E C I)) : Bool :=
  c.event.cause == r.trigger.event && c.event.channel == r.channel &&
  r.variants.contains c.event.asset && r.trigger.atTime ≤ c.atTime &&
  decide (r.delay.contains (c.atTime - r.trigger.atTime))

def satisfied (trace : Timeline Nat (Cue E C I)) : Bool :=
  decide (r.count.contains (trace.countP r.accepts))

theorem satisfied_iff (trace : Timeline Nat (Cue E C I)) :
    r.satisfied trace = true ↔
      r.count.first ≤ trace.countP r.accepts ∧ trace.countP r.accepts ≤ r.count.last := by
  simp [satisfied, Interval.contains]

/-- Every response counted by the narrower rule also counts against the broader cap. -/
def exceeds (cap : CueRule E C I) : Bool :=
  r.trigger.event == cap.trigger.event && r.trigger.atTime == cap.trigger.atTime &&
  r.channel == cap.channel && r.variants.all cap.variants.contains &&
  cap.delay.first ≤ r.delay.first && r.delay.last ≤ cap.delay.last &&
  cap.count.last < r.count.first

def conflicts (s : CueRule E C I) : Bool := r.exceeds s || s.exceeds r

private theorem exceeds_impossible (s : CueRule E C I) (h : r.exceeds s = true)
    (trace : Timeline Nat (Cue E C I)) (hr : r.satisfied trace = true)
    (hs : s.satisfied trace = true) : False := by
  simp [exceeds] at h
  obtain ⟨⟨⟨⟨⟨⟨e,t⟩,c⟩,v⟩,a⟩,b⟩,limit⟩ := h
  have le : trace.countP r.accepts ≤ trace.countP s.accepts := by
    apply List.countP_mono_left
    intro x _ hx
    simp [accepts, Interval.contains, e, t, c] at hx ⊢
    obtain ⟨⟨⟨⟨event,channel⟩,member⟩,time⟩,lo,hi⟩ := hx
    exact ⟨⟨⟨⟨event,channel⟩,v _ member⟩,time⟩,by omega,by omega⟩
  rw [satisfied_iff] at hr hs
  omega

theorem incompatible (s : CueRule E C I) (h : r.conflicts s = true)
    (trace : Timeline Nat (Cue E C I)) (hr : r.satisfied trace = true) :
    s.satisfied trace = false := by
  apply Bool.eq_false_iff.mpr
  intro hs
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact r.exceeds_impossible s h trace hr hs
  · exact s.exceeds_impossible r h trace hs hr

end CueRule

/-- The same tick unit applies to the file duration and both loop points. -/
def Audio.loopFits (duration first stop : Nat) : Bool :=
  first < stop && stop ≤ duration

/-- Validate loop points from clip metadata before mapping local ticks. -/
def Audio.loopWindow? (duration first stop : Nat) : Option Window :=
  if h : first < stop ∧ stop ≤ duration then some ⟨first,stop,h.1⟩ else none

theorem Audio.loopWindow_valid (duration first stop : Nat) :
    (loopWindow? duration first stop).isSome = loopFits duration first stop := by
  unfold loopWindow? loopFits
  split <;> simp_all

theorem Audio.loopWindow_bounds {duration first stop : Nat} {w : Window}
    (ok : loopWindow? duration first stop = some w) :
    w.start = first ∧ w.stop = stop ∧ ∀ t, w.loopTick t < duration := by
  unfold loopWindow? at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨rfl,rfl,fun t => Nat.lt_of_lt_of_le (Window.loopTick_lt _ t) h.2⟩
  contradiction

/-- Measure the final display string using the caller's font, code point or cell metric. -/
def textFits (measure : String → Nat) (limit : Nat) (value : String) : Bool :=
  measure value ≤ limit

end Gamelib

namespace Gamelib.Animation
variable {P : Type}

/-- Count entries into a visible state. Holding that state across frames counts once. -/
def pulses (clip : Animation Nat P) (visible : P → Bool) : Nat :=
  let states := clip.frames.map (visible ·.event)
  ((false :: states).zip states).countP fun (before,after) => !before && after

/-- Full clips begin at tick zero, with distinct keys strictly before the end. -/
def fits (clip : Animation Nat P) (duration frameCount : Nat) : Bool :=
  let times := clip.frames.map Timed.atTime
  times.length == frameCount && times.head? == some 0 &&
    (times.zip (times.drop 1)).all (fun (a,b) => a < b) && times.all (· < duration)

end Gamelib.Animation

namespace Gamelib

inductive CueIssue (I : Type) where
  | variant (rule : Nat) (asset : I) (reason : BindingIssue)
  | noVariants (rule : Nat)
  | unfinished (rule deadline : Nat)
  | count (rule actual : Nat)
  | future (event : Nat)
  | binding (event : Nat) (reason : BindingIssue)
  | unexpected (event : Nat)
  deriving DecidableEq, Repr

/-- The asset catalog and the response rules for one recording. -/
structure CuePlan (E C I : Type) where
  catalog : Catalog I C
  rules : List (CueRule E C I)

namespace CuePlan
variable {E C I : Type} [DecidableEq E] [DecidableEq C] [DecidableEq I]
  (plan : CuePlan E C I)

/-- Check the bindings of distinct variants and reject an empty required set. -/
def variantIssues (lookup : I → C → Option BindingIssue)
    (r : CueRule E C I) (i : Nat) : List (CueIssue I) :=
  let variants := r.variants.eraseDups.filterMap fun v =>
    (lookup v r.channel).map (.variant i v ·)
  let empty := if r.variants.isEmpty && r.count.first > 0 then [CueIssue.noVariants i] else []
  variants ++ empty

def checkRule (lookup : I → C → Option BindingIssue) (through : Nat)
    (trace : Timeline Nat (Cue E C I))
    (r : CueRule E C I) (i : Nat) : List (CueIssue I) :=
  let deadline := r.trigger.atTime + r.delay.last
  let n := trace.countP r.accepts
  variantIssues lookup r i ++ (if deadline > through then [.unfinished i deadline]
    else if r.count.contains n then [] else [.count i n])

def checkEvent (lookup : I → C → Option BindingIssue) (rules : List (CueRule E C I))
    (through : Nat) (c : Timed Nat (Cue E C I)) (i : Nat) :
    List (CueIssue I) :=
  (if through < c.atTime then [.future i] else []) ++
  ((lookup c.event.asset c.event.channel).map (.binding i ·)).toList ++
  (if rules.any (fun r => r.accepts c) then [] else [.unexpected i])

def checkLiveRule (lookup : I → C → Option BindingIssue) (through : Nat)
    (trace : Timeline Nat (Cue E C I))
    (r : CueRule E C I) (i : Nat) : List (CueIssue I) :=
  if r.trigger.atTime + r.delay.last ≤ through then checkRule lookup through trace r i
  else
    let n := trace.countP r.accepts
    variantIssues lookup r i ++ (if n > r.count.last then [.count i n] else [])

def ruleIssues (through : Nat) (trace : Timeline Nat (Cue E C I))
    (r : CueRule E C I) (i : Nat) := checkRule plan.catalog.issue through trace r i

def eventIssues (through : Nat) (c : Timed Nat (Cue E C I)) (i : Nat) :=
  checkEvent plan.catalog.issue plan.rules through c i

def liveRuleIssues (through : Nat) (trace : Timeline Nat (Cue E C I))
    (r : CueRule E C I) (i : Nat) := checkLiveRule plan.catalog.issue through trace r i

/-- Validate a closed recording. Rule and event indices refer to the original lists. -/
def issues (through : Nat) (trace : Timeline Nat (Cue E C I)) : List (CueIssue I) :=
  (plan.rules.zipIdx.flatMap fun (r,i) => plan.ruleIssues through trace r i) ++
  (trace.zipIdx.flatMap fun (c,i) => plan.eventIssues through c i)

/-- Check all declared alternatives, count windows and every output occurrence. -/
def accepts (through : Nat) (trace : Timeline Nat (Cue E C I)) :=
  plan.rules.all (fun r => r.trigger.atTime + r.delay.last ≤ through &&
    r.variants.all (fun v => (plan.catalog.issue v r.channel).isNone) && r.satisfied trace) &&
    trace.all (fun c => c.atTime ≤ through && plan.rules.any (fun r => r.accepts c))

theorem accepts_iff (through : Nat) (trace : Timeline Nat (Cue E C I)) :
    plan.accepts through trace ↔
      (∀ r ∈ plan.rules, r.trigger.atTime + r.delay.last ≤ through ∧
        (∀ v ∈ r.variants, plan.catalog.issue v r.channel = none) ∧ r.satisfied trace) ∧
      ∀ c ∈ trace, c.atTime ≤ through ∧ ∃ r ∈ plan.rules, r.accepts c := by
  simp [accepts,List.any_eq_true,and_assoc]

/-- Every output in an accepted recording has an unambiguous asset binding
for its channel. -/
theorem bound {through : Nat} {trace : Timeline Nat (Cue E C I)}
    (h : plan.accepts through trace) (c : Timed Nat (Cue E C I)) (hc : c ∈ trace) :
    plan.catalog.issue c.event.asset c.event.channel = none := by
  obtain ⟨rules,events⟩ := (plan.accepts_iff through trace).mp h
  obtain ⟨r,member,accepted⟩ := (events c hc).2
  simp only [CueRule.accepts,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at accepted
  rw [accepted.1.1.1.2]
  exact (rules r member).2.1 _ accepted.1.1.2

omit [DecidableEq I] in
private theorem indexed {X : Type} (xs : List X) (f : X → Nat → List (CueIssue I))
    (p : X → Prop) (ok : ∀ x i, f x i = [] ↔ p x) (n : Nat) :
    ((xs.zipIdx n).flatMap fun (x,i) => f x i) = [] ↔ ∀ x ∈ xs, p x := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => simp [List.zipIdx_cons,ok,ih]

private theorem rule_ok (through : Nat) (trace : Timeline Nat (Cue E C I))
    (r : CueRule E C I) (i : Nat) :
    plan.ruleIssues through trace r i = [] ↔
      r.trigger.atTime + r.delay.last ≤ through ∧
      (∀ v ∈ r.variants, plan.catalog.issue v r.channel = none) ∧ r.satisfied trace := by
  have enough : r.satisfied trace → r.variants = [] → r.count.first = 0 := by
    intro passed empty
    have zero : trace.countP r.accepts = 0 := List.countP_eq_zero.mpr (by
      simp [CueRule.accepts,empty])
    have := (r.satisfied_iff trace).mp passed
    omega
  unfold ruleIssues checkRule variantIssues
  simp only [List.append_eq_nil_iff,List.filterMap_eq_nil_iff,List.mem_eraseDups,
    Option.map_eq_none_iff]
  unfold CueRule.satisfied at *
  simp only [decide_eq_true_eq] at enough
  split <;> split <;> simp <;> grind

private theorem event_ok (through : Nat) (c : Timed Nat (Cue E C I)) (i : Nat) :
    plan.eventIssues through c i = [] ↔
      c.atTime ≤ through ∧ plan.catalog.issue c.event.asset c.event.channel = none ∧
      ∃ r ∈ plan.rules, r.accepts c := by
  unfold eventIssues checkEvent
  split <;> split <;> simp_all [List.any_eq_true] <;> grind

theorem issues_iff (through : Nat) (trace : Timeline Nat (Cue E C I)) :
    plan.issues through trace = [] ↔ plan.accepts through trace := by
  unfold issues
  rw [List.append_eq_nil_iff,indexed _ _ _ (plan.rule_ok through trace),
    indexed _ _ _ (plan.event_ok through)]
  constructor
  · rintro ⟨rs,cs⟩
    exact (plan.accepts_iff through trace).mpr ⟨rs,fun c hc =>
      ⟨(cs c hc).1,(cs c hc).2.2⟩⟩
  · intro h
    obtain ⟨rs,cs⟩ := (plan.accepts_iff through trace).mp h
    exact ⟨rs,fun c hc => ⟨(cs c hc).1,plan.bound h c hc,(cs c hc).2⟩⟩

/-- Check an ongoing recording through the last fully observed tick.
Enforce caps immediately and minimum counts at the inclusive deadline. -/
def liveIssues (through : Nat) (trace : Timeline Nat (Cue E C I)) : List (CueIssue I) :=
  (plan.rules.zipIdx.flatMap fun (r,i) => plan.liveRuleIssues through trace r i) ++
  (trace.zipIdx.flatMap fun (c,i) => plan.eventIssues through c i)

def LiveRule (through : Nat) (trace : Timeline Nat (Cue E C I)) (r : CueRule E C I) : Prop :=
  (∀ v ∈ r.variants, plan.catalog.issue v r.channel = none) ∧
    (r.variants = [] → r.count.first = 0) ∧
    trace.countP r.accepts ≤ r.count.last ∧
    (r.trigger.atTime + r.delay.last ≤ through → r.count.first ≤ trace.countP r.accepts)

private theorem liveRule_ok (through : Nat) (trace : Timeline Nat (Cue E C I))
    (r : CueRule E C I) (i : Nat) :
    plan.liveRuleIssues through trace r i = [] ↔ plan.LiveRule through trace r := by
  unfold liveRuleIssues checkLiveRule LiveRule
  split
  · rw [← ruleIssues,rule_ok,CueRule.satisfied_iff]
    have zero (empty : r.variants = []) : trace.countP r.accepts = 0 :=
      List.countP_eq_zero.mpr (by simp [CueRule.accepts,empty])
    grind
  · unfold variantIssues
    simp only [List.append_eq_nil_iff,List.filterMap_eq_nil_iff,List.mem_eraseDups,
      Option.map_eq_none_iff]
    split <;> split <;> simp <;> grind

theorem liveIssues_iff (through : Nat) (trace : Timeline Nat (Cue E C I)) :
    plan.liveIssues through trace = [] ↔
      (∀ r ∈ plan.rules, plan.LiveRule through trace r) ∧
      ∀ c ∈ trace, c.atTime ≤ through ∧ plan.catalog.issue c.event.asset c.event.channel = none ∧
        ∃ r ∈ plan.rules, r.accepts c := by
  unfold liveIssues
  rw [List.append_eq_nil_iff,indexed _ _ _ (plan.liveRule_ok through trace),
    indexed _ _ _ (plan.event_ok through)]

theorem liveIssues_closed {through : Nat}
    (closed : ∀ r ∈ plan.rules, r.trigger.atTime + r.delay.last ≤ through)
    (trace : Timeline Nat (Cue E C I)) :
    plan.liveIssues through trace = plan.issues through trace := by
  unfold liveIssues issues
  congr 1
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨r,i⟩ mem
  have hr : r ∈ plan.rules := by
    simpa using List.mem_map_of_mem (f := Prod.fst) mem
  simp [liveRuleIssues,checkLiveRule,ruleIssues,closed r hr]

end CuePlan
end Gamelib
