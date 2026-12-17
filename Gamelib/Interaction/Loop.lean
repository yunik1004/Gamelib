import Gamelib.Core.Foundation.Lists
import Gamelib.Core.History
import Gamelib.Simulation.Dynamics.Audit
import Gamelib.Simulation.Dynamics.Signals
import Gamelib.Time.Spacetime.Basic

namespace Gamelib

/-- Commands for one sustained sound, visual effect or haptic channel. -/
inductive LoopCommand (K : Type) where
  | start (key : K)
  | stop (key : K)
  deriving Repr, DecidableEq

namespace LoopCommand
variable {K T : Type} [DecidableEq K]

/-- A handoff stops the previous owner before starting its replacement. -/
def between (t : T) (before after : Option K) : Timeline T (LoopCommand K) :=
  if before = after then []
  else (before.toList.map fun k => ⟨t,.stop k⟩) ++ (after.toList.map fun k => ⟨t,.start k⟩)

/-- Reject overlapping starts and stops for absent or different owners. -/
def step (active : Option K) (cmd : Timed T (LoopCommand K)) : Option (Option K) :=
  match cmd.event with
  | .start k => if active.isNone then some (some k) else none
  | .stop k => if active = some k then some none else none

theorem play_between (t : T) (before after : Option K) :
    (between t before after).foldlM step before = some after := by
  cases before <;> cases after <;> simp [between,List.foldlM_cons,step]
  split <;> simp_all [List.foldlM_cons,step]

/-- No valid command stream with the same initial and final owner is shorter. -/
theorem between_minimal (t : T) (before after : Option K) (commands : Timeline T (LoopCommand K))
    (ok : commands.foldlM step before = some after) :
    (between t before after).length ≤ commands.length := by
  cases commands with
  | nil =>
    have same : before = after := Option.some.inj ok
    simp [between,same]
  | cons cmd rest =>
    cases rest with
    | nil =>
      obtain ⟨time,action⟩ := cmd
      cases action <;> cases before <;> cases after <;>
        simp [List.foldlM_cons,step,between] at ok ⊢ <;> grind
    | cons =>
      cases before <;> cases after <;> simp [between] <;> split <;> simp

theorem silent_iff (t : T) (before after : Option K) :
    between t before after = [] ↔ before = after := by
  cases before <;> cases after <;> simp [between] <;> split <;> simp_all

/-- Stop the previous effect before game signals and start the new effect
after them. An unchanged owner leaves the game signals alone. -/
def around {E : Type} (t : T) (before after : Option K) (events : List E) :
    List (E ⊕ Timed T (LoopCommand K)) :=
  if before = after then events.map Sum.inl
  else (before.toList.map fun k => .inr ⟨t,.stop k⟩) ++ events.map Sum.inl ++
    (after.toList.map fun k => .inr ⟨t,.start k⟩)

@[simp] theorem around_events {E : Type} (t : T) (before after : Option K) (events : List E) :
    (around t before after events).filterMap Sum.getLeft? = events := by
  unfold around
  split <;> simp [List.filterMap_append,List.filterMap_map,Function.comp_def,Sum.getLeft?]
  cases before <;> cases after <;> simp

@[simp] theorem around_commands {E : Type} (t : T) (before after : Option K) (events : List E) :
    (around t before after events).filterMap Sum.getRight? = between t before after := by
  unfold around between
  split <;> simp [List.filterMap_append,List.filterMap_map,Function.comp_def,Sum.getRight?]

end LoopCommand

inductive LoopAudit (T K : Type) where
  | invalidInput
  | mismatch (diff : TraceDiff (Timed T (LoopCommand K)))
  | matched (active : Option K)
  deriving Repr, DecidableEq

namespace System
variable {S T A E K : Type} [DecidableEq K] (game : System S (Timed T A) E)
    (active : S → Option K)

/-- Project accepted input frames onto channel changes. The caller initializes
the channel from the starting state. The game controls timestamp validity. -/
def trackLoop : System S (Timed T A) (Timed T (LoopCommand K)) where
  initial := game.initial
  step s f := (game.step s f).map fun out =>
    ⟨out.state,LoopCommand.between f.atTime (active s) (active out.state)⟩

/-- Emit the game's own signals and the loop commands from a single step.
The left channel carries game events and the right channel carries commands. -/
def withLoop : System S (Timed T A) (E ⊕ Timed T (LoopCommand K)) where
  initial := game.initial
  step s f := (game.step s f).map fun out =>
    ⟨out.state,LoopCommand.around f.atTime (active s) (active out.state) out.signals⟩

theorem withLoop_events (s : S) (frames : Timeline T A) :
    game.runFrom s frames = ((game.withLoop active).runFrom s frames).map
      (fun c => ⟨c.state,c.signals.filterMap Sum.getLeft?⟩) := by
  apply runFrom_filterMap
  intro st f
  cases h : game.step st f <;> simp [withLoop,h]

theorem withLoop_commands (s : S) (frames : Timeline T A) :
    (game.trackLoop active).runFrom s frames = ((game.withLoop active).runFrom s frames).map
      (fun c => ⟨c.state,c.signals.filterMap Sum.getRight?⟩) := by
  apply runFrom_filterMap
  intro st f
  cases h : game.step st f <;> simp [withLoop,trackLoop,h]

theorem trackLoop_endpoint (s : S) (frames : Timeline T A) :
    (game.trackLoop active).endpoint s frames = game.endpoint s frames := by
  induction frames generalizing s with
  | nil => rfl
  | cons f fs ih =>
    rw [endpoint,endpoint]
    cases h : game.step s f <;> simp [trackLoop,h] at ih ⊢
    exact ih _

/-- Applying every emitted command in order leaves precisely the channel
selected by the final game state, including for any successful prefix. -/
theorem trackLoop_play (s : S) (frames : Timeline T A)
    {out : Change S (Timed T (LoopCommand K))}
    (ok : (game.trackLoop active).runFrom s frames = some out) :
    out.signals.foldlM LoopCommand.step (active s) = some (active out.state) := by
  refine ((game.trackLoop active).audit_runFrom (fun _ => True) active
    LoopCommand.step ?_ trivial ok).2
  intro st f result _ h
  cases move : game.step st f <;> simp [trackLoop,move] at h
  subst result
  exact ⟨trivial,LoopCommand.play_between ..⟩

theorem withLoop_play (s : S) (frames : Timeline T A)
    {out : Change S (E ⊕ Timed T (LoopCommand K))}
    (ok : (game.withLoop active).runFrom s frames = some out) :
    (out.signals.filterMap Sum.getRight?).foldlM LoopCommand.step (active s) =
      some (active out.state) := by
  have run := game.withLoop_commands active s frames
  rw [ok,Option.map_some] at run
  exact game.trackLoop_play active s frames run

variable [DecidableEq T] (frames : Timeline T A) (recorded : Timeline T (LoopCommand K))

/-- Compare timestamps, keys and command order, including same-tick handoffs. -/
def auditLoop : LoopAudit T K :=
  match (game.trackLoop active).replay frames with
  | none => .invalidInput
  | some out =>
    match TraceDiff.find out.signals recorded with
    | some d => .mismatch d
    | none => .matched (active out.state)

theorem auditLoop_matched {key : Option K} (ok : game.auditLoop active frames recorded = .matched key) :
    recorded.foldlM LoopCommand.step (active game.initial) = some key := by
  unfold auditLoop at ok
  split at ok
  · contradiction
  rename_i out run
  split at ok
  · contradiction
  rename_i same
  cases ok
  rw [← (TraceDiff.find_none_iff ..).mp same]
  exact game.trackLoop_play active game.initial frames run

end System
namespace LoopCommand
variable {C T K E : Type}

/-- Keep commands for one channel in a combined event stream. -/
def select [DecidableEq C] (channel : C) :
    E ⊕ (C × Timed T (LoopCommand K)) → Option (Timed T (LoopCommand K))
  | .inl _ => none
  | .inr (c,cmd) => if c = channel then some cmd else none

private def phase (rows : List (C × Option K × Option K))
    (emit : Option K → Option K → Option (Timed T (LoopCommand K))) :
    List (E ⊕ (C × Timed T (LoopCommand K))) :=
  rows.filterMap fun (c,x,y) => (emit x y).map fun cmd => .inr (c,cmd)

private theorem phase_events (rows : List (C × Option K × Option K))
    (emit : Option K → Option K → Option (Timed T (LoopCommand K))) :
    (phase (E := E) rows emit).filterMap Sum.getLeft? = [] := by
  rw [phase,List.filterMap_filterMap,List.filterMap_eq_nil_iff]
  rintro ⟨c,x,y⟩ _
  cases h : emit x y <;> simp [h,Sum.getLeft?]

private theorem phase_select [DecidableEq C] (keys : List C) (unique : keys.Nodup)
    (before after : C → Option K) (channel : C)
    (emit : Option K → Option K → Option (Timed T (LoopCommand K))) :
    (phase (E := E) (keys.map fun c => (c,before c,after c)) emit).filterMap (select channel) =
      if channel ∈ keys then (emit (before channel) (after channel)).toList else [] := by
  rw [phase,List.filterMap_filterMap,List.filterMap_map]
  induction keys with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp unique
    rw [List.filterMap_cons,ih nd]
    by_cases same : c = channel
    · subst c
      cases h : emit (before channel) (after channel) <;>
        simp [h,select,absent]
    · cases h : emit (before c) (after c) <;>
        simp [h,select,same,Ne.symm same]

variable [DecidableEq K]

private def phases (keys : List C) (t : T) (before after : C → Option K) (events : List E) :
    List (E ⊕ (C × Timed T (LoopCommand K))) :=
  let rows := keys.map fun c => (c,before c,after c)
  phase rows (fun x y => if x = y then none else x.map fun k => ⟨t,.stop k⟩) ++
    events.map Sum.inl ++
    phase rows (fun x y => if x = y then none else y.map fun k => ⟨t,.start k⟩)

private theorem phases_events (keys : List C) (t : T) (before after : C → Option K)
    (events : List E) :
    (phases keys t before after events).filterMap Sum.getLeft? = events := by
  simp [phases,List.filterMap_append,phase_events,List.filterMap_map,Function.comp_def,Sum.getLeft?]

private theorem phases_select [DecidableEq C] (keys : List C) (nd : keys.Nodup)
    (t : T) (before after : C → Option K) (events : List E) (c : C) :
    (phases keys t before after events).filterMap (select c) =
      if c ∈ keys then between t (before c) (after c) else [] := by
  have silent : (events.map Sum.inl).filterMap (select (T := T) (K := K) c) = [] := by
    simp [List.filterMap_map,Function.comp_def,select,List.filterMap_eq_nil_iff]
  simp only [phases,List.filterMap_append,phase_select keys nd,silent,List.append_nil]
  by_cases mem : c ∈ keys
  · cases before c <;> cases after c <;> simp [between,mem] <;> split <;> simp_all
  · simp [mem]

end LoopCommand

namespace System
variable {C S T A E K : Type} [DecidableEq C] [DecidableEq K]
    (game : System S (Timed T A) E) (channels : List C) (owner : S → C → Option K)

/-- Process each input once. Stop all changed channels before game signals,
then start their replacements. Both phases follow first occurrence order. -/
def withLoops : System S (Timed T A) (E ⊕ (C × Timed T (LoopCommand K))) :=
  let keys := channels.eraseDups
  { initial := game.initial
    step := fun s f => (game.step s f).map fun out =>
      ⟨out.state,LoopCommand.phases keys f.atTime (owner s) (owner out.state) out.signals⟩ }

theorem withLoops_events (s : S) (frames : Timeline T A) :
    game.runFrom s frames = ((game.withLoops channels owner).runFrom s frames).map
      (fun c => ⟨c.state,c.signals.filterMap Sum.getLeft?⟩) := by
  apply runFrom_filterMap
  intro st f
  cases h : game.step st f <;> simp [withLoops,h,LoopCommand.phases_events]

/-- Projecting any requested channel recovers its independent run. A channel
outside the list is silent, even when its owner changes. -/
theorem withLoops_commands (channel : C) (s : S) (frames : Timeline T A) :
    (game.trackLoop (fun st => if channel ∈ channels then owner st channel else none)).runFrom
      s frames = ((game.withLoops channels owner).runFrom s frames).map
        (fun c => ⟨c.state,c.signals.filterMap (LoopCommand.select channel)⟩) := by
  apply runFrom_filterMap
  intro st f
  cases h : game.step st f with
  | none => simp [withLoops,trackLoop,h]
  | some out =>
    simp only [withLoops,trackLoop,h,Option.map_some,
      LoopCommand.phases_select _ (eraseDups_nodup channels),List.mem_eraseDups]
    by_cases mem : channel ∈ channels <;> simp [mem,LoopCommand.between]

theorem withLoops_play {channel : C} (mem : channel ∈ channels) (s : S) (frames : Timeline T A)
    {out : Change S (E ⊕ (C × Timed T (LoopCommand K)))}
    (ok : (game.withLoops channels owner).runFrom s frames = some out) :
    (out.signals.filterMap (LoopCommand.select channel)).foldlM LoopCommand.step
      (owner s channel) = some (owner out.state channel) := by
  have run := game.withLoops_commands channels owner channel s frames
  simp only [mem,↓reduceIte,ok,Option.map_some] at run
  exact game.trackLoop_play (fun st => owner st channel) s frames run

end System

/-- Active channel keys in scene order. The first entry for a channel wins. -/
structure LoopScene (C K : Type) where
  entries : List (C × K) := []
  deriving DecidableEq, Repr

namespace LoopScene
variable {C K T E : Type} [DecidableEq C] (scene next : LoopScene C K)

def owner (channel : C) : Option K :=
  (scene.entries.find? fun row => row.1 == channel).map Prod.snd

private def channels := (scene.entries.map Prod.fst).eraseDups

private theorem absent (c : C) (missing : c ∉ scene.channels) : scene.owner c = none := by
  simp [channels] at missing
  simp [owner,List.find?_eq_none]
  rintro _ k mem rfl
  exact missing k mem

variable [DecidableEq K]

/-- Stop departing owners in source order, deliver the scene events, then
start new owners in destination order. Keys shared on a channel continue. -/
def handoff (t : T) (events : List E) : List (E ⊕ (C × Timed T (LoopCommand K))) :=
  let rows := fun keys : List C => keys.map fun c => (c,scene.owner c,next.owner c)
  LoopCommand.phase (rows scene.channels)
      (fun x y => if x = y then none else x.map fun k => ⟨t,.stop k⟩) ++
    events.map Sum.inl ++
    LoopCommand.phase (rows next.channels)
      (fun x y => if x = y then none else y.map fun k => ⟨t,.start k⟩)

@[simp] theorem handoff_events (t : T) (events : List E) :
    (scene.handoff next t events).filterMap Sum.getLeft? = events := by
  simp [handoff,List.filterMap_append,LoopCommand.phase_events,List.filterMap_map,
    Function.comp_def,Sum.getLeft?]

@[simp] theorem handoff_select (t : T) (events : List E) (channel : C) :
    (scene.handoff next t events).filterMap (LoopCommand.select channel) =
      LoopCommand.between t (scene.owner channel) (next.owner channel) := by
  have silent : (events.map Sum.inl).filterMap (LoopCommand.select (T := T) (K := K) channel) =
      [] := by
    simp [List.filterMap_map,Function.comp_def,LoopCommand.select,List.filterMap_eq_nil_iff]
  have unique (x : LoopScene C K) : x.channels.Nodup := eraseDups_nodup _
  simp only [handoff,List.filterMap_append,LoopCommand.phase_select _ (unique _),
    silent,List.append_nil]
  by_cases old : channel ∈ scene.channels
  · by_cases new : channel ∈ next.channels
    · cases scene.owner channel <;> cases next.owner channel <;>
        simp [LoopCommand.between,old,new] <;> split <;> simp_all
    · rw [next.absent channel new]
      cases scene.owner channel <;> simp [LoopCommand.between,old,new]
  · rw [scene.absent channel old]
    by_cases new : channel ∈ next.channels
    · cases next.owner channel <;> simp [LoopCommand.between,old,new]
    · simp [next.absent channel new,old,new,LoopCommand.between]

theorem handoff_play (t : T) (events : List E) (channel : C) :
    ((scene.handoff next t events).filterMap (LoopCommand.select channel)).foldlM
      LoopCommand.step (scene.owner channel) = some (next.owner channel) := by
  rw [handoff_select,LoopCommand.play_between]

/-- The handoff uses the fewest start and stop commands on each channel. -/
theorem handoff_minimal (t : T) (events : List E) (channel : C)
    (other : Timeline T (LoopCommand K))
    (ok : other.foldlM LoopCommand.step (scene.owner channel) = some (next.owner channel)) :
    ((scene.handoff next t events).filterMap (LoopCommand.select channel)).length ≤ other.length := by
  rw [handoff_select]
  exact LoopCommand.between_minimal t _ _ other ok

end LoopScene

namespace System
variable {C S T A E K : Type} [DecidableEq C] [DecidableEq K]
    (game : System S (Timed T A) E) (scene : S → LoopScene C K)

/-- Track a changing set of channels. A channel omitted in the next state
stops on the same frame, even when that state emits no game signals. -/
def withLoopScenes : System S (Timed T A) (E ⊕ (C × Timed T (LoopCommand K))) where
  initial := game.initial
  step s f := (game.step s f).map fun out =>
    ⟨out.state,(scene s).handoff (scene out.state) f.atTime out.signals⟩

theorem withLoopScenes_events (s : S) (frames : Timeline T A) :
    game.runFrom s frames = ((game.withLoopScenes scene).runFrom s frames).map
      (fun c => ⟨c.state,c.signals.filterMap Sum.getLeft?⟩) := by
  apply runFrom_filterMap
  intro st f
  cases h : game.step st f <;> simp [withLoopScenes,h]

theorem withLoopScenes_commands (channel : C) (s : S) (frames : Timeline T A) :
    (game.trackLoop (fun st => (scene st).owner channel)).runFrom s frames =
      ((game.withLoopScenes scene).runFrom s frames).map
        (fun c => ⟨c.state,c.signals.filterMap (LoopCommand.select channel)⟩) := by
  apply runFrom_filterMap
  intro st f
  cases h : game.step st f <;> simp [withLoopScenes,trackLoop,h]

theorem withLoopScenes_play (channel : C) (s : S) (frames : Timeline T A)
    {out : Change S (E ⊕ (C × Timed T (LoopCommand K)))}
    (ok : (game.withLoopScenes scene).runFrom s frames = some out) :
    (out.signals.filterMap (LoopCommand.select channel)).foldlM LoopCommand.step
      ((scene s).owner channel) = some ((scene out.state).owner channel) := by
  have run := game.withLoopScenes_commands scene channel s frames
  rw [ok,Option.map_some] at run
  exact game.trackLoop_play (fun st => (scene st).owner channel) s frames run

end System
end Gamelib
