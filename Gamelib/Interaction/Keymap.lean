import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Interaction.Rebinding
import Gamelib.Interaction.Remap
import Gamelib.Verification.Branch.Transition

namespace Gamelib.Binding
variable {C I K A S E : Type} (source : Binding C I A) (target : Binding C K A)
  (game : System S A E) (context : S → C) (keys : List K) [DecidableEq A]

/-- An accepted source path whose action sequence cannot be reproduced with the target keys. -/
def Gap (inputs : List I) (path : List I) : Prop :=
  (∀ i ∈ path, i ∈ inputs) ∧
  (∃ out, (source.controller game context).replay path = some out) ∧
  ∃ err, source.remap target game context keys path = .error err

private def lost (s : S) (i : I) (_ : Change S E) :=
  !(keys.any fun k => target.resolve (context s) k == source.resolve (context s) i)

omit [DecidableEq A] in
private theorem step_action {s : S} {i : I} {out : Change S E}
    (h : (source.controller game context).step s i = some out) :
    ∃ a, source.resolve (context s) i = some a ∧ game.step s a = some out := by
  simpa [controller,bind,Option.bind_eq_some_iff] using h

private theorem last_gap {prior : List I} {i : I} {before out : Change S E}
    (run : (source.controller game context).replay prior = some before)
    (step : (source.controller game context).step before.state i = some out)
    (miss : source.lost target context keys before.state i out)
    {ys : List K} (ok : source.remap target game context keys prior = .ok ys) :
    ∃ a, source.resolve (context before.state) i = some a ∧
      source.remap target game context keys (prior ++ [i]) =
        .error (.unavailable (prior.length + 1) before.state a) := by
  obtain ⟨a,old,act⟩ := source.step_action game context step
  refine ⟨a,old,?_⟩
  have no : keys.find? (fun k => target.resolve (context before.state) k == some a) = none := by
    simpa [lost,old,List.find?_eq_none] using miss
  rw [source.remap_snoc target game context keys run old act,ok]
  simp [no]

private theorem trigger_gap {inputs path : List I}
    (h : (source.controller game context).Triggers (source.lost target context keys) inputs path) :
    source.Gap target game context keys inputs path := by
  obtain ⟨allowed,prior,i,before,out,rfl,run,step,miss⟩ := h
  refine ⟨allowed,⟨⟨out.state,before.signals ++ out.signals⟩,?_⟩,?_⟩
  · unfold System.replay at run ⊢
    simp [System.run_append,run,System.runFrom,step]
  · cases prev : source.remap target game context keys prior with
    | ok ys =>
      obtain ⟨_,_,err⟩ := source.last_gap target game context keys run step miss prev
      exact ⟨_,err⟩
    | error err =>
      refine ⟨err,?_⟩
      obtain ⟨_,old,act⟩ := source.step_action game context step
      rw [source.remap_snoc target game context keys run old act,prev]

private theorem gap_trigger {inputs path : List I}
    (h : source.Gap target game context keys inputs path) :
    ∃ xs, (source.controller game context).Triggers (source.lost target context keys) inputs xs ∧
      xs.length ≤ path.length := by
  rw [← List.reverse_reverse path] at h ⊢
  generalize path.reverse = rev at h ⊢
  induction rev with
  | nil =>
    obtain ⟨_,_,err,bad⟩ := h
    change Except.ok [] = Except.error err at bad
    contradiction
  | cons i rest ih =>
    rw [List.reverse_cons] at h ⊢
    obtain ⟨allowed,⟨final,run⟩,err,bad⟩ := h
    rw [System.replay,System.run_append] at run
    simp only [bind,Option.bind_eq_some_iff] at run
    obtain ⟨before,pre,_,tail,_⟩ := run
    rw [System.runFrom] at tail
    simp only [bind,Option.bind_eq_some_iff] at tail
    obtain ⟨out,step,_⟩ := tail
    cases prev : source.remap target game context keys rest.reverse with
    | error issue =>
      obtain ⟨xs,valid,le⟩ := ih ⟨fun x hx => allowed x (List.mem_append_left _ hx),
        ⟨before,pre⟩,issue,prev⟩
      exact ⟨xs,valid,by simp; simp at le; omega⟩
    | ok ys =>
      refine ⟨_,⟨allowed,rest.reverse,i,before,out,rfl,pre,step,?_⟩,Nat.le_refl _⟩
      obtain ⟨a,old,act⟩ := source.step_action game context step
      rw [source.remap_snoc target game context keys pre old act,prev] at bad
      cases found : keys.find? (fun k => target.resolve (context before.state) k == some a) with
      | none => simpa [lost,old,List.find?_eq_none] using found
      | some k => simp [found] at bad

variable [BEq S] [Hashable S] [DecidableEq I]

/-- Find a shortest accepted source replay that loses an action on the target controls. -/
def findGap (inputs : List I) (limit : Nat) :=
  (source.controller game context).findTransition (source.lost target context keys) inputs limit

theorem findGap_sound [LawfulBEq S] {inputs : List I} {limit : Nat} {result : RouteResult I}
    (hit : source.findGap target game context keys inputs limit = result) :
    RouteResult.Spec (source.Gap target game context keys inputs) limit result := by
  have cert := (source.controller game context).findTransition_sound
    (source.lost target context keys) (actions := inputs) (limit := limit) hit
  cases result with
  | invalidCertificate => trivial
  | found path =>
    refine ⟨source.trigger_gap target game context keys cert.1,cert.2.1,?_⟩
    intro other gap
    obtain ⟨xs,valid,le⟩ := source.gap_trigger target game context keys gap
    exact Nat.le_trans (cert.2.2 xs valid) le
  | unreachable =>
    intro path gap
    obtain ⟨xs,valid,_⟩ := source.gap_trigger target game context keys gap
    exact cert xs valid
  | cutoff =>
    intro path gap
    obtain ⟨xs,valid,le⟩ := source.gap_trigger target game context keys gap
    exact Nat.lt_of_lt_of_le (cert xs valid) le

/-- A shortest witness translates up to the last input, which names the unavailable action. -/
theorem findGap_found [LawfulBEq S] {inputs path : List I} {limit : Nat}
    (hit : source.findGap target game context keys inputs limit = .found path) :
    ∃ prior i before a ys,
      path = prior ++ [i] ∧ (source.controller game context).replay prior = some before ∧
      source.resolve (context before.state) i = some a ∧
      source.remap target game context keys prior = .ok ys ∧
      source.remap target game context keys path = .error (.unavailable path.length before.state a) := by
  have cert := (source.controller game context).findTransition_sound
    (source.lost target context keys) (actions := inputs) (limit := limit) hit
  have shortest := (source.findGap_sound target game context keys hit).2.2
  obtain ⟨allowed,prior,i,before,out,rfl,run,step,miss⟩ := cert.1
  cases prev : source.remap target game context keys prior with
  | error err =>
    have shorter := shortest prior ⟨fun x hx => allowed x (List.mem_append_left _ hx),
      ⟨before,run⟩,err,prev⟩
    simp at shorter
    omega
  | ok ys =>
    obtain ⟨a,old,bad⟩ := source.last_gap target game context keys run step miss prev
    exact ⟨prior,i,before,a,ys,rfl,run,old,prev,by simpa using bad⟩

omit [DecidableEq I] in
/-- With all enabled actions listed, an exhaustive direct-input check proves coverage. -/
theorem findGap_covers [LawfulBEq S] {inputs : List A} {limit : Nat}
    (hit : direct.findGap target game context keys inputs limit = .unreachable)
    (all : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ inputs) :
    target.Covers game context keys := by
  have cert := (direct.controller game context).findTransition_sound
    (direct.lost target context keys) (actions := inputs) (limit := limit) hit
  intro s reachable a out step
  obtain ⟨prior,allowed,events,run⟩ := game.covered_trace all reachable
  apply Classical.byContradiction
  intro no
  apply cert (prior ++ [a])
  refine ⟨?_,prior,a,⟨s,events⟩,out,rfl,run,step,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with left | right
    · exact allowed x left
    · cases List.mem_singleton.mp right
      exact all s reachable a out step
  · simpa [lost,direct] using no

end Gamelib.Binding

namespace Gamelib.Keymap

/-- A successful rebind covers the game if every reachable action has a declared slot. -/
theorem rebind_covers {S C K A E : Type} [DecidableEq C] [DecidableEq K]
    {slots : List (Slot C K A)} {locks prefs missed : List (Request K)}
    {entries : List (Entry C K A)} {total : Nat}
    (hit : rebind slots locks prefs = .assigned entries missed total)
    (game : System S A E) (context : S → C)
    (declared : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out →
      ∃ slot ∈ slots, context s ∈ slot.contexts ∧ slot.action = a) :
    (binding entries).Covers game context (entries.map Entry.key) := by
  intro s reach a out step
  obtain ⟨slot,mem,ctx,rfl⟩ := declared s reach a out step
  have ok := rebind_sound slots locks prefs
  rw [hit] at ok
  obtain ⟨k,_,member⟩ := rebind_entry hit slot mem
  exact ⟨k,List.mem_map.mpr ⟨_,member,rfl⟩,resolves ok.1.1.2 member ctx⟩

/-- A compact layout covers every enabled action when the declared slots do. -/
theorem compact_covers {S C K A E : Type} [DecidableEq C] [DecidableEq K]
    {slots : List (Slot C K A)} {locks : List (Request K)} {available keys : List K}
    {cost : K → Nat} {es : List (Entry C K A)} {total : Nat}
    (hit : compact slots locks available cost = some (es,keys,total))
    (game : System S A E) (context : S → C)
    (declared : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out →
      ∃ slot ∈ slots, context s ∈ slot.contexts ∧ slot.action = a) :
    (binding es).Covers game context keys := by
  intro s reach a out step
  obtain ⟨slot,mem,ctx,rfl⟩ := declared s reach a out step
  obtain ⟨k,usedKey,_,_,works⟩ := compact_resolves hit slot mem
  exact ⟨k,usedKey,works _ ctx⟩

end Gamelib.Keymap
