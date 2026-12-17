import Gamelib.Verification.Reachability.Explore

namespace Gamelib

/-- The environment supplies an enabled input. The controller must respond before
seeing the next input. A missing transition rejects the response. -/
structure ResponseGame (S I K : Type) where
  inputs : List I
  keys : List K
  enabled : S → I → Bool
  step : S → I → K → Option S

namespace ResponseGame
variable {S I K : Type} (g : ResponseGame S I K)

/-- From each state in the invariant, every enabled input has a response back into it. -/
def Safe (P : S → Prop) : Prop :=
  ∀ s, P s → ∀ i ∈ g.inputs, g.enabled s i →
    ∃ k ∈ g.keys, ∃ t, g.step s i k = some t ∧ P t

variable [DecidableEq S]

private def survives (states : List S) (s : S) : Bool :=
  g.inputs.all fun i => !g.enabled s i ||
    g.keys.any fun k => (g.step s i k).any states.contains

private theorem survives_iff (states : List S) (s : S) :
    g.survives states s ↔ ∀ i ∈ g.inputs, g.enabled s i →
      ∃ k ∈ g.keys, ∃ t, g.step s i k = some t ∧ t ∈ states := by
  simp [survives,List.all_eq_true,List.any_eq_true,Option.any_eq_true]
  grind

private def prune (states : List S) : List S :=
  let next := states.filter (g.survives states)
  if next.length < states.length then prune next else states
termination_by states.length
decreasing_by assumption

private theorem prune_spec (states : List S) :
    g.Safe (· ∈ g.prune states) ∧ g.prune states ⊆ states ∧
    ∀ P, g.Safe P → (∀ s, P s → s ∈ states) → ∀ s, P s → s ∈ g.prune states := by
  rw [prune]
  split
  · have spec := prune_spec (states.filter (g.survives states))
    refine ⟨spec.1,fun _ m => (List.mem_filter.mp (spec.2.1 m)).1,?_⟩
    intro P safe sub
    apply spec.2.2 P safe
    intro s mem
    refine List.mem_filter.mpr ⟨sub s mem,(g.survives_iff states s).mpr ?_⟩
    intro i use enabled
    obtain ⟨k,key,t,move,keep⟩ := safe s mem i use enabled
    exact ⟨k,key,t,move,sub t keep⟩
  · rename_i stop
    have sub : (states.filter (g.survives states)).Sublist states := List.filter_sublist
    have same := sub.eq_of_length (Nat.le_antisymm sub.length_le (Nat.le_of_not_lt stop))
    exact ⟨fun s m => (g.survives_iff states s).mp (List.filter_eq_self.mp same s m),
      List.Subset.refl _,fun _ _ sub => sub⟩
termination_by states.length
decreasing_by assumption

/-- The largest safe subset of the supplied state list. -/
def region (states : List S) := g.prune states

theorem region_safe (states : List S) : g.Safe (· ∈ g.region states) :=
  (g.prune_spec states).1

theorem mem_region_iff (states : List S) (s : S) :
    s ∈ g.region states ↔ ∃ P, g.Safe P ∧ (∀ t, P t → t ∈ states) ∧ P s := by
  have spec := g.prune_spec states
  exact ⟨fun m => ⟨_,spec.1,fun _ h => spec.2.1 h,m⟩,
    fun ⟨P,safe,sub,m⟩ => spec.2.2 P safe sub s m⟩

/-- Check that a missing successor cannot create a spurious loss. -/
def closed (states : List S) : Bool :=
  states.all fun s => g.inputs.all fun i => !g.enabled s i ||
    g.keys.all fun k => (g.step s i k).all states.contains

theorem closed_region_iff {states : List S} (closed : g.closed states) {s : S} (mem : s ∈ states) :
    s ∈ g.region states ↔ ∃ P, g.Safe P ∧ P s := by
  rw [mem_region_iff]
  constructor
  · exact fun ⟨P,safe,_,h⟩ => ⟨P,safe,h⟩
  · rintro ⟨P,safe,h⟩
    refine ⟨fun t => P t ∧ t ∈ states,?_,fun _ m => m.2,h,mem⟩
    intro t ht i use enabled
    obtain ⟨k,key,v,move,keep⟩ := safe t ht.1 i use enabled
    have all := List.all_eq_true.mp (List.all_eq_true.mp closed t ht.2) i use
    simp [enabled,List.all_eq_true] at all
    exact ⟨k,key,v,move,keep,by simpa [move] using all k key⟩

/-- Pick the first response that stays in a precomputed region. -/
def reply [DecidableEq I] (safe : List S) (s : S) (i : I) : Option (K × S) :=
  if safe.contains s && g.inputs.contains i && g.enabled s i then
    g.keys.findSome? fun k => do
      let next ← g.step s i k
      if safe.contains next then some (k,next) else none
  else none

theorem reply_exists [DecidableEq I] {safe : List S} (ok : g.Safe (· ∈ safe))
    {s : S} (mem : s ∈ safe) {i : I} (use : i ∈ g.inputs) (enabled : g.enabled s i) :
    ∃ k ∈ g.keys, ∃ t, g.reply safe s i = some (k,t) ∧ g.step s i k = some t ∧ t ∈ safe := by
  unfold reply
  simp only [List.contains_iff_mem.mpr mem,List.contains_iff_mem.mpr use,enabled,
    Bool.and_self,ite_true]
  generalize eq : List.findSome? _ g.keys = result
  cases result with
  | none =>
    obtain ⟨k,key,t,step,keep⟩ := ok s mem i use enabled
    have no := List.findSome?_eq_none_iff.mp eq k key
    simp [step,keep] at no
  | some p =>
    obtain ⟨l,k,r,keys,hit,_⟩ := List.findSome?_eq_some_iff.mp eq
    cases step : g.step s i k with
    | none => simp [step] at hit
    | some t =>
      simp [step] at hit
      exact ⟨k,by simp [keys],t,congrArg some hit.2.symm,step,hit.1⟩

/-- Apply the same online decision at every step of a recording. -/
def respond [DecidableEq I] (safe : List S) (s : S) : List I → Option (List K × S)
  | [] => some ([],s)
  | i :: rest => do
    let (k,t) ← g.reply safe s i
    let (ks,u) ← respond safe t rest
    return (k :: ks,u)

/-- Later inputs cannot change replies to an earlier prefix. -/
theorem respond_append [DecidableEq I] (safe : List S) (s : S) (xs ys : List I) :
    g.respond safe s (xs ++ ys) = (do
      let (ks,t) ← g.respond safe s xs
      let (ls,u) ← g.respond safe t ys
      return (ks ++ ls,u)) := by
  induction xs generalizing s with
  | nil => cases h : g.respond safe s ys <;> simp [respond,h]
  | cons i xs ih =>
    cases h : g.reply safe s i with
    | none => simp [respond,h]
    | some p =>
      obtain ⟨k,t⟩ := p
      simp only [List.cons_append,respond,h,ih,bind,Option.bind]
      cases g.respond safe t xs with
      | none => rfl
      | some q =>
        obtain ⟨ks,u⟩ := q
        simp
        cases g.respond safe u ys <;> rfl

inductive Synthesis (S : Type) where
  | ready (safe : List S)
  | impossible
  | cutoff
  deriving Repr, DecidableEq

/-- An optimistic invariant may leave the explored states on a valid response.
A missing transition is still forbidden. -/
def SafeUntilExit (states : List S) (P : S → Prop) : Prop :=
  ∀ s, P s → ∀ i ∈ g.inputs, g.enabled s i →
    ∃ k ∈ g.keys, ∃ t, g.step s i k = some t ∧ (P t ∨ t ∉ states)

omit [DecidableEq S] in
theorem Safe.untilExit {P : S → Prop} {g : ResponseGame S I K} (safe : g.Safe P)
    (states : List S) : g.SafeUntilExit states P := by
  intro s m i use on
  obtain ⟨k,key,t,move,keep⟩ := safe s m i use on
  exact ⟨k,key,t,move,.inl keep⟩

-- Redirect departures to the start, which must belong to any candidate invariant.
private def optimistic (start : S) (states : List S) : ResponseGame S I K :=
  { g with step := fun s i k => (g.step s i k).map fun t => if t ∈ states then t else start }

private theorem optimistic_iff {start : S} {states : List S} {P : S → Prop}
    (initial : P start) :
    (g.optimistic start states).Safe P ↔ g.SafeUntilExit states P := by
  simp only [Safe,optimistic,Option.map_eq_some_iff,SafeUntilExit]
  constructor
  · intro h s m i use on
    obtain ⟨k,key,_,⟨t,step,rfl⟩,keep⟩ := h s m i use on
    exact ⟨k,key,t,step,by split at keep <;> simp_all⟩
  · intro h s m i use on
    obtain ⟨k,key,t,step,keep⟩ := h s m i use on
    exact ⟨k,key,_,⟨t,step,rfl⟩,by split <;> grind⟩

private theorem optimistic_of_exit {start : S} {states : List S} (mem : start ∈ states)
    {P : S → Prop} (safe : g.SafeUntilExit states P) (initial : P start) :
    start ∈ (g.optimistic start states).region states := by
  rw [mem_region_iff]
  refine ⟨fun s => P s ∧ s ∈ states,?_,fun _ h => h.2,initial,mem⟩
  apply (g.optimistic_iff ⟨initial,mem⟩).mpr
  intro s h i use on
  obtain ⟨k,key,t,step,keep⟩ := safe s h.1 i use on
  exact ⟨k,key,t,step,by grind⟩

/-- An enabled input that forces a missing response within the given number of rounds.
The next input can depend on the controller's response. -/
structure Challenge (S I : Type) where
  state : S
  input : I
  rounds : Nat
  deriving Repr, DecidableEq

/-- Each legal reply leads to another challenge with a strictly smaller bound. -/
def Forces (table : List (Challenge S I)) : Prop :=
  ∀ c ∈ table, c.input ∈ g.inputs ∧ g.enabled c.state c.input ∧ 0 < c.rounds ∧
    ∀ k ∈ g.keys, ∀ t, g.step c.state c.input k = some t →
      ∃ d ∈ table, d.state = t ∧ d.rounds < c.rounds

private def challenge (lost : List S) (s : S) :=
  g.inputs.find? fun i => g.enabled s i &&
    g.keys.all fun k => (g.step s i k).all lost.contains

private theorem challenge_none (lost : List S) (s : S) :
    g.challenge lost s = none ↔
      ∀ i ∈ g.inputs, g.enabled s i →
        ∃ k ∈ g.keys, ∃ t, g.step s i k = some t ∧ t ∉ lost := by
  simp [challenge,List.find?_eq_none,List.all_eq_true,Option.all_eq_true]

private theorem challenge_hit {lost : List S} {s : S} {i : I}
    (hit : g.challenge lost s = some i) :
    i ∈ g.inputs ∧ g.enabled s i ∧ ∀ k ∈ g.keys, ∀ t, g.step s i k = some t → t ∈ lost := by
  unfold challenge at hit
  have ok := List.find?_some hit
  rw [Bool.and_eq_true] at ok
  refine ⟨List.mem_of_find?_eq_some hit,ok.1,?_⟩
  intro k use t move
  simpa [move] using List.all_eq_true.mp ok.2 k use

private def collect (todo : List S) (table : List (Challenge S I)) (round : Nat) :
    List (Challenge S I) :=
  let pick := g.challenge (table.map Challenge.state)
  let rest := todo.filter fun s => (pick s).isNone
  if rest.length < todo.length then
    let batch := todo.filterMap fun s => (pick s).map fun i => Challenge.mk s i round
    collect rest (batch ++ table) (round+1)
  else table
termination_by todo.length
decreasing_by assumption

private theorem collect_spec (domain todo : List S) (table : List (Challenge S I)) (round : Nat)
    (inside : todo ⊆ domain) (priorInside : ∀ c ∈ table, c.state ∈ domain)
    (cover : ∀ s ∈ domain, s ∈ todo ∨ s ∈ table.map Challenge.state)
    (valid : g.Forces table) (pos : 0 < round) (lt : ∀ c ∈ table, c.rounds < round) :
    let result := g.collect todo table round
    (∀ c ∈ result, c.state ∈ domain) ∧ g.Forces result ∧
    g.SafeUntilExit domain (fun s => s ∈ domain ∧ s ∉ result.map Challenge.state) := by
  let pick := g.challenge (table.map Challenge.state)
  let rest := todo.filter fun s => (pick s).isNone
  let batch := todo.filterMap fun s => (pick s).map fun i => Challenge.mk s i round
  have entry (c : Challenge S I) : c ∈ batch ↔
      c.state ∈ todo ∧ pick c.state = some c.input ∧ c.rounds = round := by
    cases c
    simp [batch,Option.map_eq_some_iff]
    grind
  rw [collect]
  split
  · apply collect_spec domain rest (batch ++ table) (round+1)
    · exact fun _ h => inside (List.mem_filter.mp h).1
    · intro c mem
      rcases List.mem_append.mp mem with new | old
      · exact inside ((entry c).mp new).1
      · exact priorInside c old
    · intro s mem
      simp only [List.map_append,List.mem_append]
      rcases cover s mem with m | m
      · cases h : pick s with
        | none => exact .inl (List.mem_filter.mpr ⟨m,by simp [h]⟩)
        | some i =>
          exact .inr (.inl (List.mem_map.mpr ⟨⟨s,i,round⟩,(entry _).mpr ⟨m,h,rfl⟩,rfl⟩))
      · exact .inr (.inr m)
    · intro c mem
      rcases List.mem_append.mp mem with new | old
      · obtain ⟨_,hit,eq⟩ := (entry c).mp new
        obtain ⟨use,on,all⟩ := g.challenge_hit hit
        refine ⟨use,on,by omega,?_⟩
        intro k key t move
        obtain ⟨d,prior,state⟩ := List.mem_map.mp (all k key t move)
        exact ⟨d,List.mem_append_right _ prior,state,eq.symm ▸ lt d prior⟩
      · obtain ⟨use,on,positive,all⟩ := valid c old
        refine ⟨use,on,positive,?_⟩
        intro k key t move
        obtain ⟨d,prior,state,lower⟩ := all k key t move
        exact ⟨d,List.mem_append_right _ prior,state,lower⟩
    · omega
    · intro c mem
      rcases List.mem_append.mp mem with new | old
      · have := (entry c).mp new; omega
      · exact Nat.lt_succ_of_lt (lt _ old)
  · rename_i stop
    have sub : rest.Sublist todo := List.filter_sublist
    have same := sub.eq_of_length (Nat.le_antisymm sub.length_le (Nat.le_of_not_lt stop))
    refine ⟨priorInside,valid,?_⟩
    intro s mem i use on
    have m := (cover s mem.1).resolve_right mem.2
    have none := Option.isNone_iff_eq_none.mp (List.filter_eq_self.mp same s m)
    obtain ⟨k,key,t,move,live⟩ := (g.challenge_none _ s).mp none i use on
    exact ⟨k,key,t,move,by by_cases inside : t ∈ domain <;> simp [inside,live]⟩
termination_by todo.length
decreasing_by assumption

/-- Build a shared table of forcing inputs. A state outside the list never counts
as a failure. Look up the next challenge by its state after each response. -/
def challenges (domain : List S) := g.collect domain [] 1

theorem challenges_spec (domain : List S) :
    (∀ c ∈ g.challenges domain, c.state ∈ domain) ∧ g.Forces (g.challenges domain) ∧
    g.SafeUntilExit domain (fun s => s ∈ domain ∧ s ∉ (g.challenges domain).map Challenge.state) :=
  g.collect_spec domain domain [] 1 (List.Subset.refl _) (by simp) (fun _ h => .inl h)
    (by simp [Forces]) (by decide) (by simp)

private theorem excludes_challenge {domain : List S} {P : S → Prop}
    (safe : g.SafeUntilExit domain P) (c : Challenge S I) (mem : c ∈ g.challenges domain) :
    ¬ P c.state := by
  intro ok
  obtain ⟨inside,forces,_⟩ := g.challenges_spec domain
  obtain ⟨use,on,_,all⟩ := forces c mem
  obtain ⟨k,key,t,step,keep⟩ := safe c.state ok _ use on
  obtain ⟨d,next,rfl,lt⟩ := all k key t step
  exact excludes_challenge safe d next (keep.resolve_right (fun no => no (inside d next)))
termination_by c.rounds
decreasing_by assumption

/-- A state has a forcing input precisely when it cannot stay safe even with free exits. -/
theorem challenge_iff {domain : List S} {s : S} (mem : s ∈ domain) :
    s ∈ (g.challenges domain).map Challenge.state ↔
      ¬ ∃ P, g.SafeUntilExit domain P ∧ P s := by
  constructor
  · intro hit
    obtain ⟨c,member,rfl⟩ := List.mem_map.mp hit
    exact fun ⟨_,safe,ok⟩ => g.excludes_challenge safe c member ok
  · intro no
    exact Classical.byContradiction fun miss => no ⟨_,(g.challenges_spec domain).2.2,mem,miss⟩

variable [Hashable S]

private def graph (start : S) : System S (I × K) Empty where
  initial := start
  step s pair :=
    if g.enabled s pair.1 then (g.step s pair.1 pair.2).map fun t => ⟨t,[]⟩ else none

/-- Expand enabled input and response pairs up to the given number of rounds. -/
def explored (start : S) (limit : Nat) : List S :=
  let moves := g.inputs.flatMap fun i => g.keys.map (i,·)
  let reached := (g.graph start).explore moves limit
  start :: reached.paths.keys.filter (· != start)

/-- Synthesize an online controller. An incomplete exploration can already
contain a safe strategy or rule one out even with optimistic exits. -/
def synthesize (start : S) (limit : Nat) : Synthesis S :=
  let states := g.explored start limit
  let safe := g.region states
  if start ∈ safe then .ready safe
  else if start ∈ (g.optimistic start states).region states then .cutoff
  else .impossible

theorem synthesize_spec (start : S) (limit : Nat) :
    let states := g.explored start limit
    match g.synthesize start limit with
    | .ready safe => start ∈ safe ∧ g.Safe (· ∈ safe) ∧ safe = g.region states
    | .impossible => ¬ ∃ P, g.Safe P ∧ P start
    | .cutoff =>
      (¬ ∃ P, g.Safe P ∧ (∀ t, P t → t ∈ states) ∧ P start) ∧
      ∃ P, g.SafeUntilExit states P ∧ (∀ t, P t → t ∈ states) ∧ P start := by
  let states := g.explored start limit
  have mem : start ∈ states := by simp [states,explored]
  unfold synthesize
  dsimp only
  by_cases ready : start ∈ g.region states
  · rw [ite_eq_left ready]
    exact ⟨ready,g.region_safe _,rfl⟩
  rw [ite_eq_right ready]
  by_cases future : start ∈ (g.optimistic start states).region states
  · rw [ite_eq_left future]
    obtain ⟨P,safe,sub,init⟩ := ((g.optimistic start states).mem_region_iff ..).mp future
    exact ⟨mt (g.mem_region_iff states start).mpr ready,P,(g.optimistic_iff init).mp safe,sub,init⟩
  · rw [ite_eq_right future]
    exact fun ⟨_,safe,init⟩ => future (g.optimistic_of_exit mem (safe.untilExit _) init)

theorem cutoff_not_closed {start : S} {limit : Nat}
    (hit : g.synthesize start limit = .cutoff) : ¬ g.closed (g.explored start limit) := by
  have spec := g.synthesize_spec start limit
  rw [hit] at spec
  intro closed
  obtain ⟨no,P,partialSafe,sub,init⟩ := spec
  apply no
  refine ⟨P,?_,sub,init⟩
  intro s m i use on
  obtain ⟨k,key,t,step,keep⟩ := partialSafe s m i use on
  have all := List.all_eq_true.mp (List.all_eq_true.mp closed s (sub s m)) i use
  simp [on,List.all_eq_true] at all
  have inside : t ∈ g.explored start limit := by simpa [step] using all k key
  exact ⟨k,key,t,step,keep.resolve_right (fun outside => outside inside)⟩

/-- The initial state appears in the challenge table exactly on a conclusive loss. -/
theorem impossible_iff (start : S) (limit : Nat) :
    g.synthesize start limit = .impossible ↔
      start ∈ (g.challenges (g.explored start limit)).map Challenge.state := by
  let states := g.explored start limit
  have mem : start ∈ states := by simp [states,explored]
  rw [g.challenge_iff mem]
  constructor
  · intro hit
    rintro ⟨P,safe,init⟩
    have yes := g.optimistic_of_exit mem safe init
    unfold synthesize at hit
    dsimp only at hit
    split at hit <;> contradiction
  · intro no
    have spec := g.synthesize_spec start limit
    cases h : g.synthesize start limit <;> rw [h] at spec
    · exact (no ⟨_,spec.2.1.untilExit _,spec.1⟩).elim
    · obtain ⟨P,safe,_,init⟩ := spec.2
      exact (no ⟨P,safe,init⟩).elim

end ResponseGame
end Gamelib
