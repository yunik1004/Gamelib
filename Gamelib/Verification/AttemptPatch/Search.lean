import Gamelib.Core.Probability.Rates
import Gamelib.Core.Grouping.Distinct
import Gamelib.Core.Tickets.Replay
import Gamelib.Simulation.AttemptPlan

/-! Compare offers along ticket logs and compute the probability of a changed offer. -/

namespace Gamelib.AttemptPolicy
open AttemptPlan
variable {S : Type} (old new : AttemptPolicy S) (budget limit : Nat)

/-- A stop difference uses `none` on a side that still offers a draw. -/
inductive Change (S : Type) where
  | stop (before after : Option Stop)
  | cost (before after : Nat)
  | ticket (index : Nat) (before after : Option S)
  deriving Repr, DecidableEq

structure PatchWitness (S : Type) where
  tickets : List Nat
  atRecord : Record S
  change : Change S
  deriving Repr, DecidableEq

/-- Inspect the two offers before consuming the next ticket. Check price
before ticket mappings and use the least changed ticket. -/
def changeAt [DecidableEq S] (r : Record S) : Option (Change S) :=
  match old.offer budget limit r,new.offer budget limit r with
  | .error x,.error y => if x = y then none else some (.stop (some x) (some y))
  | .error x,.ok _ => some (.stop (some x) none)
  | .ok _,.error y => some (.stop none (some y))
  | .ok x,.ok y =>
    if x.cost ≠ y.cost then some (.cost x.cost y.cost)
    else (x.table.firstTicketChange y.table).map fun t =>
      .ticket t (x.table.draw? t) (y.table.draw? t)

theorem changeAt_eq_none [DecidableEq S] (r : Record S) :
    old.changeAt new budget limit r = none ↔
      match old.offer budget limit r,new.offer budget limit r with
      | .error x,.error y => x = y
      | .ok x,.ok y => x.cost = y.cost ∧ ∀ t, x.table.draw? t = y.table.draw? t
      | _,_ => False := by
  unfold changeAt
  cases old.offer budget limit r <;> cases new.offer budget limit r <;>
    simp <;> split <;> simp_all [Distribution.firstTicketChange_eq_none]

private def takeTicket (r : Record S) (t : Nat) : Option (Record S) := do
  let step ← (old.offer budget limit r).toOption
  let s ← step.table.draw? t
  return ⟨s,r.spent+step.cost,r.attempts+1⟩

private def walk (start : S) : List Nat → Option (Record S)
  | [] => some {state := start}
  | t::ts => (walk start ts).bind fun r => old.takeTicket budget limit r t

/-- Follow a chronological ticket log. An extra ticket after a stop is invalid. -/
def followTickets (start : S) (tickets : List Nat) :=
  old.walk budget limit start tickets.reverse

/-- Extend a chronological log by one draw. A failed prefix, a stop or an
out-of-range ticket makes the extended log invalid. -/
theorem followTickets_snoc (start : S) (tickets : List Nat) (t : Nat) :
    old.followTickets budget limit start (tickets ++ [t]) = (do
      let r ← old.followTickets budget limit start tickets
      let step ← (old.offer budget limit r).toOption
      let s ← step.table.draw? t
      return ⟨s,r.spent+step.cost,r.attempts+1⟩) := by
  simp only [followTickets, List.reverse_append, List.reverse_singleton, List.singleton_append,
    walk, takeTicket]
  rfl

private def followForward (start : S) (tickets : List Nat) : Option (Record S) :=
  tickets.foldlM (old.takeTicket budget limit) {state := start}

@[csimp] private theorem followTickets_eq : @followTickets = @followForward := by
  funext S policy budget limit start tickets
  suffices ∀ ts, policy.walk budget limit start ts =
      ts.reverse.foldlM (policy.takeTicket budget limit) {state := start} by
    simpa only [followTickets, followForward, List.reverse_reverse] using this tickets.reverse
  intro ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [walk, ih, List.reverse_cons, List.foldlM_append]
    simp [List.foldlM_cons, List.foldlM_nil]

private abbrev Node (S : Type) := Record S × List Nat

private def children (x : Node S) : List (Node S) :=
  match old.offer budget limit x.1 with
  | .error _ => []
  | .ok step => step.table.ticketStarts.map fun (t,s) =>
    (⟨s,x.1.spent+step.cost,x.1.attempts+1⟩,t::x.2)

private theorem child_sound {x y : Node S} (mem : y ∈ old.children budget limit x) :
    ∃ t, y.2 = t::x.2 ∧ old.takeTicket budget limit x.1 t = some y.1 := by
  unfold children at mem
  split at mem
  · contradiction
  rename_i step offer
  obtain ⟨⟨t,s⟩,hit,rfl⟩ := List.mem_map.mp mem
  exact ⟨t,rfl,by simp [takeTicket,offer,Except.toOption,step.table.ticketStarts_sound hit]⟩

private theorem child_cover {r q : Record S} {t : Nat}
    (hit : old.takeTicket budget limit r t = some q) (rev : List Nat) :
    ∃ ts, (q,ts) ∈ old.children budget limit (r,rev) := by
  cases offer : old.offer budget limit r with
  | error => simp [takeTicket,offer,Except.toOption] at hit
  | ok step =>
    cases draw : step.table.draw? t with
    | none => simp [takeTicket,offer,Except.toOption,draw] at hit
    | some s =>
      simp [takeTicket,offer,Except.toOption,draw] at hit
      subst q
      obtain ⟨j,mem⟩ := step.table.ticketStarts_cover draw
      exact ⟨j::rev,by simp only [children,offer]; exact List.mem_map.mpr ⟨(j,s),mem,rfl⟩⟩

private theorem walk_bound (start : S) (ts : List Nat) {r : Record S}
    (ok : old.walk budget limit start ts = some r) :
    r.attempts = ts.length ∧ ts.length ≤ limit := by
  induction ts generalizing r with
  | nil => simp [walk] at ok; subst r; simp
  | cons t ts ih =>
    rw [walk,Option.bind_eq_some_iff] at ok
    obtain ⟨p,prev,draw⟩ := ok
    have len := (ih prev).1
    cases h : old.offer budget limit p with
    | error => simp [takeTicket,h,Except.toOption] at draw
    | ok step =>
      have lt := (old.offer_ok h).2.2.1
      cases ticket : step.table.draw? t <;> simp [takeTicket,h,Except.toOption,ticket] at draw
      subst r
      simp [len]; omega

private def Layer (start : S) (n : Nat) (nodes : List (Node S)) : Prop :=
  (∀ x ∈ nodes, x.2.length = n ∧ old.walk budget limit start x.2 = some x.1) ∧
  ∀ ts : List Nat, ts.length = n → ∀ r, old.walk budget limit start ts = some r →
    ∃ rev, (r,rev) ∈ nodes

section
variable [DecidableEq S]

private def untilChange (r : Record S) : Distribution (Record S) :=
  if (old.changeAt new budget limit r).isSome then .certain r
  else match old.offer budget limit r with
    | .error _ => .certain r
    | .ok step => step.table.map fun s => ⟨s,r.spent+step.cost,r.attempts+1⟩

-- A stopped or changed record stays in place. Only the final report needs
-- the change details, so the transition can reuse the offer and skip both draws.
private def advanceShared (r : Record S) : Distribution (Record S) :=
  match old.offer budget limit r with
  | .error _ => .certain r
  | .ok x =>
    match new.offer budget limit r with
    | .error _ => .certain r
    | .ok y =>
      if x.cost ≠ y.cost then .certain r
      else match x.table.firstTicketChange y.table with
        | some _ => .certain r
        | none => x.table.map fun s => ⟨s,r.spent+x.cost,r.attempts+1⟩

@[csimp] private theorem untilChange_eq : @untilChange = @advanceShared := by
  funext S old new budget limit inst r
  unfold untilChange advanceShared changeAt
  cases old.offer budget limit r with
  | error => simp
  | ok x =>
    cases new.offer budget limit r with
    | error => rfl
    | ok y =>
      by_cases price : x.cost ≠ y.cost
      · simp [price]
      · cases h : x.table.firstTicketChange y.table <;> simp [price,h]

/-- Distribution of the first differing offer under the shared draw weights.
Runs that stop without a difference contribute to `none`. -/
def exposure (start : S) : Distribution (Option (Record S × Change S)) :=
  let initial := Distribution.certain ({state := start} : Record S)
  let final := initial.evolve (old.untilChange new budget limit) limit
  (final.map fun r => (old.changeAt new budget limit r).map fun c => (r,c)).compact

/-- Chance of reaching a changed offer, measured before drawing its ticket. -/
def exposureChance (start : S) : Rat :=
  (old.exposure new budget limit start).probability Option.isSome

private def risk (r : Record S) (n : Nat) :=
  ((Distribution.certain r).evolve (old.untilChange new budget limit) n).probability
    fun q => (old.changeAt new budget limit q).isSome

private theorem risk_succ (r : Record S) (n : Nat) :
    old.risk new budget limit r (n+1) =
      (old.untilChange new budget limit r).expectation fun q => old.risk new budget limit q n := by
  simp only [risk,Distribution.probability,Distribution.expectation_evolve,
    Distribution.expectation_certain,Nat.repeat.eq_2]

private theorem risk_fixed (r : Record S) (n : Nat)
    (fixed : old.untilChange new budget limit r = .certain r) :
    old.risk new budget limit r n = if (old.changeAt new budget limit r).isSome then 1 else 0 := by
  induction n with
  | zero => exact Distribution.expectation_certain _ _
  | succ n ih => rw [risk_succ,fixed,Distribution.expectation_certain,ih]

private theorem risk_clean (r : Record S) (n : Nat)
    (zero : old.risk new budget limit r n = 0) :
    old.changeAt new budget limit r = none := by
  cases h : old.changeAt new budget limit r with
  | none => rfl
  | some c =>
    rw [risk_fixed old new budget limit r n (by simp [untilChange,h])] at zero
    simp [h] at zero

private theorem risk_next (r : Record S) (n : Nat)
    (clean : old.changeAt new budget limit r = none) :
    old.risk new budget limit r (n+1) = 0 ↔
      ∀ t q, old.takeTicket budget limit r t = some q → old.risk new budget limit q n = 0 := by
  cases offer : old.offer budget limit r with
  | error =>
    rw [risk_fixed old new budget limit r _ (by simp [untilChange,clean,offer])]
    simp [clean,takeTicket,offer,Except.toOption]
  | ok step =>
    rw [risk_succ]
    simp only [untilChange,clean,Option.isSome_none, Bool.false_eq_true, ite_false,offer,
      Distribution.expectation_map]
    rw [Distribution.expectation_eq_zero_iff_draw]
    case nonneg => intro a; exact (Distribution.probability_bounds _ _).1
    apply forall_congr'
    intro t
    cases h : step.table.draw? t <;> simp [takeTicket,offer,Except.toOption,h]

end

variable [DecidableEq S] [Hashable S]

private def key (x : Node S) := (x.1.state,x.1.spent,x.1.attempts)

private def expand (nodes : List (Node S)) :=
  distinctFirstBy key (nodes.flatMap (old.children budget limit))

private theorem expand_layer {start : S} {n : Nat} {nodes : List (Node S)}
    (layer : old.Layer budget limit start n nodes) :
    old.Layer budget limit start (n+1) (old.expand budget limit nodes) := by
  constructor
  · intro y mem
    obtain ⟨x,atX,child⟩ := List.mem_flatMap.mp (distinctFirstBy_subset key _ mem)
    obtain ⟨t,eq,ok⟩ := old.child_sound budget limit child
    obtain ⟨len,prev⟩ := layer.1 x atX
    simp [eq,len,walk,prev,ok]
  · rintro (_|⟨t,ts⟩) len r ok
    · contradiction
    rw [walk,Option.bind_eq_some_iff] at ok
    obtain ⟨p,prev,hit⟩ := ok
    obtain ⟨rev,atP⟩ := layer.2 ts (by simpa using len) p prev
    obtain ⟨path,child⟩ := old.child_cover budget limit hit rev
    have all : (r,path) ∈ nodes.flatMap (old.children budget limit) :=
      List.mem_flatMap.mpr ⟨_,atP,child⟩
    obtain ⟨⟨q,ys⟩,mem,same⟩ := List.mem_map.mp
      (distinctFirstBy_cover key _ (List.mem_map_of_mem all))
    have eq : q = r := by cases q; cases r; simp [key] at same; grind
    exact ⟨ys,eq ▸ mem⟩

private def inspect (x : Node S) :=
  (old.changeAt new budget limit x.1).map fun c =>
    (⟨x.2.reverse,x.1,c⟩ : PatchWitness S)

private def search (nodes : List (Node S)) : Nat → Option (PatchWitness S)
  | 0 => nodes.findSome? (old.inspect new budget limit)
  | n+1 =>
    match nodes.findSome? (old.inspect new budget limit) with
    | some w => some w
    | none =>
      if nodes.isEmpty then none
      else search (old.expand budget limit nodes) n

/-- Compare offers in breadth-first order. Merge paths only when state,
spending and attempt count agree. Never enumerate the individual tickets. -/
def firstChange (start : S) :=
  old.search new budget limit [({state := start},[])] limit

private theorem search_succ (nodes : List (Node S)) (fuel : Nat) :
    old.search new budget limit nodes (fuel+1) =
      match nodes.findSome? (old.inspect new budget limit) with
      | some w => some w
      | none => old.search new budget limit (old.expand budget limit nodes) fuel := by
  cases nodes with
  | nil =>
    have empty : old.expand budget limit [] = [] := by
      exact List.eq_nil_iff_forall_not_mem.mpr fun x h =>
        List.not_mem_nil (distinctFirstBy_subset key _ h)
    rw [search,empty]
    cases fuel <;> rfl
  | cons => rw [search]; rfl

/-- Every shorter ticket log agrees on the next offer, including the choice
to stop. A clean comparison covers all executable logs from the old policy. -/
def PatchSpec (start : S) : Option (PatchWitness S) → Prop
  | none => ∀ ts r, old.followTickets budget limit start ts = some r →
      old.changeAt new budget limit r = none
  | some w => old.followTickets budget limit start w.tickets = some w.atRecord ∧
      old.changeAt new budget limit w.atRecord = some w.change ∧
      ∀ ts r, old.followTickets budget limit start ts = some r →
        ts.length < w.tickets.length → old.changeAt new budget limit r = none

private theorem search_spec (start : S) (fuel n : Nat) (nodes : List (Node S))
    (depth : n + fuel = limit) (layer : old.Layer budget limit start n nodes)
    (prior : ∀ ts r, old.followTickets budget limit start ts = some r →
      ts.length < n → old.changeAt new budget limit r = none) :
    old.PatchSpec new budget limit start (old.search new budget limit nodes fuel) := by
  induction fuel generalizing n nodes with
  | _ =>
    cases result : nodes.findSome? (old.inspect new budget limit) with
    | some w =>
      have done : ∀ k, old.search new budget limit nodes k = some w := by
        intro k
        cases k <;> rw [search,result] <;> rfl
      rw [done,PatchSpec]
      obtain ⟨x,mem,eq⟩ := List.exists_of_findSome?_eq_some result
      obtain ⟨c,atChange,rfl⟩ := Option.map_eq_some_iff.mp eq
      obtain ⟨len,walked⟩ := layer.1 x mem
      exact ⟨by simpa [followTickets] using walked,atChange,
        fun ts r h lt => prior ts r h (by simpa [len] using lt)⟩
    | none =>
      have clear : ∀ ts r, old.followTickets budget limit start ts = some r →
          ts.length < n+1 → old.changeAt new budget limit r = none := by
        intro ts r h lt
        by_cases shorter : ts.length < n
        · exact prior ts r h shorter
        obtain ⟨rev,mem⟩ := layer.2 ts.reverse (by simp; omega) r h
        simpa [inspect] using List.findSome?_eq_none_iff.mp result _ mem
      first
      | rw [search,result,PatchSpec]
        intro ts r h
        have bound := (old.walk_bound budget limit start ts.reverse h).2
        rw [List.length_reverse] at bound
        exact clear ts r h (by omega)
      | rw [search_succ,result]
        rename_i remaining ih
        exact ih (n+1) _ (by omega) (old.expand_layer budget limit layer) clear

theorem firstChange_spec (start : S) :
    old.PatchSpec new budget limit start (old.firstChange new budget limit start) := by
  apply old.search_spec new budget limit start limit 0 _ (Nat.zero_add _)
  · constructor
    · simp [walk]
    · intro ts len r ok
      simp at len
      subst ts
      simp [walk] at ok
      subst r
      exact ⟨[],by simp⟩
  · simp

omit [Hashable S] in
private theorem takeTicket_eq {r : Record S} (same : old.changeAt new budget limit r = none)
    (t : Nat) : old.takeTicket budget limit r t = new.takeTicket budget limit r t := by
  rw [changeAt_eq_none] at same
  unfold takeTicket
  cases x : old.offer budget limit r <;> cases y : new.offer budget limit r <;>
    simp [x,y,Except.toOption] at same ⊢
  rw [same.1,same.2 t]

omit [Hashable S] in
private theorem follow_eq (start : S) (tickets : List Nat)
    (prior : ∀ ts r, old.followTickets budget limit start ts = some r →
      ts.length < tickets.length → old.changeAt new budget limit r = none) :
    old.followTickets budget limit start tickets = new.followTickets budget limit start tickets := by
  unfold followTickets at *
  rw [← List.length_reverse (as := tickets)] at prior
  generalize tickets.reverse = rev at *
  induction rev with
  | nil => rfl
  | cons t ts ih =>
    rw [walk,walk,← ih (fun path r ok lt => prior path r ok (by simp; omega))]
    cases h : old.walk budget limit start ts with
    | none => rfl
    | some r =>
      have same := prior ts.reverse r (by simpa using h) (by simp)
      exact old.takeTicket_eq new budget limit same t

/-- The witness prefix replays to the same record on both versions. -/
theorem firstChange_some {start : S} {w : PatchWitness S}
    (hit : old.firstChange new budget limit start = some w) :
    old.followTickets budget limit start w.tickets = some w.atRecord ∧
    new.followTickets budget limit start w.tickets = some w.atRecord ∧
    old.changeAt new budget limit w.atRecord = some w.change ∧
    ∀ ts r, old.followTickets budget limit start ts = some r →
      ts.length < w.tickets.length → old.changeAt new budget limit r = none := by
  have spec := old.firstChange_spec new budget limit start
  rw [hit,PatchSpec] at spec
  exact ⟨spec.1,(old.follow_eq new budget limit start w.tickets spec.2.2).symm.trans spec.1,spec.2⟩

/-- A clean comparison preserves all ticket logs in both directions, even
invalid ones, and the next offer at every reachable record. -/
theorem firstChange_eq_none_iff (start : S) :
    old.firstChange new budget limit start = none ↔
      ∀ ts, old.followTickets budget limit start ts = new.followTickets budget limit start ts ∧
        ∀ r, old.followTickets budget limit start ts = some r →
          old.changeAt new budget limit r = none := by
  constructor
  · intro clean ts
    have spec := old.firstChange_spec new budget limit start
    rw [clean,PatchSpec] at spec
    exact ⟨old.follow_eq new budget limit start ts (fun p r h _ => spec p r h),spec ts⟩
  · intro agree
    cases h : old.firstChange new budget limit start with
    | none => rfl
    | some w =>
      obtain ⟨a,_,bad,_⟩ := old.firstChange_some new budget limit h
      rw [(agree _).2 _ a] at bad
      contradiction

/-- A patch has zero exposure exactly when the ticket search finds no witness. -/
theorem exposureChance_eq_zero_iff (start : S) :
    old.exposureChance new budget limit start = 0 ↔
      old.firstChange new budget limit start = none := by
  simp only [exposureChance,exposure,Distribution.expectation_compact,Distribution.probability,
    Distribution.expectation_map,Option.isSome_map]
  change old.risk new budget limit {state := start} limit = 0 ↔ _
  constructor
  · intro zero
    have along (ts : List Nat) (r : Record S) (hit : old.walk budget limit start ts = some r) :
        old.risk new budget limit r (limit-ts.length) = 0 := by
      induction ts generalizing r with
      | nil => simp [walk] at hit; subst r; exact zero
      | cons t ts ih =>
        have bound := (old.walk_bound budget limit start _ hit).2
        rw [walk,Option.bind_eq_some_iff] at hit
        obtain ⟨q,prev,draw⟩ := hit
        have safe := ih q prev
        have clean := old.risk_clean new budget limit q _ safe
        rw [show limit-ts.length = limit-(t::ts).length+1 by
          simp only [List.length_cons] at *; omega] at safe
        exact (old.risk_next new budget limit q _ clean).mp safe t r draw
    cases h : old.firstChange new budget limit start with
    | none => rfl
    | some w =>
      obtain ⟨hit,_,bad,_⟩ := old.firstChange_some new budget limit h
      rw [old.risk_clean new budget limit _ _ (along w.tickets.reverse _ hit)] at bad
      contradiction
  · intro noneFound
    have cleanAt (ts : List Nat) (r : Record S) (hit : old.walk budget limit start ts = some r) :=
      ((old.firstChange_eq_none_iff new budget limit start).mp noneFound
        ts.reverse).2 r (by simpa [followTickets] using hit)
    have safe (n : Nat) (ts : List Nat) (r : Record S)
        (hit : old.walk budget limit start ts = some r) : old.risk new budget limit r n = 0 := by
      induction n generalizing ts r with
      | zero =>
        unfold risk
        rw [Distribution.probability,Distribution.expectation_evolve,
          Distribution.expectation_certain]
        simp [Nat.repeat,cleanAt ts r hit]
      | succ n ih =>
        apply (old.risk_next new budget limit r n (cleanAt ts r hit)).mpr
        intro t q draw
        have next : old.walk budget limit start (t::ts) = some q := by simp [walk,hit,draw]
        exact ih _ _ next
    exact safe limit [] _ rfl

end Gamelib.AttemptPolicy
