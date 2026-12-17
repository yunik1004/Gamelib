import Gamelib.Time.Schedule.Debounce.Bounded

namespace GamelibTest.DebounceBounded
open Gamelib
open Gamelib.Timeline.Debouncer

private abbrev Rows := Timeline Nat Nat
private def start := Bounded.start (K := Nat) 3

#guard start.size == 0 && start.through == none && start.limit == 3
#guard match start.push id 4 [] with
  | .error (.overLimit 4 3) => true
  | _ => false

-- A short gap in the second batch must not discard the first key's timestamp.
private def prepared : Option (Bounded Nat) := do
  let (first,_) ← (start.push id 0 [⟨0,7⟩]).toOption
  let (second,_) ← (first.push id 1 [⟨2,8⟩]).toOption
  return second

#guard prepared.any fun s =>
  s.size == 2 && s.lastAccepted? 7 == some 0 && s.lastAccepted? 8 == some 2 &&
    (s.push id 3 [⟨2,7⟩,⟨3,7⟩]).toOption.map Prod.snd == some [⟨3,7⟩]
#guard prepared.any fun s =>
  match s.push id 4 [⟨1,8⟩] with
  | .error (.overLimit 4 3) => true
  | _ => false
#guard prepared.any fun s =>
  match s.push id 3 [⟨1,8⟩] with
  | .error .backward => (s.push id 3 [⟨2,8⟩]).toOption.map Prod.snd == some []
  | _ => false
#guard match start.push id 3 [⟨0,7⟩,⟨2,7⟩,⟨1,8⟩] with
  | .error .backward => true
  | _ => false

-- A suppressed hit at tick 3 expires key 7 and prevents a rewind to tick 2.
#guard prepared.any fun s =>
  (s.push id 3 [⟨3,8⟩]).toOption.any fun (next,out) =>
    out.isEmpty && next.through == some 3 && next.size == 1 &&
      next.lastAccepted? 7 == none && next.lastAccepted? 8 == some 2 &&
      match next.push id 0 [⟨2,7⟩] with
      | .error .backward => true
      | _ => false

#guard ((Bounded.start (K := Nat) 0).push id 0 [⟨1,9⟩,⟨1,9⟩]).toOption.any fun (s,out) =>
  out == [⟨1,9⟩,⟨1,9⟩] && s.size == 0 && s.through == some 1 &&
    match s.push id 1 [] with
    | .error (.overLimit 1 0) => true
    | _ => false

-- The retention limit counts ticks, even when many keys share the same tick.
#guard ((Bounded.start (K := Nat) 1).push id 1 [⟨7,0⟩,⟨7,1⟩,⟨7,2⟩]).toOption.any fun (s,_) =>
  (s.push id 0 []).toOption.any fun (next,out) =>
    next.size == 3 && next.through == some 7 && out.isEmpty

-- Branch on delay, key and requested gap after each accepted batch.
-- The reference stream retains all timestamps throughout the trace.
private def compare (full : Timeline.Debouncer Nat) (small : Bounded Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    [0,1,2].all fun delay => [0,1].all fun k => [0,1,2].all fun gap =>
      let now := full.through.getD 0 + delay
      let xs : Rows := [⟨now,k⟩]
      match full.push id gap xs, small.push id gap xs with
      | some (next,expected), .ok (updated,actual) =>
        let active := fun p => (next.lastAccepted? p).filter (fun t => now < t + 2)
        actual == expected && updated.limit == 2 && updated.through == some now &&
          updated.size == ([0,1].filterMap active).length &&
          ([0,1].all fun p => updated.lastAccepted? p == active p) &&
          compare next updated n
      | _,_ => false

#guard compare {} (Bounded.start 2) 4

-- Compare every batch separately. An invalid timestamp rejects the remaining log.
private def replay {S E : Type}
    (step : S → Nat → Timeline Nat E → Option (S × Timeline Nat E))
    (state : S) : List (Nat × Timeline Nat E) → Option (List (Timeline Nat E))
  | [] => some []
  | (gap,xs) :: rest => do
    let (next,out) ← step state gap xs
    return out :: (← replay step next rest)

example {E K : Type} [DecidableEq K] [Hashable K] (key : E → K)
    (small : Bounded K) (full : Timeline.Debouncer K)
    (same : small.Matches full) (log : List (Nat × Timeline Nat E))
    (within : ∀ batch ∈ log, batch.1 ≤ small.limit) :
    replay (fun s g xs => (s.push key g xs).toOption) small log =
      replay (fun s g xs => s.push key g xs) full log := by
  induction log generalizing small full with
  | nil => rfl
  | cons batch rest ih =>
    obtain ⟨g,xs⟩ := batch
    have legal : g ≤ small.limit := within _ List.mem_cons_self
    rw [replay,replay]
    cases h : full.push key g xs with
    | none =>
      have eq := small.push_output key g xs same legal
      rw [h] at eq
      have reject : (small.push key g xs).toOption = none := by simpa using eq
      rw [reject]
      rfl
    | some pair =>
      obtain ⟨next,out⟩ := pair
      obtain ⟨updated,step,limit,agree⟩ := small.push_matches key g xs same legal h
      have tail := ih updated next agree (fun b hb => limit.symm ▸ within b (List.mem_cons_of_mem _ hb))
      rw [step]
      exact congrArg (fun result => result.bind (fun rows => some (out :: rows))) tail

end GamelibTest.DebounceBounded
