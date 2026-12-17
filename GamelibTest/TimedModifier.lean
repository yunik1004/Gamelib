import Gamelib.Time.TimedModifier

namespace GamelibTest.TimedModifier
open Gamelib Gamelib.TimedEffect

private abbrev Bonus := TimedEffect Nat (List Modifier)

private def entries : List Bonus :=
  [⟨0,⟨4,6,by decide⟩,[.multiply 3]⟩,⟨0,⟨0,10,by decide⟩,[.add 2]⟩,
   ⟨1,⟨2,8,by decide⟩,[.add 1]⟩,⟨0,⟨4,5,by decide⟩,[.add (-1/2)]⟩]

private def mixed := compile (fun k => if k == 0 then .replace else .stack) entries

#guard value mixed 4 3 == 7
#guard value mixed 4 4 == 9/2
#guard value mixed 4 5 == 5
#guard value mixed 4 8 == 4
#guard firstFailure? mixed 4 (· ≥ 5) == some 4
#guard firstFailure? mixed 4 (· ≥ 4) == none
#guard firstFailure? mixed 4 (· > 6) == some 0
#guard value (compile (fun _ => .stack) entries) 4 4 == 41/2
#guard value (compile (fun _ => .limit 2) entries) 4 4 == 21
#guard value (compile (fun _ => .limit 0) entries) 4 4 == 4

private def bases : Interval Rat := ⟨-1,2,by decide⟩
private def reversal := compile (fun _ => .stack)
  ([⟨0,⟨3,5,by decide⟩,[.multiply (-2),.round .up]⟩] : List Bonus)
#guard firstRangeFailure? reversal bases ⟨-4,2,by decide⟩ == none
#guard firstRangeFailure? reversal bases ⟨-3,2,by decide⟩ == some 3
#guard firstRangeFailure? reversal bases ⟨-1,1,by decide⟩ == some 0
#guard !(firstRangeFailure? reversal bases ⟨-3,2,by decide⟩).any (· ≤ 2)
#guard (firstRangeFailure? reversal bases ⟨-3,2,by decide⟩).any (· ≤ 3)

example (bound : Nat) (allowed : Interval Rat) :
    (firstRangeFailure? reversal bases allowed).any (· ≤ bound) ↔
      ∃ t ≤ bound, ∃ x, bases.contains x ∧ ¬ allowed.contains (value reversal x t) :=
  (firstRangeFailure_first reversal bases allowed).by_deadline bound

example (bound : Nat) (ok : Rat → Bool) :
    (firstFailure? mixed 4 ok).any (· ≤ bound) ↔
      ∃ t ≤ bound, ok (value mixed 4 t) = false :=
  (firstFailure_first mixed 4 ok).by_deadline bound

#guard firstRangeFailure? mixed ⟨4,4,by decide⟩ ⟨4,7,by decide⟩ == none

private def shield := compile (fun _ => .stack)
  ([⟨0,⟨0,10^15,by decide⟩,[.atLeast 0]⟩] : List Bonus)
#guard firstRangeFailure? shield bases ⟨0,2,by decide⟩ == some (10^15)

-- All effects expire by tick 5. Compare the boundary search with six direct ticks.
private def checkRange (i : Nat) :=
  let changes := fun (n : Nat) => ([.add (1/3),.multiply (-3/2),.round .up,.round .down,
    .atMost 1,.atLeast (-1),.set (5/2)] : List Modifier)[n % 7]' (by simp; omega)
  let xs : List Bonus := [⟨0,⟨1,4,by decide⟩,[changes i]⟩,
    ⟨1,⟨2,5,by decide⟩,[changes (i/7),changes (i/49)]⟩]
  let plan := compile (fun _ => .stack) xs
  let allowed : Interval Rat := ⟨-2,2,by decide⟩
  let direct := (List.range 6).find? fun t =>
    ([-1,-1/2,0,1/2,1,3/2,2] : List Rat).any fun x =>
      !decide (allowed.contains (Modifier.run x ((active plan t).flatMap (·.payload))))
  firstRangeFailure? plan bases allowed == direct

#guard (List.range 343).all checkRange

private def distant := compile (fun _ => .limit 1)
  ([⟨0,⟨0,10^15,by decide⟩,[.add 3]⟩,⟨0,⟨4,10^15+4,by decide⟩,[.add 10]⟩,
    ⟨0,⟨10^15,10^15+2,by decide⟩,[.add 1]⟩] : List Bonus)
#guard value distant 0 (10^15) == 1
#guard firstFailure? distant 0 (· > 0) == some (10^15+2)

#guard timeTo? distant 0 (10^15-1) 5 == some 3
#guard timeTo? distant 0 (10^15-1) 6 == none
#guard timeTo? mixed 4 4 10 == some 3
#guard total distant 0 0 (10^15+7) == 3 * 10^15 + 2
#guard total distant 0 (10^15-1) 3 == 5
#guard uptime distant 0 (· > 0) (10^15+7) == 10^15+2
#guard total mixed 4 4 0 == 0
#guard total mixed 4 3 3 == 33/2
#guard total mixed 4 10 3 == 12
#guard uptime mixed 4 (· ≥ 5) 10 == 7

-- Simulate expiration and admission tick by tick without clipping any window.
private def simulate (rule : Rule) (xs : List Bonus) (t : Nat) :=
  (List.range (t+1)).foldl (fun (live : List Bonus) tick =>
    let kept := live.filter (fun e => tick < e.slot.stop)
    (xs.filter (·.slot.start == tick)).foldl (fun state e =>
      match rule with
      | .stack => state ++ [e]
      | .replace => state.filter (·.key != e.key) ++ [e]
      | .limit n =>
        if (state.filter (·.key == e.key)).length < n then state ++ [e] else state) kept) []

private def compare (i : Nat) : Bool :=
  let rule : Rule := match i % 4 with
    | 0 => .stack
    | 1 => .replace
    | 2 => .limit 1
    | _ => .limit 2
  let xs := (List.range 4).map fun (j : Nat) =>
    let s := (i / 4 / 3^j) % 3
    let d := (i / 324 + j) % 3
    (⟨j%2,⟨s,s+d+1,by omega⟩,[.set j]⟩ : Bonus)
  let plan := compile (fun _ => rule) xs
  let rates := (List.range 6).map fun t =>
    Modifier.run (-1/3) ((simulate rule xs t).flatMap (·.payload))
  let start := i % 7
  total plan (-1/3) start (6-start) == (rates.drop start).sum &&
    uptime plan (-1/3) (· < 2) 6 == (rates.filter (· < 2)).length &&
    (List.range 6).all fun t =>
      (active plan t).map TimedEffect.payload == (simulate rule xs t).map TimedEffect.payload

#guard (List.range 972).all compare

private def policies : Nat → Rule
  | 0 => .replace
  | 1 => .limit 2
  | 2 => .stack
  | _ => .limit 1

private def summary (plan : Plan Nat Nat) :=
  plan.map fun b => (b.task.payload,b.slot.start,b.slot.stop)

private def simultaneous : List (TimedEffect Nat String) :=
  [⟨0,{start := 4, stop := 6},"same"⟩,⟨0,{start := 0, stop := 9},"same"⟩,
   ⟨1,{start := 2, stop := 6},"same"⟩,⟨1,{start := 2, stop := 4},"same"⟩,
   ⟨1,{start := 2, stop := 7},"same"⟩,⟨0,{start := 4, stop := 8},"same"⟩,
   ⟨1,{start := 4, stop := 5},"same"⟩]

private def report := audit policies simultaneous
#guard report.entries == [(1,.accepted),(2,.accepted),(3,.accepted),(4,.blocked 2 [2,3]),
  (0,.replaced [1]),(5,.replaced [0]),(6,.accepted)]
#guard report.plan.map (fun b => (b.task.payload.1,b.slot.stop)) ==
  [(1,4),(2,6),(3,4),(5,8),(6,5)]
#guard (audit (fun _ => .limit 0) simultaneous).entries.all (·.2 == .blocked 0 [])
#guard (audit policies ([] : List (TimedEffect Nat Nat))).entries.isEmpty

-- Admission order differs from source order. Request 0 disappears from the plan
-- when request 5 replaces it at the same tick.
#guard report.decision? 0 == some (.replaced [1])
#guard report.decision? 4 == some (.blocked 2 [2,3])
#guard report.decision? 6 == some .accepted
#guard report.decision? 7 == none
#guard report.firstBlocked? == some (4,.blocked 2 [2,3])
#guard (audit (fun _ => .limit 0) simultaneous).firstBlocked? == some (1,.blocked 0 [])
#guard (audit (fun _ => .replace) simultaneous).firstBlocked? == none
#guard (audit policies ([] : List (TimedEffect Nat Nat))).decision? 0 == none
#guard !report.noBlocks
#guard demand simultaneous 0 4 == 3 && count report.plan 0 4 == 1
#guard demand simultaneous 1 4 == 3 && count report.plan 1 4 == 2
#guard count (mapPlan Prod.snd report.plan) 1 6 == 0

private def separate (key : Nat) : Rule := if key == 0 then .limit 3 else .limit 0

#guard !(audit separate simultaneous).noBlocks
example (fits : requiredLimit simultaneous 0 ≤ 3) (t : Nat) :
    count (compile separate simultaneous) 0 t = demand simultaneous 0 t :=
  (count_eq_demand_iff separate simultaneous 0 3 rfl).mpr fits t

example : ¬ ∀ t, count (compile policies simultaneous) 1 t = demand simultaneous 1 t := by
  intro eq
  have cap := count_limit policies simultaneous 1 2 rfl 2
  rw [eq] at cap
  exact (by decide : ¬ demand simultaneous 1 2 ≤ 2) cap

#guard requiredLimit simultaneous 1 == 3
#guard peakTick simultaneous 1 == 2
#guard peakSources simultaneous 1 == [2,3,4]
#guard peakSources simultaneous 0 == [0,1,5]
#guard requiredLimit simultaneous 42 == 0
#guard peakTick simultaneous 42 == 0
#guard peakSources simultaneous 42 == []
#guard (audit (fun k => if k == 1 then .limit 3 else .replace) simultaneous).noBlocks

private def adjacent : List (TimedEffect Nat Unit) :=
  [⟨0,{start := 10^18, stop := 10^18+1},()⟩,⟨0,{start := 0, stop := 10^18},()⟩]

#guard count (compile (fun _ => .limit 1) adjacent) 0 (10^18) == 1
#guard count (compile (fun _ => .limit 1) adjacent) 0 (10^18+1) == 0
#guard requiredLimit adjacent 0 == 1
#guard peakSources adjacent 0 == [1]
#guard (audit (fun _ => .limit 1) adjacent).noBlocks

private def alternatives : List (TimedEffect Nat String) :=
  [⟨0,{start := 0, stop := 8},"long"⟩,⟨0,{start := 4, stop := 7},"late"⟩,
   ⟨1,{start := 3, stop := 5},"other"⟩,⟨0,{start := 1, stop := 4},"early"⟩]
#guard (selectKey alternatives 0 1).map TimedEffect.payload == ["late","early"]
#guard (selectKey alternatives 0 0).isEmpty
#guard (selectKey alternatives 2 1).isEmpty
#guard (audit (fun _ => .limit 1) (selectKey alternatives 0 1)).noBlocks
#guard (selectKey (numbered simultaneous) 1 2).map (·.payload.1) == [2,3,6]

#guard selectSources alternatives 0 1 == [1,3]
#guard selectSources alternatives 0 2 == [0,1,3]
#guard selectSources alternatives 0 0 == []
#guard selectSources alternatives 2 1 == []
#guard selectSources adjacent 0 1 == [0,1]
#guard selectSources simultaneous 1 2 == [2,3,6]
#guard selectSources (List.replicate 4 (⟨0,⟨1,2,by decide⟩,()⟩ : TimedEffect Nat Unit)) 0 2 == [0,1]

-- Replay only the currently active requests and drop expired entries before admission.
private def replay (xs : List (TimedEffect Nat Nat)) :=
  let sorted := xs.zipIdx.mergeSort fun x y => x.1.slot.start ≤ y.1.slot.start
  let step := fun (state : List (TimedEffect Nat Nat × Nat) × List (Nat × Decision)) (e,i) =>
    let kept := state.1.filter fun (x,_) => e.slot.start < x.slot.stop
    let group := kept.filter fun (x,_) => x.key == e.key
    let accept := fun ys d => (ys ++ [(e,i)],state.2 ++ [(i,d)])
    match policies e.key with
    | .stack => accept kept .accepted
    | .replace =>
      if group.isEmpty then accept kept .accepted
      else accept (kept.filter fun (x,_) => x.key != e.key) (.replaced (group.map Prod.snd))
    | .limit n =>
      if group.length < n then accept kept .accepted
      else (kept,state.2 ++ [(i,.blocked n (group.map Prod.snd))])
  (sorted.foldl step ([],[])).2

private def mixedCheck (i : Nat) : Bool :=
  let requests := (List.range 12).map fun j =>
    let t := (j * 5 + i / 64) % 7
    let k := (i / 4^(j%3) + j/3) % 4
    TimedEffect.mk k ⟨t,t+1+(j+i)%5,by omega⟩ j
  let ordered := requests.mergeSort fun a b => a.slot.start ≤ b.slot.start
  let log := audit policies requests
  let masked := requests.map (mapPayload fun _ => ())
  let maskedLog := audit policies masked
  let expected := replay requests
  let direct := summary (ordered.foldl (admit policies) [])
  let ids := fun k t => (requests.zipIdx.filter fun (e,_) =>
    e.key == k && e.slot.start ≤ t && t < e.slot.stop).map Prod.snd
  let peaks := fun k => (List.range 12).map fun t => (ids k t).length
  let checkPeak := fun k =>
    let loads := peaks k
    let peak := loads.foldl max 0
    let tick := loads.idxOf peak
    requiredLimit requests k == peak && peakTick requests k == tick &&
      peakSources requests k == ids k tick &&
      peakSources masked k == ids k tick
  let checkSelection := fun k limit =>
    let indices := selectSources requests k limit
    let retained := selectKey requests k limit
    indices == selectSources masked k limit &&
      indices == retained.map TimedEffect.payload &&
      ((indices.length == (requests.filter (·.key == k)).length) ==
        (requiredLimit requests k ≤ limit))
  checkPeak 1 && checkPeak 3 && checkSelection 1 2 && checkSelection 3 1 &&
    log.noBlocks == (requiredLimit requests 1 ≤ 2 && requiredLimit requests 3 ≤ 1) &&
    log.entries == expected &&
    log.firstBlocked? == expected.find? (fun entry => match entry.2 with
      | .blocked .. => true
      | _ => false) &&
    (expected.all fun entry => log.decision? entry.1 == some entry.2) &&
    log.decision? requests.length == none &&
    maskedLog.entries == log.entries &&
    summary (mapPlan Prod.fst maskedLog.plan) == summary (mapPlan Prod.fst log.plan) &&
    summary (mapPlan Prod.snd log.plan) == direct &&
    summary (compile policies requests) == direct

#guard (List.range 1024).all mixedCheck

-- A long-lived first entry must not force a scan of every expired booking.
private def longRun (n : Nat) :=
  let xs := (List.range n).map fun i =>
    TimedEffect.mk (i%3) ⟨i,i+6,by omega⟩ i
  compile policies (⟨3,⟨0,n+1,by omega⟩,n⟩ :: xs.reverse)

#guard (longRun 20000).map (·.task.payload) == 20000 :: List.range 20000

private def staggered := compile (fun _ => .stack) ((List.range 5000).map fun i =>
  TimedEffect.mk () ⟨i,i+5,by omega⟩ [Modifier.add 1])

#guard total staggered 0 0 5005 == 25000
#guard uptime staggered 0 (· > 0) 5005 == 5004
#guard firstFailure? staggered 0 (· > 0) == some 5004
#guard timeTo? staggered 0 0 25000 == some 5004

end GamelibTest.TimedModifier
