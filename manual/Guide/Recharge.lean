import VersoManual
import Gamelib.Simulation.ClockCues
import Gamelib.Time.RechargeRegions

open Verso.Genre Manual InlineLean
open Gamelib Gamelib.System

set_option verso.code.warnLineLength 80

#doc (Manual) "Recharge and cooldowns" =>
%%%
tag := "recharge"
%%%

Measure delays and recharge periods in ticks.
Each example starts from its own full pool.

# Size a pool of rechargeable uses
%%%
tag := "recharge-size-a-pool-of-rechargeable-uses"
%%%

A dash stores up to three uses. One use returns every five ticks until the pool fills. A dash that costs two uses must pay both at once. Supply each request as the elapsed ticks since the previous attempt and the number of uses to spend. Measure the first delay from the start of the trace.

Import `Gamelib.Time.Recharge`.

```lean
namespace Serial
open Gamelib
def dash : Recharge := ⟨3,5,by decide⟩
def attempts : List Recharge.Request :=
  [⟨0,2⟩,⟨4,2⟩,⟨1,2⟩,⟨0,4⟩,⟨9,2⟩,⟨1,2⟩]

def result := dash.full.run attempts
#guard result.2 == [⟨1,1,some 1⟩,⟨3,0,none⟩,⟨4,1,some 1⟩]
#guard result.1.available == 0
#guard result.1.waitFor 2 == some 10
#guard Recharge.minimumCapacity 5 attempts == 11
end Serial
```

At tick 4, the second request needs two uses and only one remains. The rejection preserves four ticks of progress. One tick later the next request succeeds. Each rejection records the zero-based request index, available uses and the shortest additional wait assuming no intervening spending. A wait of `none` means the request exceeds capacity. Rejections never delay later requests.

The trace requests 14 uses over 15 ticks. To accept every request at its original time, start with 11 uses and recover three along the way. For other traces, an earlier burst can determine the minimum. {name}`Recharge.minimumCapacity_spec` proves that a full pool accepts the entire trace exactly when its capacity reaches the computed minimum.

For live state, call `advance` before `spend?`. Spending while a charge is in progress preserves that progress. Extra time at full capacity earns nothing. `debt` counts ticks to full, so you can resume from `result.1` without replaying earlier requests. Use zero elapsed ticks during a pause or between simultaneous requests. The pool processes ties in input order. For a single cooldown per key, see {ref "audio-debounce-sound-triggers"}[the footstep example].

# Recharge spent uses independently
%%%
tag := "recharge-recharge-spent-uses-independently"
%%%

Use `parallelFull` when each spent use starts its own timer. Spending three uses at tick 0 restores all three at tick 5 for a five-tick period. With serial recharge, one use returns at each of ticks 5, 10 and 15.

Import `Gamelib.Time.ParallelRecharge`.

```lean
namespace Parallel
open Gamelib
def dash : Recharge := ⟨3,5,by decide⟩
def attempts : List Recharge.Request :=
  [⟨0,2⟩,⟨4,2⟩,⟨1,2⟩,⟨0,4⟩,⟨9,2⟩,⟨1,2⟩]

def result := dash.parallelFull.run attempts
#guard result.2 == [⟨1,1,some 1⟩,⟨3,1,none⟩,⟨5,1,some 4⟩]
#guard result.1.available == 1
#guard result.1.waitFor 3 == some 4
#guard Recharge.Parallel.minimumCapacity 5 attempts == 8
#guard Recharge.minimumCapacity 5 attempts == 11
end Parallel
```

At tick 5, the two uses spent at tick 0 return before the requests at that tick. The requests at ticks 4 and 5 cost eight uses in total. Starting with eight lets the player pay for all of them. The three-use pool in the example rejects some requests, which changes how many uses return later.

Use `advance`, `spend?` and `waitFor` as with serial recharge. Each accepted positive request adds one batch to the queue regardless of its amount. The queue releases batches in due order. A rejected request keeps the timers running. `Parallel.waitFor_spec` gives the earliest delay with no intervening spending. `Parallel.minimumCapacity_spec` proves the capacity threshold for the entire trace from a full pool.

## Signal parallel charge returns
%%%
tag := "recharge-signal-parallel-charge-returns"
%%%

Two dashes at tick 0 consume all available uses. Both return at tick 3. The player can immediately spend both again.

Import `Gamelib.Simulation.ClockCues`.

```lean
namespace Signals
open Gamelib Gamelib.System
def dash : Recharge := ⟨2,3,by decide⟩
def game : Gamelib.System (Recharge.Parallel dash) Nat Nat :=
  ⟨dash.parallelFull,fun s n =>
    (s.spend? n).map fun after => ⟨after,[n]⟩⟩
def start := game.clockedRecording (.parallelRecharge dash)

#guard (start.resume [⟨0,1⟩,⟨0,1⟩,⟨3,2⟩]).toOption.any fun r =>
  let read := r.readCues (.parallelRestored dash)
  read 0 7 == [⟨0,.inr 1⟩,⟨0,.inr 1⟩,⟨3,.inl 2⟩,⟨3,.inr 2⟩,⟨6,.inl 2⟩]
end Signals
```

{name}`Clock.Cues.parallelRestored` emits one `.inl` signal per restoration tick. Its payload is the total available after every batch due at that tick returns and before the first input. In this example each `.inr` signal reports the amount spent. The recording stops at the first rejected request. Use `Parallel.run` to continue after rejections and collect them all.

{name}`Clock.Cues.parallelRestored_due` proves that a forecast falls within a delay exactly when waiting that long increases availability. `Parallel.advance_add` proves that splitting a delay preserves the entire queue. {name}`Clock.parallelRecharge` preserves the queue representation for zero elapsed time. {name}`Clock.parallel_available` proves agreement with `Parallel.advance` on the available count for every duration.

# Compare recharge policies
%%%
tag := "recharge-compare-recharge-policies"
%%%

Start both pools full and keep the same period and request times. If serial recharge accepts the whole trace, parallel recharge accepts it too. Afterward, the parallel pool has at least as many uses available at every idle tick. Any next request that can succeed under serial recharge can succeed at least as soon under parallel recharge.

Import `Gamelib.Time.ParallelRecharge`.

```lean
namespace Compare
open Gamelib
example (rs : List Recharge.Request) :
    Recharge.Parallel.minimumCapacity 5 rs ≤ Recharge.minimumCapacity 5 rs :=
  Recharge.parallel_minimum_le_serial 5 rs

def dash : Recharge := ⟨3,5,by decide⟩
def burst : List Recharge.Request := [⟨0,3⟩,⟨5,1⟩]

example : ∃ d, (dash.parallelFull.run burst).1.waitFor 2 = some d ∧ d ≤ 10 :=
  Recharge.parallel_wait_le_serial dash burst (by decide) (by decide)

#guard (dash.full.run burst).1.waitFor 2 == some 10
#guard (dash.parallelFull.run burst).1.waitFor 2 == some 0
end Compare
```

Use {name}`Recharge.parallel_of_serial` for the acceptance and availability guarantees. If the serial pool rejects a request, compare the two rejection logs before comparing balances. For example, spend three uses at tick 0 and request three more at tick 5. The serial pool rejects the second request and keeps one use. The parallel pool accepts it and has none left. Only the serial pool can pay for another use at that same tick.

# Find the longest recharge period
%%%
tag := "recharge-find-the-longest-recharge-period"
%%%

A player needs three dashes at tick 0 and three more at tick 10. With storage for three uses, serial recharge must restore one use every three ticks or faster. Parallel timers can take ten ticks because all three uses return together.

Import `Gamelib.Time.RechargePeriod`.

```lean
namespace Period
open Gamelib
def dashes : List Recharge.Request := [⟨0,3⟩,⟨10,3⟩]

#guard Recharge.Mode.serial.periodLimit 3 dashes == .through 3
#guard Recharge.Mode.parallel.periodLimit 3 dashes == .through 10
#guard Recharge.Mode.serial.periodLimit 2 dashes == .impossible
#guard Recharge.Mode.parallel.periodLimit 6 dashes == .unbounded

def limit := Recharge.Mode.serial.periodLimit 3 dashes
#guard limit.allows 3
#guard !limit.allows 4
end Period
```

Pass the storage capacity and a list of requests to `periodLimit`. Start from a full pool. A result of `.through n` accepts periods from 1 through `n`, inclusive. With `.impossible`, even a one-tick period leaves a request unpaid. With `.unbounded`, the initial stock covers the entire trace. All three cases exclude zero.

`Mode.allows_iff` proves that a period passes exactly when replay has no rejections. Longer periods cannot reduce the capacity needed for either mode. If the player must recover at least one use, the search can rule out periods longer than the trace and use binary search within that bound.

# Tune one period against several play patterns
%%%
tag := "recharge-tune-one-period-against-several-play-patterns"
%%%

A three-use dash should allow a second burst of three after ten ticks and reject it after six. With serial recharge, only a three-tick period satisfies both requirements.

Import `Gamelib.Time.RechargeTuning`.

```lean
namespace Trials
open Gamelib
def normal : Recharge.Trial :=
  ⟨"normal",.serial,3,[⟨0,3⟩,⟨10,3⟩],.acceptAll⟩
def rapid : Recharge.Trial :=
  ⟨"rapid",.serial,3,[⟨0,3⟩],.rejectNext ⟨6,3⟩⟩

#guard (Recharge.tune [normal,rapid]).any fun b =>
  b.first == 3 && b.stop == some 4

def incompatible := [normal,{rapid with mode := .parallel}]
#guard (Recharge.tune incompatible).isNone
private def checkResult1 : Bool :=
  (Band.conflict (incompatible.map Recharge.Trial.periods)).any
      fun (a,b) =>
        (a.label,b.label) == ("rapid","normal")
#guard checkResult1
end Trials
```

Each trial starts full and supplies its own mode, capacity and requests. All trials share the period. Choose the expectation that matches the play pattern.

* `.acceptAll` requires every request to succeed.
* `.rejectSome` requires at least one rejection anywhere in the trace.
* `.rejectNext r` requires every listed request to succeed and then rejects `r`. Measure its delay from the last listed request.

{name}`Recharge.tune` returns `none` when no positive period works. A successful band includes `first` and excludes `stop`. A missing stop leaves the upper end open. With no trials the band starts at one and has no stop. {name}`Recharge.tune_spec` proves that the band contains exactly the periods that satisfy all trials.

In the incompatible case, parallel timers need at least seven ticks to reject the rapid burst. The normal burst requires a period of at most three. Use distinct labels to identify the conflicting rows. {name}`Band.conflict` returns two rows that share no input. An impossible row can conflict with itself.

For other integer rules, use `base.common limits` to intersect a base band with every restriction. The result retains the base label and output. {name}`Band.common_spec` and {name}`Band.conflict_spec` cover empty lists and unbounded ranges.

# Tune storage at a fixed recharge period
%%%
tag := "recharge-tune-storage-at-a-fixed-recharge-period"
%%%

Keep the four-tick period and change how many uses the pool stores. After spending three uses, the player must be able to spend three again after ten ticks but must fail after six.

Import `Gamelib.Time.RechargeTuning`.

```lean
namespace Storage
open Gamelib
def normal : Recharge.Trial :=
  ⟨"normal",.serial,3,[⟨0,3⟩,⟨10,3⟩],.acceptAll⟩
def rapid : Recharge.Trial :=
  ⟨"rapid",.serial,3,[⟨0,3⟩],.rejectNext ⟨6,3⟩⟩

def storage := Recharge.tuneCapacity 4 [normal,rapid]
#guard storage.any fun b => b.first == 4 && b.stop == some 5
#guard (storage.bind (·.closest? 3)) == some 4
#guard (Recharge.tuneCapacity 6 [normal,rapid]).isNone
#guard (Band.conflict ([normal,rapid].map (·.capacities 6))).isSome
end Storage
```

At four ticks per use, two uses return by tick 10 and one by tick 6. A full pool of four therefore meets both requirements. At six ticks per use, only one use returns by either deadline. No storage capacity can distinguish the two bursts.

`tuneCapacity` replaces each trial's original capacity with the same candidate. It preserves the mode, requests and expected outcome. The search includes zero. With no trials, all capacities qualify. `tuneCapacity_spec` proves that the resulting band covers exactly the capacities that satisfy every trial.

Use {name}`Band.closest?` to minimize the absolute change from the current setting. It returns the current value if possible, the nearest endpoint inside the band otherwise, and `none` for an empty band. {name}`Band.closest?_spec` proves the choice is unique.

# Tune period and storage together
%%%
tag := "recharge-tune-period-and-storage-together"
%%%

Start with two stored uses and a six-tick recharge period. A burst costs three uses. Require a second burst after ten ticks and reject it after six. Increasing storage alone cannot separate the bursts because both gaps restore one use. Changing the period alone leaves too little storage for the first burst.

Import `Gamelib.Time.RechargeRegions`.

```lean
namespace Joint
open Gamelib
def trials : List Recharge.Trial :=
  [⟨"normal",.serial,2,[⟨0,3⟩,⟨10,3⟩],.acceptAll⟩,
   ⟨"rapid",.serial,2,[⟨0,3⟩],.rejectNext ⟨6,3⟩⟩]

def change : Recharge.Adjustment := { original := ⟨2,6,by decide⟩ }

#guard (change.fit trials).any fun p => p.capacity == 4 && p.period == 5
#guard (({change with perUse := 3} : Recharge.Adjustment).fit trials).any
    fun p =>
      p.capacity == 3 && p.period == 3
#guard (Recharge.regions trials).length == 3
end Joint
```

Both functions replace every trial's capacity and period with a shared pair. Each trial keeps its recharge mode. For these trials, {name}`Recharge.regions` returns three choices of storage, each with a band of periods.

* Store three uses with a period of three ticks.
* Store four uses with a period of four or five ticks.
* Store five uses with a period from seven through ten ticks.

A region combines two bands with exclusive stops. Any pair inside the region works. A missing stop leaves that dimension unbounded. An empty list rules out every pair. `regions_spec` proves coverage in both directions. The search advances to the next period where a trace needs more storage. It includes the extended trace for `.rejectNext` and skips gaps where no setting works. The number of steps depends on how often the storage requirements change.

`Adjustment.fit` minimizes the sum of the absolute changes in period and capacity, weighted by `perTick` and `perUse`. Both default to one. Zero makes a change free. The search takes the closest pair in each region and keeps the first region in period order on ties. `Adjustment.fit_spec` proves minimum cost over all feasible pairs. A result of `none` means no pair works.

# Diagnose a failed trial
%%%
tag := "recharge-diagnose-a-failed-trial"
%%%

Use `audit` to check one period with the capacity in each trial. Use `auditPool` to test a single capacity and period across all trials. Each trial keeps its own recharge mode.

Import `Gamelib.Time.RechargeTuning`.

```lean
namespace Audit
open Gamelib
def normal : Recharge.Trial :=
  ⟨"normal",.serial,3,[⟨0,3⟩,⟨10,3⟩],.acceptAll⟩
def rapid : Recharge.Trial :=
  ⟨"rapid",.serial,3,[⟨0,3⟩],.rejectNext ⟨6,3⟩⟩

#guard Recharge.audit 4 [normal,rapid] == [(normal,some ⟨1,2,some 2⟩)]
#guard Recharge.audit 2 [normal,rapid] == [(rapid,none)]
#guard Recharge.auditPool ⟨4,4,by decide⟩ [normal,rapid] == []
end Audit
```

At four ticks per use, the normal burst fails at request index 1. Two uses remain and the player needs two more ticks to recover the third. At two ticks per use, the rapid burst succeeds when the trial requires a rejection.

Both functions return failing trials in input order, including duplicates. Each pair contains the trial with the tested capacity and the first observed rejection. Distinguish two kinds of missing data.

* `(trial, none)` means every request succeeded when the trial required a rejection.
* `(trial, some ⟨index, available, none⟩)` means the rejected request exceeds capacity. Waiting cannot make it affordable.

Look up the rejected request with `trial.script[index]?`. For `.rejectNext`, the script includes the final attempt. A rejection before that attempt fails the trial. `Mode.first?` stops at the first denial and `Mode.first?_eq` proves agreement with the full replay log. Use `tune_iff_audit` and `regions_iff_auditPool` to relate empty failure lists to the computed settings.
