# Loading and scene transitions

[Module guide](Modules.md#loading-and-scene-transitions) · [Character assets](Assets.md) · [Audio and channel scheduling](Audio.md)

Use the same tick length for preparation, playback and loading. A booking includes its start and excludes its stop. Search bounds and preparation durations include both endpoints. Run each example in its own file with `lake env lean Check.lean`.

| Design question | Start here |
|---|---|
| Which assets share memory, and for how long? | [Memory over time](#memory-over-time) |
| What does it cost to release and reload an asset? | [Loading costs](#loading-costs) |
| When can the game switch scenes? | [Cut timing](#cut-timing) |
| Can the game hold a prepared scene until the next beat? | [Preparation and playback](#preparation-and-playback) |
| Which assets cause the peak, and how much memory is necessary? | [Budget all three transition phases](#budget-all-three-transition-phases) |

## Schedule a cut under audio and memory limits

The game can switch at tick 5 or 9. The audio bus accepts one new clip in any six ticks. The menu clip starts at tick 0, so starting the level clip at tick 5 would put both loads in the same window. Tick 9 works.

The graphics pool has eight MiB. Preparing a map takes two to four ticks. The result can wait up to four ticks for the cut. A request at tick 3 could finish at tick 5, when the four MiB map and five MiB preview would exceed the limit. A request at tick 4 keeps the three MiB staging buffer active at tick 5 and fits exactly.

```lean
import Gamelib.Time.Preparation
open Gamelib

def audio := (LoadBudget.start () 6 ([] : List String)).transitionRule
  [⟨(),"menu",⟨0,1,by decide⟩⟩] [⟨(),"level",⟨0,2,by decide⟩⟩] ⟨1,fun _ => 1⟩
def beats : List Cycle := [⟨5,4,by decide⟩]
def request := TransitionRule.during [⟨1,5,by decide⟩]
def duration : Interval Nat := ⟨2,4,by decide⟩
def background : List (Booking Unit String) := [⟨(),"preview",⟨5,6,by decide⟩⟩]
def graphics : TransitionRule.Resources String :=
  { preparing := ["staging"], waiting := ["map"], playing := ["map"], playTicks := 3 }
def cost (key : String) := if key == "map" then 4 else if key == "staging" then 3 else 5

#guard request.bufferedPlan? (.all []) duration beats 5 9 4 == some ⟨1,5⟩
#guard request.bufferedPlan? audio duration beats 5 9 4 == some ⟨3,9⟩
#guard graphics.plan? () background ⟨8,cost⟩ request audio duration beats 5 9 4 ==
  some ⟨4,9⟩
#guard graphics.plan? () background ⟨7,cost⟩ request audio duration beats 5 9 4 == none
```

The incoming audio schedule starts at local tick zero. The cut places that tick on the outgoing clock. The graphics background stays on the original clock throughout. The audio rule charges clip starts. The graphics pool charges each distinct live key on each tick, including the three ticks of playback after the cut.

Use [lead times](Audio.md#start-preparation-before-a-beat) when the scheduler controls preparation length. Use [buffered plans](Audio.md#hold-a-prepared-scene-until-the-beat) when one request and cut must work for every allowed duration.

## Memory over time

### Query one calendar at many ticks

Build an index once per resource pool when you need the active tasks at several ticks. In this schedule, two references to the menu coexist at tick 4. One expires at tick 5, when the next scene starts.

```lean
import Gamelib.Time.Capacity
open Gamelib

def slots : List (Booking String String) :=
  [⟨"video", "menu", {start := 2, stop := 5}⟩,
   ⟨"sound", "theme", {start := 1, stop := 9}⟩,
   ⟨"video", "next", {start := 5, stop := 8}⟩,
   ⟨"video", "menu", {start := 4, stop := 6}⟩]

def video := Capacity.index "video" slots
#guard [4,5,6,8].map video.lookup ==
  [["menu","menu"],["next","menu"],["next"],[]]
#guard Capacity.boundaries "video" slots == [2,5,8,4,6]
```

`Capacity.lookup_index` proves that each lookup returns the same list as `Capacity.activeAt`, preserving duplicates and input order. `Capacity.boundaries` keeps the first occurrence of each endpoint. Sort the endpoints if you need chronological order.

The index splits the input into consecutive groups. A query skips a group if the tick precedes its earliest start or reaches its last stop. Grouping nearby times helps when few bookings overlap. A query can still visit the whole index if many groups span the requested tick. For a single lookup, `Capacity.activeAt` scans the list without building an index.

### Minimize peak memory across loading windows

The menu texture stays loaded through tick 4. Both transition variants reuse it during the fade. The first variant loads the next texture at tick 3, while the second waits until tick 5. The two textures cost four and six units.

```lean
import Gamelib.Verification.Residency
open Gamelib

inductive Scene where
  | menu | early | late
  deriving BEq

def windows : Scene → List (Booking Unit String)
  | .menu => [⟨(),"menu",⟨0,5,by decide⟩⟩]
  | .early => [⟨(),"menu",⟨3,5,by decide⟩⟩,⟨(),"next",⟨3,9,by decide⟩⟩]
  | .late => [⟨(),"menu",⟨3,5,by decide⟩⟩,⟨(),"next",⟨5,9,by decide⟩⟩]

def pool : Capacity String := ⟨7,fun key => if key == "menu" then 4 else 6⟩
def objective := Assignment.Objective.peakShared () windows pool.cost

#guard objective.score [.menu,.early] == 10
#guard Assignment.minimizeWith (fun _ _ => true) [[.menu],[.early,.late]] [] objective
  == some ([.menu,.late],6)

def early := [Scene.menu,.early].flatMap windows
#guard (pool.sharedOverloadWindows () early).map (fun (p : Window × List String) => (p.1.start,p.1.stop,p.2))
  == [(3,5,["menu","next"])]

def selected := [Scene.menu,.late].flatMap windows
#guard (pool.sharedOverloadWindows () selected).isEmpty
def tick := Capacity.peakTimeBy () selected pool.sharedLoad
#guard tick == 5
#guard (Capacity.activeAt () selected tick).eraseDups == ["next"]
```

The early transition exceeds the limit on ticks 3 and 4. The late transition fits even though two bookings reference the menu texture on those ticks. `sharedOverloadWindows` splits intervals at every booking boundary in the pool and lists each active key once in booking order. `sharedOverloadWindows_iff` proves the report covers exactly the over-budget ticks and gives the distinct keys at each tick.

A booking names the pool, resource key and half-open window. A key costs its full size whenever at least one booking for it is active in that pool. Releasing one reference leaves the resource loaded while another reference remains. Adjacent windows for different keys share no tick.

`Capacity.peakBy` accepts a score on the active list. It checks tick zero and each start and stop, so the time horizon can span large gaps. `peakBy_spec` proves the maximum and earliest peak tick. Use `sharedLoad` to charge shared keys once. For a sum that charges every occurrence, `Capacity.peak` uses a faster sweep.

`Assignment.peakShared_le_iff` proves that the score fits a limit exactly when every tick fits. The search bounds peak memory using selected and forced keys at each boundary. It can still visit every assignment. Include loading delays and any time the engine keeps an unused resource in the booking windows.

### Minimize cumulative memory under a peak limit

Two loading plans peak at six MiB. Loading at tick 7 instead of tick 5 saves twelve MiB-ticks over the first ten ticks. A third plan uses fewer MiB-ticks but overlaps the menu and exceeds the peak limit.

```lean
import Gamelib.Verification.Residency
open Gamelib

inductive Plan where
  | menu | preload | onDemand | overlap
  deriving BEq

def schedule : Plan → List (Booking Unit String)
  | .menu => [⟨(),"menu",⟨0,5,by decide⟩⟩]
  | .preload => [⟨(),"scene",⟨5,10,by decide⟩⟩]
  | .onDemand => [⟨(),"scene",⟨7,10,by decide⟩⟩]
  | .overlap => [⟨(),"scene",⟨4,6,by decide⟩⟩]

def size (key : String) := if key == "menu" then 4 else 6
def peak := Assignment.Objective.peakShared () schedule size
def total := Assignment.Objective.totalShared () schedule size 10
def rows := [[Plan.menu],[.preload,.onDemand,.overlap]]

#guard total.score [.menu,.preload] == 50
#guard total.score [.menu,.onDemand] == 38
#guard total.score [.menu,.overlap] == 32
#guard Assignment.minimizeWithin (fun _ _ => true) rows [] [⟨peak,6⟩] total
  == some ([.menu,.onDemand],38)
```

`Assignment.totalShared_eq` equates the score with the sum of distinct resource sizes at each tick in `[0, stop)`. The peak constraint covers the entire schedule, including ticks after the scoring period. Choose a stop time that covers the period you want to compare.

For a custom cost, `Capacity.integralBy` multiplies the score of each active list by the number of ticks until the next boundary or the end of the period. The score for an empty list applies to idle ticks. `integralBy_eq` proves that this calculation matches a tick-by-tick sum.

## Loading costs

### Choose between keeping and reloading an asset

The map opens twice. Keeping its four MiB texture loaded between visits saves a second load and costs eight extra MiB-ticks. With a budget of 24 MiB-ticks the optimizer keeps the texture. At 23 it releases the texture between visits.

```lean
import Gamelib.Verification.Residency
open Gamelib

inductive Visit where
  | first | second | keep | release
  deriving BEq

def windows : Visit → List (Booking Unit String)
  | .first => [⟨(),"map",⟨0,2,by decide⟩⟩]
  | .second => [⟨(),"map",⟨4,6,by decide⟩⟩]
  | .keep => [⟨(),"map",⟨2,4,by decide⟩⟩]
  | .release => []

def loads := Assignment.Objective.acquisitions () windows (fun _ => 1)
def memory := Assignment.Objective.totalShared () windows (fun _ => 4) 6
def choose (limit : Nat) := Assignment.minimizeWithin (fun _ _ => true)
  [[Visit.first],[.second],[.release,.keep]] [] [⟨memory,limit⟩] loads

#guard choose 24 == some ([.first,.second,.keep],1)
#guard choose 23 == some ([.first,.second,.release],2)
#guard choose 15 == none
#guard Capacity.acquisitions () ([Visit.first,.second].flatMap windows)
  == [(0,"map"),(4,"map")]
```

`Capacity.acquisitions` assumes an empty pool before tick zero. It returns one time and key pair whenever a key becomes active after being absent on the preceding tick. Adjacent and overlapping bookings share a load. The report covers the entire schedule. `mem_acquisitions`, `acquisitions_nodup` and `acquisitions_order` prove which pairs appear, their uniqueness and their time order.

Use `Capacity.acquisitionCost` to sum a price per key across all loads. Give `Assignment.Objective.acquisitions` the same prices to minimize that cost. The search counts each required key once in its lower bound because a later choice can fill an idle interval and remove a reload.

### Carry assets across a scene transition

The previous scene ends with the map and title textures in memory. The next scene uses the map immediately, closes it for two ticks and reopens it. The title leaves memory at tick zero. The map loads once at tick 4.

```lean
import Gamelib.Verification.Residency
open Gamelib

def previous : List (Booking Unit String) :=
  [⟨(),"map",⟨3,8,by decide⟩⟩,⟨(),"title",⟨0,8,by decide⟩⟩]
def initial := Capacity.activeAt () previous 7

def visits : List (Booking Unit String) :=
  [⟨(),"map",⟨0,2,by decide⟩⟩,⟨(),"map",⟨4,6,by decide⟩⟩]

#guard Capacity.acquisitionsFrom () visits initial == [(4,"map")]
#guard Capacity.releasesFrom () visits initial == [(0,"title"),(2,"map"),(6,"map")]
#guard Capacity.acquisitionCostFrom () visits initial (fun _ => 10) == 10

def schedule (keep : Bool) :=
  if keep then ⟨(),"map",⟨2,4,by decide⟩⟩ :: visits else visits

def loads := Assignment.Objective.acquisitionsFrom () schedule initial (fun _ => 1)
#guard Assignment.minimizeWith (fun _ _ => true) [[false,true]] [] loads == some ([true],0)
```

Pass the keys active on the tick immediately before the transition for the same pool. Duplicate references count once. An initial key needs a booking from tick zero to stay resident. Include any idle time you intend to cover in that booking. Memory budgets use the new schedule's bookings.

`Capacity.active_iff_changes` proves that removing the released keys and adding the loaded keys at each tick gives exactly the scheduled set. Both reports include each time and key pair once, in time order. `releasesFrom` includes releases at the final stop, so use the last tick before that stop when handing assets to the next scene.

### Limit loading costs across consecutive ticks

A scene loads six MiB of terrain at tick 2 and needs four MiB of music by tick 2. The budget allows six MiB in any two consecutive ticks. Loading the music at tick 1 separates the loads but still exceeds the budget. Moving it to tick 0 works.

```lean
import Gamelib.Verification.Residency
open Gamelib

inductive Asset where
  | terrain | musicAtZero | musicAtOne | musicAtTwo
  deriving BEq

def schedule : Asset → List (Booking Unit String)
  | .terrain => [⟨(),"terrain",⟨2,8,by decide⟩⟩]
  | .musicAtZero => [⟨(),"music",⟨0,8,by decide⟩⟩]
  | .musicAtOne => [⟨(),"music",⟨1,8,by decide⟩⟩]
  | .musicAtTwo => [⟨(),"music",⟨2,8,by decide⟩⟩]

def budget : Capacity String := ⟨6,fun k => if k == "terrain" then 6 else 4⟩
def plan := [Asset.terrain,.musicAtOne]
def windows := Capacity.acquisitionWindows () (plan.flatMap schedule) [] 2
#guard (budget.overloadWindows () windows).map
  (fun (p : Window × List String) => (p.1.start,p.1.stop,p.2)) == [(2,3,["music","terrain"])]

def rolling := Assignment.Objective.peakAcquisitions () schedule [] 2 budget.cost
def memory := Assignment.Objective.totalShared () schedule budget.cost 8
#guard Assignment.minimizeWithin (fun _ _ => true)
  [[Asset.terrain],[.musicAtTwo,.musicAtOne,.musicAtZero]] [] [⟨rolling,budget.limit⟩] memory
  == some ([.terrain,.musicAtZero],68)
```

`Capacity.acquisitionWindows` counts a load at tick `s` toward the budget at ticks in `[s, s + width)`. The report above flags tick 2, when loads from ticks 1 and 2 count together. Use `Capacity.overloadWindows` to charge each reload even if a key appears twice in one window. These windows describe budget accounting. The original bookings determine how long assets occupy memory.

Pass the keys already resident before tick zero in place of `[]`. A width of one checks simultaneous loads. Zero counts no loads. `Assignment.peakAcquisitions_le_iff` proves that the score fits the limit exactly when the sum of acquisition costs fits at every tick.

### Keep a rolling budget across scene transitions

A title card loads four MiB at tick 1 and leaves memory at tick 2. The game switches scenes just before tick 3. The card still counts against a three-tick loading budget for the first tick of the new scene. Delaying a six MiB terrain load by one tick keeps the peak at six MiB.

```lean
import Gamelib.Verification.Residency
open Gamelib

def title : List (Booking Unit String) :=
  [⟨(),"card",⟨1,2,by decide⟩⟩]

def terrain (delay : Bool) : List (Booking Unit String) :=
  if delay then [⟨(),"terrain",⟨1,6,by decide⟩⟩]
  else [⟨(),"terrain",⟨0,6,by decide⟩⟩]

def nextScene := (LoadBudget.start () 3 []).advance title 3
def pool : Capacity String := ⟨6,fun k => if k == "card" then 4 else 6⟩
def peak := Assignment.Objective.peakAcquisitionsWithHistory terrain nextScene pool.cost

#guard nextScene.initial.isEmpty
#guard Capacity.activeAt () (nextScene.windows (terrain false)) 0 == ["card","terrain"]
#guard peak.score [false] == 10
#guard Assignment.minimizeWith (fun _ _ => true) [[false,true]] [] peak == some ([true],6)
```

Call `advance scene cut` before tick `cut` on the current scene's clock. Pass the returned budget to the next scene, whose clock starts at zero. A zero-length scene preserves the budget. Loads scheduled at or after the cut in the outgoing scene never enter the next budget.

`LoadBudget.advance_initial` identifies the keys still resident at the transition. `LoadBudget.active_prior` proves which earlier charges remain at each new tick. `LoadBudget.load_windows` adds those charges to the new loads, including repeat loads of the same key. The objective scores the new scene and the remaining charges. Check earlier peaks in the scene where they occurred.

### Resume a schedule and find its remaining peak

A texture loads at tick 1 and leaves memory at tick 3. Its charge lasts through tick 4. Resuming at tick 3 preserves that charge, so a second load at tick 4 brings the four-tick total to ten.

```lean
import Gamelib.Time.Acquisition
open Gamelib

def scene : List (Booking Unit String) :=
  [⟨(),"texture",⟨1,3,by decide⟩⟩,⟨(),"music",⟨4,8,by decide⟩⟩]
def pool : Capacity String := ⟨8,fun key => if key == "texture" then 6 else 4⟩
def budget : LoadBudget Unit String := .start () 4
def original := budget.windows scene
def resumed := (budget.advance scene 3).windows (Booking.suffixAt 3 scene)

#guard pool.peakAfter () original 3 == 10
#guard pool.peakTimeAfter () original 3 == 4
#guard pool.peak () resumed == 10
#guard pool.peakTime () resumed == 1
#guard pool.peakAfter () original 5 == 4
#guard pool.peakTimeAfter () original 5 == 5
```

`Booking.suffixAt cut` discards bookings ending at or before the cut, clips ongoing bookings and shifts the remaining schedule to start at tick zero. Use `peakAfter` and `peakTimeAfter` on the original bookings to keep the original clock. They include the cut itself. If demand stays at zero, the earliest peak is the cut.

`LoadBudget.loadAt_advance_suffixAt` proves equal cost at every corresponding tick for any schedule and cut. `LoadBudget.peak_advance_suffixAt` proves that both calculations give the same maximum and that adding the cut to the resumed peak time recovers the earliest peak on the original clock.

## Cut timing

### Find the earliest affordable transition

A title screen loads a four MiB card at ticks 0 and 5. The next scene loads five MiB of terrain immediately. The budget allows seven MiB in any four consecutive ticks. A cut at tick 4 works because the first card load has expired. Waiting until tick 6 brings the second card load into the budget, so the next opportunity is tick 9.

```lean
import Gamelib.Time.Transition
open Gamelib

def title : List (Booking Unit String) :=
  [⟨(),"card",⟨0,1,by decide⟩⟩,⟨(),"card",⟨5,6,by decide⟩⟩]
def level : List (Booking Unit String) :=
  [⟨(),"terrain",⟨0,10,by decide⟩⟩]
def pool : Capacity String := ⟨7,fun k => if k == "card" then 4 else 5⟩
def budget : LoadBudget Unit String := .start () 4

#guard budget.earliestTransition title level pool 1 10 == some 4
#guard budget.earliestTransition title level pool 5 5 == some 5
#guard budget.earliestTransition title level pool 6 8 == none
#guard budget.earliestTransition title level pool 6 10 == some 9
```

Both search bounds are inclusive. At the cut the new scene replaces the outgoing scene, so a cut at tick 5 skips the second card load. `LoadBudget.FitsAt` checks every outgoing tick before the cut and every incoming tick with the carried charges. `earliestTransition_spec` proves that the answer is the first feasible cut, or that no cut in the range works.

The search splits the range at booking boundaries, load times and overload starts. Within each part, delaying a cut can only reduce the remaining charges. `Threshold.firstBetween?` uses binary search within each part. For a custom test, a break at tick `n` allows it to change from passing to failing at `n + 1`.

### Find a cut that fits graphics, audio and cue timing

Graphics can switch at tick 4, and audio can switch at tick 6. A second graphics load at tick 5 blocks ticks 6 through 8. The first common cut is tick 9. The cue allows the switch at tick 10.

```lean
import Gamelib.Verification.Residency
open Gamelib

def graphics := (LoadBudget.start () 4 ([] : List Nat)).transitionRule
  [⟨(),0,⟨0,1,by decide⟩⟩,⟨(),0,⟨5,6,by decide⟩⟩]
  [⟨(),1,⟨0,2,by decide⟩⟩] ⟨7,fun key => if key == 0 then 4 else 5⟩

def audio := (LoadBudget.start () 6 ([] : List String)).transitionRule
  [⟨(),"menu",⟨0,1,by decide⟩⟩] [⟨(),"level",⟨0,2,by decide⟩⟩] ⟨1,fun _ => 1⟩

def cue := TransitionRule.during [⟨1,8,by decide⟩,⟨10,12,by decide⟩]
#guard (TransitionRule.all [graphics,audio]).earliest? 1 12 == some 9
#guard (TransitionRule.all [graphics,audio,cue]).earliest? 1 12 == some 10

inductive CheckId where
  | graphics | audio | cue
  deriving BEq

def rule : CheckId → TransitionRule
  | .graphics => graphics
  | .audio => audio
  | .cue => cue

#guard match TransitionRule.resolve rule 1 8 [.cue,.graphics,.audio] with
  | .error failed => failed == [.graphics,.audio]
  | .ok _ => false
```

Each rule uses the same clock. Asset types, prices and rolling widths can differ. `TransitionRule.during` accepts any tick in the listed half-open windows. An empty list of windows accepts no tick. `TransitionRule.all []` accepts every tick.

Use `TransitionRule.resolve` to get the earliest common cut or the items that conflict. In the example, graphics and audio already conflict by tick 8, so the report omits the cue. `resolve_spec` proves that every proper sublist of the conflict admits a cut. Input order can affect which conflict appears. If the lower bound exceeds the upper bound, the range itself is empty and the conflict is `[]`.

### Allow for a delayed scene change

A scene change can take effect up to two ticks after the request. The cue permits ticks 4 and 5, then ticks 9 through 11. A request at tick 4 can miss the first window if it takes effect at tick 6. Tick 9 is the earliest request that covers every possible delay.

```lean
import Gamelib.Time.Transition
open Gamelib

def cue := TransitionRule.during [⟨4,6,by decide⟩,⟨9,12,by decide⟩]

#guard cue.firstFailure? 4 == some 6
#guard (cue.tolerate 1).earliest? 0 9 == some 4
#guard (cue.tolerate 2).earliest? 0 9 == some 9
#guard (cue.tolerate 5).test 4 == false
#guard (cue.longestWindow? 0 11).map (fun w => (w.start,w.stop)) == some (9,12)
```

`tolerate d` checks every tick from the request through the request plus `d`, including both endpoints. At tick 4 a five-tick delay ends at tick 9. Both endpoints pass, but the gap between them rules out the request. Apply `tolerate` to `TransitionRule.all` to protect a combination of loading budgets and timing rules.

The bounds passed to `earliest?` constrain the request. To enforce a deadline on the actual cut, include that deadline in the rule before applying `tolerate`. `longestWindow?` instead keeps the entire run inside the inclusive search bounds and returns a half-open window. Equal lengths favor the earliest start. It returns `none` if no tick passes.

`firstFailure_spec` identifies the first failure at or after a given tick, or proves all later ticks pass. `tolerate_iff` and `longestWindow_spec` prove coverage and optimal length. The search checks possible resets and uses binary search for the length, so large tick gaps need no per-tick scan.

### Minimize the cost of missed transition cues

The player must finish reading before the scene changes. A music beat falls at tick 6 and a camera cut at tick 4. Missing the beat costs three points. Missing the camera cut costs one. The lowest-cost transition is at tick 6.

```lean
import Gamelib.Verification.Residency
open Gamelib

inductive Cue where
  | readingDone | beat | camera
  deriving BEq

def rule : Cue → TransitionRule
  | .readingDone => TransitionRule.during [⟨4,9,by decide⟩]
  | .beat => TransitionRule.during [⟨6,7,by decide⟩]
  | .camera => TransitionRule.during [⟨4,5,by decide⟩]

def price (cue : Cue) := if cue == .beat then 3 else 1

#guard match TransitionRule.prefer rule 0 8 price [.readingDone] [.beat,.camera] with
  | .ok choice => choice.tick == 6 && choice.missed == [.camera] && choice.total == 1
  | .error _ => false

#guard TransitionRule.tradeoffs rule 0 8 price [.readingDone] [.beat,.camera] ==
  [⟨4,[.beat],3⟩,⟨6,[.camera],1⟩]

def allowance := TransitionRule.withinPenalty [(rule .beat,3),(rule .camera,1)] 3
#guard (TransitionRule.all [rule .readingDone,allowance]).earliest? 0 8 == some 4
```

`prefer` enforces every required rule, then minimizes the sum of prices for missed preferences. Equal totals favor the earliest tick. The report preserves preference order, repeated entries and zero-price misses. If the required rules conflict, the error contains a conflicting sublist of those rules. `prefer_spec` proves the cost, tie order and conflict guarantees.

`tradeoffs` lists the first feasible cut and each subsequent cut that lowers the total cost. Waiting from tick 4 to tick 6 saves two points. Tick 5 misses both cues, so it adds no option. The list is empty if no cut satisfies the required rules.

`mem_tradeoffs_iff` proves that a cut appears exactly when it is feasible and every earlier feasible cut costs more. Each search starts after the previous result and requires a strictly lower cost. Large gaps between ticks or prices do not require a scan of every intermediate value.

Use `withinPenalty` when the maximum acceptable cost is fixed. The example allows three points, so the earlier camera cut becomes feasible. Both operations accept loading budgets built with `LoadBudget.transitionRule` alongside timing windows.

## Preparation and playback

### Reserve memory while waiting for a beat

The game needs a four MiB map texture ready for tick 9. Preparation takes two to four ticks, and the result can wait for up to four ticks. A request at tick 3 could finish at tick 5 while a five MiB preview still occupies memory. A request at tick 4 avoids that overlap and reuses the map already present at ticks 6 and 7.

```lean
import Gamelib.Time.Preparation
open Gamelib

def pool : Capacity String := ⟨7,fun key => if key == "map" then 4 else 5⟩
def scene : List (Booking Unit String) :=
  [⟨(),"preview",⟨5,6,by decide⟩⟩,⟨(),"map",⟨6,8,by decide⟩⟩]
def room := pool.roomFor () scene ["map"]
def request := TransitionRule.during [⟨2,5,by decide⟩]
def cut := TransitionRule.during [⟨8,12,by decide⟩]
def duration : Interval Nat := ⟨2,4,by decide⟩
def beats : List Cycle := [⟨1,4,by decide⟩,⟨3,6,by decide⟩]

#guard request.bufferedPlan? cut duration beats 8 11 4 == some ⟨3,9⟩
def selected := request.storedPlan? cut room duration beats 8 11 4
#guard selected == some ⟨4,9⟩
#guard selected.any fun p =>
  (pool.sharedOverloadWindows () (scene ++ p.reserve () ["map"] duration.first)).isEmpty
```

`Capacity.roomFor` counts each key once in the chosen pool. `storedPlan?` checks the storage rule at every waiting tick for every possible preparation time. It chooses the earliest cut and then the earliest request. A result that finishes exactly at the cut needs no waiting space.

`Plan.reserve` books the half-open interval from completion to the cut. Use the shortest possible duration to reserve the longest wait. `Stored.reserve_fits` proves that adding these reservations preserves the shared memory limit when the original scene fits.

### Budget all three transition phases

The staging buffer needs three MiB until the map is ready. The map stays in memory until the cut. The next scene displays the preview for three ticks. At tick 5 the staging buffer and the preview need eight MiB together. At tick 9 both scenes use the same preview, so it costs five MiB in total.

```lean
import Gamelib.Time.Preparation
open Gamelib

def cost (key : String) := if key == "map" then 4 else if key == "staging" then 3 else 5
def pool (limit : Nat) : Capacity String := ⟨limit,cost⟩
def scene : List (Booking Unit String) :=
  [⟨(),"preview",⟨5,6,by decide⟩⟩,⟨(),"map",⟨6,8,by decide⟩⟩,
   ⟨(),"preview",⟨9,11,by decide⟩⟩]
def phases : TransitionRule.Resources String :=
  { preparing := ["staging"], waiting := ["map"], playing := ["preview"], playTicks := 3 }
def request := TransitionRule.during [⟨2,5,by decide⟩]
def cut := TransitionRule.during [⟨8,12,by decide⟩]
def duration : Interval Nat := ⟨2,4,by decide⟩
def beats : List Cycle := [⟨9,12,by decide⟩]
def selectPlan (limit : Nat) :=
  phases.plan? () scene (pool limit) request cut duration beats 8 11 4

#guard phases.requiredLimit () scene duration cost ⟨3,9⟩ == 9
#guard phases.peakReport () scene duration cost ⟨3,9⟩ =
  ⟨2,5,["preview","map"],9⟩
#guard phases.minimumLimit? () scene request cut duration beats 8 11 4 cost ==
  some (8,⟨4,9⟩)
#guard selectPlan 8 == some ⟨4,9⟩
#guard selectPlan 7 == none
#guard Capacity.activeAt () (phases.bookings () ⟨4,9⟩ 3) 7 == ["map"]
```

A request at tick 3 can finish at tick 5, when holding the map alongside the preview would cost nine MiB. Moving the request to tick 4 saves one MiB without changing the cut.

Use `requiredLimit` for a fixed plan that finishes preparation by the cut for every allowed duration. It checks the shortest and longest durations. At each tick, any intermediate duration uses the same keys as one of those two schedules. `fits_iff_requiredLimit` proves that a plan fits exactly when it meets the timing rules and its required limit fits the budget.

Use `peakReport` to inspect the earliest tick that reaches the peak. The example returns a preparation time of two ticks, tick 5, the distinct keys in booking order and a total of nine MiB. When both endpoint schedules peak at the same tick with equal loads, the report uses the shorter duration. For a plan ready by the cut, `peakReport_spec` proves that the keys reproduce the load and no allowed duration reaches it earlier.

Use `minimumLimit?` to choose a plan without supplying a budget. It finds a timing solution and uses its peak as the upper bound for binary search. `minimumLimit_spec` proves that the result minimizes memory, then cut time, then request time. Here `none` means the timing rules alone rule out every plan.

`Resources.bookings` takes the actual preparation duration. With a request at tick 4 and a duration of three ticks, the map replaces the staging buffer at tick 7. The preview replaces the map at tick 9. Empty phases add no bookings. Include later use in the scene schedule if it continues beyond `playTicks`.

`Resources.plan_spec` proves that the selected plan fits every allowed duration and minimizes the cut tick, then the request tick. A result of `none` rules out every plan under the given constraints. This includes cases where the original scene alone exceeds the limit at any tick.
