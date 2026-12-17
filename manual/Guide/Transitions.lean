import VersoManual
import Gamelib.Core.Grouping.Distinct
import Gamelib.Interaction.Loop
import Gamelib.Interaction.Rhythm.Resources
import Gamelib.Time.Acquisition
import Gamelib.Time.Capacity
import Gamelib.Time.Capacity.AuditIndex
import Gamelib.Time.Preparation
import Gamelib.Time.Transition.Budget
import Gamelib.Time.Transition.Delay
import Gamelib.Verification.Assignment.Optimization.Minimum
import Gamelib.Verification.Residency.Loading
import Gamelib.Verification.Residency.Memory
import Gamelib.Verification.Residency.Transitions

open Verso.Genre Manual InlineLean

set_option verso.code.warnLineLength 110

#doc (Manual) "Loading and scene transitions" =>
%%%
tag := "transitions"
%%%

Use the same tick length for preparation, playback and loading. A booking includes its start and excludes its stop. Search bounds and preparation durations include both endpoints.

:::table +header
*
  * Design question
  * Start here
*
  * Which assets share memory, and for how long?
  * {ref "transitions-memory-over-time"}[Memory over time]
*
  * What does it cost to release and reload an asset?
  * {ref "transitions-loading-costs"}[Loading costs]
*
  * Which effects keep playing across a cut?
  * {ref "transitions-carry-loops-across-a-scene-change"}[Loop handoff]
*
  * When can the game switch scenes?
  * {ref "transitions-cut-timing"}[Cut timing]
*
  * Can the game hold a prepared scene until the next beat?
  * {ref "transitions-preparation-and-playback"}[Preparation and playback]
*
  * How much memory can a longer wait save?
  * {ref "transitions-keep-a-musical-cut-within-the-resource-budget"}[Compare waiting time and capacity]
*
  * Which assets cause the peak, and how much memory is necessary?
  * {ref "transitions-budget-all-three-transition-phases"}[Budget all three transition phases]
:::

# Carry loops across a scene change
%%%
tag := "transitions-carry-loops-across-a-scene-change"
%%%

The menu and the harbor share a rain track. The menu hum stops before the scene changes. The harbor starts a fog effect and a different music track. Closing the harbor stops all three remaining effects.

Import `Gamelib.Interaction.Loop`.

```lean
namespace TransitionsExamples.CarryLoopsAcrossASceneChange
open Gamelib

def menu : LoopScene String String :=
  ⟨[("ui","hum"),("weather","rain"),("music","theme")]⟩
def harbor : LoopScene String String :=
  ⟨[("fx","fog"),("music","docks"),("weather","rain")]⟩

#guard menu.handoff harbor 12 ["enter"] ==
  [.inr ("ui",⟨12,.stop "hum"⟩),.inr ("music",⟨12,.stop "theme"⟩),
   .inl "enter",.inr ("fx",⟨12,.start "fog"⟩),.inr ("music",⟨12,.start "docks"⟩)]

#guard harbor.handoff {} 30 ([] : List String) ==
  [.inr ("fx",⟨30,.stop "fog"⟩),.inr ("music",⟨30,.stop "docks"⟩),
   .inr ("weather",⟨30,.stop "rain"⟩)]
end TransitionsExamples.CarryLoopsAcrossASceneChange
```

List only active channels. The first entry for a channel sets its key. A loop continues when both channel and key match. Moving a key to another channel stops the old channel and starts the new one. Stops follow the outgoing order and starts follow the incoming order. The game events go between them.

`LoopScene.handoff_play` proves the commands leave every channel in its requested state. `handoff_minimal` proves no valid sequence of starts and stops for that channel is shorter. The model assumes playback begins in the outgoing state and changes immediately at the cut. To overlap two tracks on the same logical channel, {ref "audio-crossfade-looping-scenes"}[schedule a crossfade].

For a changing game state, pass a state-to-scene function to `System.withLoopScenes`. It emits commands on each accepted input, including transitions that emit no game events. Supply the empty scene on shutdown. Ending a recording alone sends no stop commands.

# Schedule a cut under audio and memory limits
%%%
tag := "transitions-schedule-a-cut-under-audio-and-memory-limits"
%%%

The game can switch at tick 5 or 9. The audio bus accepts one new clip in any six ticks. The menu clip starts at tick 0, so starting the level clip at tick 5 would put both loads in the same window. Tick 9 works.

The graphics pool has eight MiB. Preparing a map takes two to four ticks. The result can wait up to four ticks for the cut. A request at tick 3 could finish at tick 5, when the four MiB map and five MiB preview would exceed the limit. A request at tick 4 keeps the three MiB staging buffer active at tick 5 and fits exactly.

Import `Gamelib.Time.Preparation.Planning`, `Gamelib.Time.Transition.Budget`.

```lean
namespace TransitionsExamples.ScheduleACutUnderAudioAndMemoryLimits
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
end TransitionsExamples.ScheduleACutUnderAudioAndMemoryLimits
```

The incoming audio schedule starts at local tick zero. The cut places that tick on the outgoing clock. The graphics background stays on the original clock throughout. The audio rule charges clip starts. The graphics pool charges each distinct live key on each tick, including the three ticks of playback after the cut.

Use {ref "audio-start-preparation-before-a-beat"}[lead times] when the scheduler controls preparation length. Use {ref "audio-hold-a-prepared-scene-until-the-beat"}[buffered plans] when one request and cut must work for every allowed duration.

# Memory over time
%%%
tag := "transitions-memory-over-time"
%%%

## Query one calendar at many ticks
%%%
tag := "transitions-query-one-calendar-at-many-ticks"
%%%

Build an index once per resource pool when you need the active tasks at several ticks. In this schedule, two references to the menu coexist at tick 4. One expires at tick 5, when the next scene starts.

Import `Gamelib.Time.Capacity`.

```lean
namespace TransitionsExamples.QueryOneCalendarAtManyTicks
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
end TransitionsExamples.QueryOneCalendarAtManyTicks
```

`Capacity.lookup_index` proves that each lookup returns the same list as `Capacity.activeAt`, preserving duplicates and input order. `Capacity.boundaries` keeps the first occurrence of each endpoint. Sort the endpoints if you need chronological order.

The index splits the input into consecutive groups. A query skips a group if the tick precedes its earliest start or reaches its last stop. Grouping nearby times helps when few bookings overlap. A query can still visit the whole index if many groups span the requested tick. For a single lookup, `Capacity.activeAt` scans the list without building an index.

For repeated checks over different windows, prepare the active tasks and sorted boundaries together. The two menu references below overlap from tick 4 to tick 5. A check starting at tick 5 sees the replacement task and the remaining menu reference.

Import `Gamelib.Time.Capacity.AuditIndex`.

```lean
namespace TransitionsExamples.CheckCalendarWindows
open Gamelib

def slots : List (Booking String String) :=
  [⟨"video", "menu", {start := 2, stop := 5}⟩,
   ⟨"video", "next", {start := 5, stop := 8}⟩,
   ⟨"video", "menu", {start := 4, stop := 6}⟩]

def video := Capacity.auditIndex "video" slots
def single (tasks : List String) := decide (tasks.length ≤ 1)

#guard video.lookup 5 == ["next","menu"]
#guard video.firstFailure? single == some 4
#guard video.firstFailureDuring? single ⟨2,4,by decide⟩ == none
#guard video.firstFailureDuring? single ⟨5,8,by decide⟩ == some 5
#guard video.firstFailureAfter? (!·.isEmpty) 6 == some 8

example (w : Window) :
    video.firstFailureDuring? single w =
      Capacity.firstFailureDuring? "video" slots single w :=
  Capacity.auditIndex_firstFailureDuring "video" slots single w
end TransitionsExamples.CheckCalendarWindows
```

The reader checks the starting tick, then seeks to the first later change and visits boundaries in time order until the check fails or the window ends. Each lookup preserves booking order and duplicates. You can change the predicate between queries. For one window, use `Capacity.firstFailureDuring?` directly to avoid preparing all boundaries up front.

## Keep the first request for each asset
%%%
tag := "transitions-first-request"
%%%

Two scenes request the menu texture. The loader uses the first request in the list, even when a later request has an earlier deadline.

Import `Gamelib.Core.Grouping.Distinct`.

```lean
namespace TransitionsExamples.FirstRequest
open Gamelib

def requests := [("menu",5),("font",3),("menu",2),("font",7)]
def kept := distinctFirstBy Prod.fst requests

#guard kept == [("menu",5),("font",3)]
#guard distinctFirst (requests.map Prod.fst) == ["menu","font"]
#guard kept.find? (fun r => r.1 == "menu") == some ("menu",5)
#guard requests.find? (fun r => r.2 == 2) == some ("menu",2)
#guard (kept.find? (fun r => r.2 == 2)).isNone

example (rest : List (String × Nat)) :
    distinctFirstBy Prod.fst (("menu",5) :: rest) =
      ("menu",5) :: distinctFirstBy Prod.fst (rest.filter fun r => !(r.1 == "menu")) :=
  distinctFirstBy_cons Prod.fst ("menu",5) rest

end TransitionsExamples.FirstRequest
```

{name Gamelib.distinctFirstBy_cons}`distinctFirstBy_cons` lets you split off the first menu request and ignore later requests for that texture. `distinctFirstBy_sublist` proves that retained rows stay in input order. `find_distinctFirstBy` proves that a search based only on the key finds the same first row before and after removing duplicates. A deadline search can lose a match, as the last two checks show.

Use `distinctFirst` when the entire value serves as the key. With lawful equality, `distinctFirst_eq` proves agreement with `List.eraseDups`. `distinctFirst` and `distinctFirstBy` use a hash set.

## Minimize peak memory across loading windows
%%%
tag := "transitions-minimize-peak-memory-across-loading-windows"
%%%

The menu texture stays loaded through tick 4. Both transition variants reuse it during the fade. The first variant loads the next texture at tick 3, while the second waits until tick 5. The two textures cost four and six units.

Import `Gamelib.Verification.Residency.Memory`, `Gamelib.Time.Capacity.Limits`, `Gamelib.Verification.Assignment.Optimization.Minimum`.

```lean
namespace TransitionsExamples.MinimizePeakMemoryAcrossLoadingWindows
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
private def checkResult1 : Bool :=
  (pool.sharedOverloadWindows () early).map (fun (p : Window × List String) => (p.1.start,p.1.stop,p.2))
    == [(3,5,["menu","next"])]
#guard checkResult1

def selected := [Scene.menu,.late].flatMap windows
#guard (pool.sharedOverloadWindows () selected).isEmpty
def peak := Capacity.peakPointBy () selected pool.sharedLoad
#guard peak == (5,6)
#guard (Capacity.activeAt () selected peak.1).eraseDups == ["next"]
end TransitionsExamples.MinimizePeakMemoryAcrossLoadingWindows
```

The early transition exceeds the limit on ticks 3 and 4. The late transition fits even though two bookings reference the menu texture on those ticks. `sharedOverloadWindows` splits intervals at every booking boundary in the pool and lists each active key once in booking order. `sharedOverloadWindows_iff` proves the report covers exactly the over-budget ticks and gives the distinct keys at each tick.

A booking names the pool, resource key and half-open window. A key costs its full size whenever at least one booking for it is active in that pool. Releasing one reference leaves the resource loaded while another reference remains. Adjacent windows for different keys share no tick.

`Capacity.peakPointBy` returns the earliest tick and the score at that tick. Here the next texture alone costs six units at tick 5. Use `Capacity.peakBy` for the score alone. It checks tick zero and each start and stop, so the time horizon can span large gaps. `peakBy_spec` proves the maximum and earliest peak tick. Use `sharedLoad` to charge shared keys once. For a sum that charges every occurrence, `Capacity.peak` uses a faster sweep.

`Assignment.peakShared_le_iff` proves that the score fits a limit exactly when every tick fits. The search bounds peak memory using selected and forced keys at each boundary. It can still visit every assignment. Include loading delays and any time the engine keeps an unused resource in the booking windows.

## Minimize cumulative memory under a peak limit
%%%
tag := "transitions-minimize-cumulative-memory-under-a-peak-limit"
%%%

Two loading plans peak at six MiB. Loading at tick 7 instead of tick 5 saves twelve MiB-ticks over the first ten ticks. A third plan uses fewer MiB-ticks but overlaps the menu and exceeds the peak limit.

Import `Gamelib.Verification.Residency.Memory`, `Gamelib.Verification.Assignment.Optimization.Minimum`.

```lean
namespace TransitionsExamples.MinimizeCumulativeMemoryUnderAPeakLimit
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
end TransitionsExamples.MinimizeCumulativeMemoryUnderAPeakLimit
```

`Assignment.totalShared_eq` equates the score with the sum of distinct resource sizes at each tick in `[0, stop)`. The peak constraint covers the entire schedule, including ticks after the scoring period. Choose a stop time that covers the period you want to compare.

For a custom cost, `Capacity.integralBy` multiplies the score of each active list by the number of ticks until the next boundary or the end of the period. The score for an empty list applies to idle ticks. `integralBy_eq` proves that this calculation matches a tick-by-tick sum.

# Loading costs
%%%
tag := "transitions-loading-costs"
%%%

## Choose between keeping and reloading an asset
%%%
tag := "transitions-choose-between-keeping-and-reloading-an-asset"
%%%

The map opens twice. Keeping its four MiB texture loaded between visits saves a second load and costs eight extra MiB-ticks. With a budget of 24 MiB-ticks the optimizer keeps the texture. At 23 it releases the texture between visits.

Import `Gamelib.Verification.Residency.Loading`, `Gamelib.Verification.Residency.Memory`, `Gamelib.Verification.Assignment.Optimization.Minimum`.

```lean
namespace TransitionsExamples.ChooseBetweenKeepingAndReloadingAnAsset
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
end TransitionsExamples.ChooseBetweenKeepingAndReloadingAnAsset
```

`Capacity.acquisitions` assumes an empty pool before tick zero. It returns one time and key pair whenever a key becomes active after being absent on the preceding tick. Adjacent and overlapping bookings share a load. The report covers the entire schedule. `mem_acquisitions`, `acquisitions_nodup` and `acquisitions_order` prove which pairs appear, their uniqueness and their time order.

Use `Capacity.acquisitionCost` to sum a price per key across all loads. Give `Assignment.Objective.acquisitions` the same prices to minimize that cost. The search counts each required key once in its lower bound because a later choice can fill an idle interval and remove a reload.

## Carry assets across a scene transition
%%%
tag := "transitions-carry-assets-across-a-scene-transition"
%%%

The previous scene ends with the map and title textures in memory. The next scene uses the map immediately, closes it for two ticks and reopens it. The title leaves memory at tick zero. The map loads once at tick 4.

Import `Gamelib.Verification.Residency.Loading`, `Gamelib.Verification.Assignment.Optimization.Minimum`.

```lean
namespace TransitionsExamples.CarryAssetsAcrossASceneTransition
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
end TransitionsExamples.CarryAssetsAcrossASceneTransition
```

Pass the keys active on the tick immediately before the transition for the same pool. Duplicate references count once. An initial key needs a booking from tick zero to stay resident. Include any idle time you intend to cover in that booking. Memory budgets use the new schedule's bookings.

`Capacity.active_iff_changes` proves that removing the released keys and adding the loaded keys at each tick gives exactly the scheduled set. Both reports include each time and key pair once, in time order. `releasesFrom` includes releases at the final stop, so use the last tick before that stop when handing assets to the next scene.

## Limit loading costs across consecutive ticks
%%%
tag := "transitions-limit-loading-costs-across-consecutive-ticks"
%%%

A scene loads six MiB of terrain at tick 2 and needs four MiB of music by tick 2. The budget allows six MiB in any two consecutive ticks. Loading the music at tick 1 separates the loads but still exceeds the budget. Moving it to tick 0 works.

Import `Gamelib.Verification.Residency.Loading`, `Gamelib.Verification.Residency.Memory`, `Gamelib.Time.Capacity.Overload`, `Gamelib.Verification.Assignment.Optimization.Minimum`.

```lean
namespace TransitionsExamples.LimitLoadingCostsAcrossConsecutiveTicks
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
private def checkResult1 : Bool :=
  (budget.overloadWindows () windows).map
    (fun (p : Window × List String) => (p.1.start,p.1.stop,p.2)) == [(2,3,["music","terrain"])]
#guard checkResult1

def rolling := Assignment.Objective.peakAcquisitions () schedule [] 2 budget.cost
def memory := Assignment.Objective.totalShared () schedule budget.cost 8
#guard Assignment.minimizeWithin (fun _ _ => true)
  [[Asset.terrain],[.musicAtTwo,.musicAtOne,.musicAtZero]] [] [⟨rolling,budget.limit⟩] memory
  == some ([.terrain,.musicAtZero],68)
end TransitionsExamples.LimitLoadingCostsAcrossConsecutiveTicks
```

`Capacity.acquisitionWindows` counts a load at tick `s` toward the budget at ticks in `[s, s + width)`. The report above flags tick 2, when loads from ticks 1 and 2 count together. Use `Capacity.overloadWindows` to charge each reload even if a key appears twice in one window. These windows describe budget accounting. The original bookings determine how long assets occupy memory.

Pass the keys already resident before tick zero in place of `[]`. A width of one checks simultaneous loads. Zero counts no loads. `Assignment.peakAcquisitions_le_iff` proves that the score fits the limit exactly when the sum of acquisition costs fits at every tick.

## Keep a rolling budget across scene transitions
%%%
tag := "transitions-keep-a-rolling-budget-across-scene-transitions"
%%%

A title card loads four MiB at tick 1 and leaves memory at tick 2. The game switches scenes just before tick 3. The card still counts against a three-tick loading budget for the first tick of the new scene. Delaying a six MiB terrain load by one tick keeps the peak at six MiB.

Import `Gamelib.Verification.Residency.Loading`, `Gamelib.Verification.Assignment.Optimization.Minimum`.

```lean
namespace TransitionsExamples.KeepARollingBudgetAcrossSceneTransitions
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
end TransitionsExamples.KeepARollingBudgetAcrossSceneTransitions
```

Call `advance scene cut` before tick `cut` on the current scene's clock. Pass the returned budget to the next scene, whose clock starts at zero. A zero-length scene preserves the budget. Loads scheduled at or after the cut in the outgoing scene never enter the next budget.

`LoadBudget.advance_initial` identifies the keys still resident at the transition. `LoadBudget.active_prior` proves which earlier charges remain at each new tick. `LoadBudget.load_windows` adds those charges to the new loads, including repeat loads of the same key. The objective scores the new scene and the remaining charges. Check earlier peaks in the scene where they occurred.

## Resume a schedule and find its remaining peak
%%%
tag := "transitions-resume-a-schedule-and-find-its-remaining-peak"
%%%

A texture loads at tick 1 and leaves memory at tick 3. Its charge lasts through tick 4. Resuming at tick 3 preserves that charge, so a second load at tick 4 brings the four-tick total to ten.

Import `Gamelib.Time.Acquisition`.

```lean
namespace TransitionsExamples.ResumeAScheduleAndFindItsRemainingPeak
open Gamelib

def scene : List (Booking Unit String) :=
  [⟨(),"texture",⟨1,3,by decide⟩⟩,⟨(),"music",⟨4,8,by decide⟩⟩]
def pool : Capacity String := ⟨8,fun key => if key == "texture" then 6 else 4⟩
def budget : LoadBudget Unit String := .start () 4
def original := budget.windows scene
def resumed := (budget.advance scene 3).windows (Booking.suffixAt 3 scene)

#guard pool.peakPointAfter () original 3 == (4,10)
#guard pool.peakPoint () resumed == (1,10)
#guard pool.peakAfter () original 5 == 4
#guard pool.peakTimeAfter () original 5 == 5

example (t : Nat) (after : 5 ≤ t) : pool.loadAt () original t ≤ 4 :=
  (pool.peakAfter_le_iff () original 5 4).mp (by cbv) t after

example (cut : Nat) (after : 5 ≤ cut) : pool.peakAfter () original cut ≤ 4 :=
  Nat.le_trans (pool.peakAfter_anti () original after) (by cbv)
end TransitionsExamples.ResumeAScheduleAndFindItsRemainingPeak
```

`Booking.suffixAt cut` discards bookings ending at or before the cut, clips ongoing bookings and shifts the remaining schedule to start at tick zero. `peakPointAfter` includes the cut and keeps the original clock. The same peak occurs at tick 4 on that clock and tick 1 after resuming. Use `peakAfter` for the load or `peakTimeAfter` for the tick. If demand stays at zero, the earliest peak is the cut. The example uses `peakAfter_le_iff` to bound demand at every tick from tick 5 onward. Moving the cut later cannot raise the remaining peak (`peakAfter_anti`). Removing bookings also cannot raise that peak (`peakAfter_sublist`), though the earliest peak time can change.

`LoadBudget.loadAt_advance_suffixAt` proves equal cost at every corresponding tick for any schedule and cut. `LoadBudget.peak_advance_suffixAt` proves that both calculations give the same maximum and that adding the cut to the resumed peak time recovers the earliest peak on the original clock.

# Cut timing
%%%
tag := "transitions-cut-timing"
%%%

## Find the earliest affordable transition
%%%
tag := "transitions-find-the-earliest-affordable-transition"
%%%

A title screen loads a four MiB card at ticks 0 and 5. The next scene loads five MiB of terrain immediately. The budget allows seven MiB in any four consecutive ticks. A cut at tick 4 works because the first card load has expired. Waiting until tick 6 brings the second card load into the budget, so the next opportunity is tick 9.

Import `Gamelib.Time.Transition.Budget`.

```lean
namespace TransitionsExamples.FindTheEarliestAffordableTransition
open Gamelib

def title : List (Booking Unit String) :=
  [⟨(),"card",⟨0,1,by decide⟩⟩,⟨(),"card",⟨5,6,by decide⟩⟩]
def level : List (Booking Unit String) :=
  [⟨(),"terrain",⟨0,10,by decide⟩⟩]
def pool : Capacity String := ⟨7,fun k => if k == "card" then 4 else 5⟩
def budget : LoadBudget Unit String := .start () 4

#guard budget.earliestTransition? title level pool 1 10 == some 4
#guard budget.earliestTransition? title level pool 5 5 == some 5
#guard budget.earliestTransition? title level pool 6 8 == none
#guard budget.earliestTransition? title level pool 6 10 == some 9
end TransitionsExamples.FindTheEarliestAffordableTransition
```

Both search bounds are inclusive. At the cut the new scene replaces the outgoing scene, so a cut at tick 5 skips the second card load. `LoadBudget.FitsAt` checks every outgoing tick before the cut and every incoming tick with the carried charges. `earliestTransition_spec` proves that the answer is the first feasible cut, or that no cut in the range works.

The search splits the range at booking boundaries, load times and overload starts. Within each part, delaying a cut can only reduce the remaining charges. `Threshold.firstBetween?` uses binary search within each part. For a custom test, a break at tick `n` allows it to change from passing to failing at `n + 1`.

## Find a cut that fits graphics, audio and cue timing
%%%
tag := "transitions-find-a-cut-that-fits-graphics-audio-and-cue-timing"
%%%

Graphics can switch at tick 4, and audio can switch at tick 6. A second graphics load at tick 5 blocks ticks 6 through 8. The first common cut is tick 9. The cue allows the switch at tick 10.

Import `Gamelib.Verification.Residency.Transitions`, `Gamelib.Time.Transition.Budget`.

```lean
namespace TransitionsExamples.FindACutThatFitsGraphicsAudioAndCueTiming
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

private def checkResult1 : Bool :=
  match TransitionRule.resolve rule 1 8 [.cue,.graphics,.audio] with
    | .error failed => failed == [.graphics,.audio]
    | .ok _ => false
#guard checkResult1
end TransitionsExamples.FindACutThatFitsGraphicsAudioAndCueTiming
```

Each rule uses the same clock. Asset types, prices and rolling widths can differ. `TransitionRule.during` accepts any tick in the listed half-open windows. An empty list of windows accepts no tick. `TransitionRule.all []` accepts every tick.

Use `TransitionRule.resolve` to get the earliest common cut or the items that conflict. In the example, graphics and audio already conflict by tick 8, so the report omits the cue. `resolve_spec` proves that every proper sublist of the conflict admits a cut. Input order can affect which conflict appears. If the lower bound exceeds the upper bound, the range itself is empty and the conflict is `[]`.

## Allow for a delayed scene change
%%%
tag := "transitions-allow-for-a-delayed-scene-change"
%%%

A scene change can take effect up to two ticks after the request. The cue permits ticks 4 and 5, then ticks 9 through 11. A request at tick 4 can miss the first window if it takes effect at tick 6. Tick 9 is the earliest request that covers every possible delay.

Import `Gamelib.Time.Transition.Delay`.

```lean
namespace TransitionsExamples.AllowForADelayedSceneChange
open Gamelib

def cue := TransitionRule.during [⟨4,6,by decide⟩,⟨9,12,by decide⟩]

#guard cue.firstFailure? 4 == some 6
#guard (cue.tolerate 1).earliest? 0 9 == some 4
#guard (cue.tolerate 2).earliest? 0 9 == some 9
#guard (cue.tolerate 5).test 4 == false
#guard (cue.longestWindow? 0 11).map (fun w => (w.start,w.stop)) == some (9,12)
end TransitionsExamples.AllowForADelayedSceneChange
```

`tolerate d` checks every tick from the request through the request plus `d`, including both endpoints. At tick 4 a five-tick delay ends at tick 9. Both endpoints pass, but the gap between them rules out the request. Apply `tolerate` to `TransitionRule.all` to protect a combination of loading budgets and timing rules.

The bounds passed to `earliest?` constrain the request. To enforce a deadline on the actual cut, include that deadline in the rule before applying `tolerate`. `longestWindow?` instead keeps the entire run inside the inclusive search bounds and returns a half-open window. Equal lengths favor the earliest start. It returns `none` if no tick passes.

`firstFailure_spec` identifies the first failure at or after a given tick, or proves all later ticks pass. `tolerate_iff` and `longestWindow_spec` prove coverage and optimal length. The search checks possible resets and uses binary search for the length, so large tick gaps need no per-tick scan.

## Minimize the cost of missed transition cues
%%%
tag := "transitions-minimize-the-cost-of-missed-transition-cues"
%%%

The player must finish reading before the scene changes. A music beat falls at tick 6 and a camera cut at tick 4. Missing the beat costs three points. Missing the camera cut costs one. The lowest-cost transition is at tick 6.

Import `Gamelib.Verification.Residency.Transitions`.

```lean
namespace TransitionsExamples.MinimizeTheCostOfMissedTransitionCues
open Gamelib

inductive Cue where
  | readingDone | beat | camera
  deriving BEq

def rule : Cue → TransitionRule
  | .readingDone => TransitionRule.during [⟨4,9,by decide⟩]
  | .beat => TransitionRule.during [⟨6,7,by decide⟩]
  | .camera => TransitionRule.during [⟨4,5,by decide⟩]

def price (cue : Cue) := if cue == .beat then 3 else 1

private def checkResult1 : Bool :=
  match TransitionRule.prefer rule 0 8 price [.readingDone] [.beat,.camera] with
    | .ok choice => choice.tick == 6 && choice.missed == [.camera] && choice.total == 1
    | .error _ => false
#guard checkResult1

#guard TransitionRule.tradeoffs rule 0 8 price [.readingDone] [.beat,.camera] ==
  [⟨4,[.beat],3⟩,⟨6,[.camera],1⟩]

def allowance := TransitionRule.withinPenalty [(rule .beat,3),(rule .camera,1)] 3
#guard (TransitionRule.all [rule .readingDone,allowance]).earliest? 0 8 == some 4
end TransitionsExamples.MinimizeTheCostOfMissedTransitionCues
```

`prefer` enforces every required rule, then minimizes the sum of prices for missed preferences. Equal totals favor the earliest tick. The report preserves preference order, repeated entries and zero-price misses. If the required rules conflict, the error contains a conflicting sublist of those rules. `prefer_spec` proves the cost, tie order and conflict guarantees.

`tradeoffs` lists the first feasible cut and each subsequent cut that lowers the total cost. Waiting from tick 4 to tick 6 saves two points. Tick 5 misses both cues, so it adds no option. The list is empty if no cut satisfies the required rules.

`mem_tradeoffs_iff` proves that a cut appears exactly when it is feasible and every earlier feasible cut costs more. Each search starts after the previous result and requires a strictly lower cost. Large gaps between ticks or prices do not require a scan of every intermediate value.

Use `withinPenalty` when the maximum acceptable cost is fixed. The example allows three points, so the earlier camera cut becomes feasible. Both operations accept loading budgets built with `LoadBudget.transitionRule` alongside timing windows.

# Preparation and playback
%%%
tag := "transitions-preparation-and-playback"
%%%

## Reserve memory while waiting for a beat
%%%
tag := "transitions-reserve-memory-while-waiting-for-a-beat"
%%%

The game needs a four MiB map texture ready for tick 9. Preparation takes two to four ticks, and the result can wait for up to four ticks. A request at tick 3 could finish at tick 5 while a five MiB preview still occupies memory. A request at tick 4 avoids that overlap and reuses the map already present at ticks 6 and 7.

Import `Gamelib.Time.Preparation.Planning`, `Gamelib.Time.Capacity.Limits`.

```lean
namespace TransitionsExamples.ReserveMemoryWhileWaitingForABeat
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
end TransitionsExamples.ReserveMemoryWhileWaitingForABeat
```

`Capacity.roomFor` counts each key once in the chosen pool. `storedPlan?` checks the storage rule at every waiting tick for every possible preparation time. It chooses the earliest cut and then the earliest request. A result that finishes exactly at the cut needs no waiting space.

`Plan.reserve` books the half-open interval from completion to the cut. Use the shortest possible duration to reserve the longest wait. `Stored.reserve_fits` proves that adding these reservations preserves the shared memory limit when the original scene fits.

## Keep a musical cut within the resource budget
%%%
tag := "transitions-keep-a-musical-cut-within-the-resource-budget"
%%%

A scene uses three units of memory at tick 3. The new scene needs three units during preparation, one while waiting and two for the first two ticks of playback. The pool holds four units. The tempo doubles at beat 2, so the next three beats fall at ticks 4, 5 and 6.

Import `Gamelib.Interaction.Rhythm.Resources`.

```lean
namespace TransitionsExamples.KeepAMusicalCutWithinTheResourceBudget
open Gamelib

def intro : Tempo := { bpm := 120, ticksPerMinute := 240 }
def song := intro.toMap.change 2 240
def pulse : BeatGrid := { step := 1 }
def scene : List (Booking Unit String) := [⟨(),"old",Window.mk 3 4⟩]
def pool : Capacity String :=
  ⟨4, fun k => if k == "ready" then 1 else if k == "play" then 2 else 3⟩
def use : TransitionRule.Resources String :=
  { preparing := ["load"], waiting := ["ready"], playing := ["play"], playTicks := 2 }
def allow := TransitionRule.all []
def prep : Interval Nat := ⟨1,2,by decide⟩

#guard use.planOnGrid? () scene pool allow allow prep pulse song 4 4 1 == none
#guard use.planOnGrid? () scene pool allow allow prep pulse song 4 6 1 == some ⟨4,6⟩
#guard use.minimumHoldOnGrid? () scene pool allow allow prep pulse song 4 4 == some (2,⟨1,4⟩)
#guard use.minimumHoldOnGrid? () scene pool allow allow prep pulse song 4 6 == some (1,⟨4,6⟩)

def budget (latest wait : Nat) :=
  use.minimumLimitOnGrid? () scene allow allow prep pulse song 4 latest wait pool.cost

#guard budget 4 1 == some (6,⟨2,4⟩)
#guard budget 4 2 == some (4,⟨1,4⟩)
#guard budget 6 1 == some (3,⟨4,6⟩)
#guard budget 6 0 == none

def choices (latest : Nat) :=
  use.frontierOnGrid () scene allow allow prep pulse song 4 latest pool.cost

#guard choices 4 == [(1,6),(2,4)]
#guard choices 6 == [(1,3)]
end TransitionsExamples.KeepAMusicalCutWithinTheResourceBudget
```

With the four-unit pool, request at tick 1 to cut at tick 4. Preparation finishes by tick 3 and the prepared scene fits alongside the existing scene. If preparation takes only one tick, the result must wait two ticks. With a one-tick wait limit, the earliest feasible request starts at tick 4 for a cut at tick 6.

`Resources.cutRule` accepts a cut tick exactly when some request fits the timing and shared capacity constraints. It checks all possible preparation durations and the entire playback reservation, including ticks past the upper cut bound. An existing scene that already exceeds the limit rules out every cut.

`Resources.planOnGrid?` applies the {ref "modeling-schedule-bars-and-subdivisions-across-tempo-changes"}[beat grid] to the feasible cuts. It minimizes the cut tick and then the request tick. `Resources.minimumHoldOnGrid?` minimizes the waiting allowance first. Both searches use inclusive cut bounds. See `cutRule_iff`, `planOnGrid_spec` and `minimumHoldOnGrid_spec`.

Use `Resources.minimumLimitOnGrid?` to size the pool for a fixed wait limit. Pass the cost function alone. At tick 4 with one tick of waiting, preparation can overlap the old scene and require six units. Allowing two ticks of waiting reduces the peak to four. Extending the cut deadline to tick 6 lets the two scenes use separate time slots, so three units suffice.

`minimumLimitOnGrid_spec` proves that the selected plan reaches the minimum peak. Ties favor the earliest cut, then the earliest request. A result of `none` means no plan meets the timing constraints at any capacity. The scheduler uses the peak of a feasible timing plan as the upper bound for binary search. For custom planners, `Resources.minimumLimitFor_spec` gives the same guarantee given a feasible plan and a proof that the planner selects the earliest cut and request under each limit.

Use `Resources.frontierOnGrid` when both the waiting allowance and capacity can change. Each pair gives the maximum wait in ticks and the shared capacity. With a deadline of tick 4, one extra tick of waiting saves two units of memory. With a deadline of tick 6, one tick of waiting and three units suffice. No extra wait saves more memory.

`frontierOnGrid_spec` proves that the list contains every feasible pair for which reducing either value requires increasing the other. Pairs appear in increasing order of wait. The list is empty when no cut meets the timing constraints. The search bounds the wait by the latest cut tick and the capacity by the peak of a minimum-wait plan.

Pass a pair’s capacity and wait to `planOnGrid?` to recover the earliest plan. `frontierOnGrid_plan` proves that the plan uses the full allowance after the shortest preparation and reaches the reported peak capacity.

## Budget all three transition phases
%%%
tag := "transitions-budget-all-three-transition-phases"
%%%

The staging buffer needs three MiB until the map is ready. The map stays in memory until the cut. The next scene displays the preview for three ticks. At tick 5 the staging buffer and the preview need eight MiB together. At tick 9 both scenes use the same preview, so it costs five MiB in total.

Import `Gamelib.Time.Preparation`.

```lean
namespace TransitionsExamples.BudgetAllThreeTransitionPhases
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

#guard decide (phases.Fits () scene (pool 8) request cut duration beats 8 11 4 ⟨4,9⟩)
#guard !decide (phases.Fits () scene (pool 7) request cut duration beats 8 11 4 ⟨4,9⟩)
#guard phases.firstOverload? () scene duration (pool 2) ⟨3,9⟩ == some ⟨2,3,["staging"]⟩
#guard phases.firstOverload? () scene duration (pool 9) ⟨3,9⟩ == none

def overloadTick := (phases.firstOverload? () scene duration (pool 2) ⟨3,9⟩).map (·.tick)
#guard !overloadTick.any (· < 3)
#guard overloadTick.any (· ≤ 3)

example (stop : Nat) :
    overloadTick.any (· < stop) ↔ ∃ t < stop, ∃ d, duration.contains d ∧
      (pool 2).limit < (pool 2).sharedLoad
        (Capacity.activeAt () (scene ++ phases.bookings () ⟨3,9⟩ d) t) :=
  (phases.firstOverload_first () scene duration (pool 2) ⟨3,9⟩ (by decide)).before stop

#guard phases.firstFailure? () scene duration
  (fun keys => !(keys.contains "preview" && keys.contains "staging")) ⟨3,9⟩ ==
  some ⟨4,5,["preview","staging"]⟩
#guard phases.requiredLimit () scene duration cost ⟨3,9⟩ == 9
#guard phases.peakReport () scene duration cost ⟨3,9⟩ =
  ⟨2,5,["preview","map"],9⟩
#guard phases.minimumLimit? () scene request cut duration beats 8 11 4 cost ==
  some (8,⟨4,9⟩)
#guard selectPlan 8 == some ⟨4,9⟩
#guard selectPlan 7 == none
#guard Capacity.activeAt () (phases.bookings () ⟨4,9⟩ 3) 7 == ["map"]
end TransitionsExamples.BudgetAllThreeTransitionPhases
```

A request at tick 3 can finish at tick 5, when holding the map alongside the preview would cost nine MiB. Moving the request to tick 4 saves one MiB without changing the cut.

Use `decide` on `Buffered` to check the timing of a proposed plan or on `Fits` to check both timing and capacity. The request at tick 4 fits eight MiB and fails at seven.

If even the longest preparation finishes by the cut, `firstOverload?` finds the earliest tick when any allowed duration exceeds the limit. It checks the existing scene from tick zero, including time before the request. For a request at tick 3, the staging buffer alone exceeds two MiB immediately. The peak comes two ticks later. A result of `none` says nothing about beat alignment or waiting time.

The first overload occurs at tick 3. The interval `[0,3)` excludes it. An inclusive deadline of 3 catches it. Apply `before` or `by_deadline` to the proof from `firstOverload_first` to check either bound across all allowed durations.

Use `firstFailure?` for a rule on the active keys. The report gives the preparation duration, tick and keys in booking order. Duplicate keys appear in the report even though shared memory charges each key once. If both endpoint durations fail at the first failing tick, the report uses the shorter duration. In the example, only the longer preparation still needs the staging buffer when the preview appears.

Use `requiredLimit` for a fixed plan that finishes preparation by the cut for every allowed duration. It checks the shortest and longest durations. At each tick, any intermediate duration uses the same keys as one of those two schedules. `fits_iff_requiredLimit` proves that a plan fits exactly when it meets the timing rules and its required limit fits the budget.

Use `peakReport` to inspect the earliest tick that reaches the peak. The example returns a preparation time of two ticks, tick 5, the distinct keys in booking order and a total of nine MiB. When both endpoint schedules peak at the same tick with equal loads, the report uses the shorter duration. For a plan ready by the cut, `peakReport_spec` proves that the keys reproduce the load and no allowed duration reaches it earlier.

Use `minimumLimit?` to choose a plan without supplying a budget. It finds a timing solution and uses its peak as the upper bound for binary search. `minimumLimit_spec` proves that the result minimizes memory, then cut time, then request time. Here `none` means the timing rules alone rule out every plan.

`Resources.bookings` takes the actual preparation duration. With a request at tick 4 and a duration of three ticks, the map replaces the staging buffer at tick 7. The preview replaces the map at tick 9. Empty phases add no bookings. Include later use in the scene schedule if it continues beyond `playTicks`.

`Resources.plan_spec` proves that the selected plan fits every allowed duration and minimizes the cut tick, then the request tick. A result of `none` rules out every plan under the given constraints. This includes cases where the original scene alone exceeds the limit at any tick.
