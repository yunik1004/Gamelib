# Module guide

[README](../README.md) · [Verification guide](Verification.md) · [Choose an API](#choose-an-api-by-task) · [Module index](#module-index) · [Limits](#api-behavior-and-limits) · [Public imports](../Gamelib.lean) · [Modeling guide](Modeling.md) · [Finite models](Finite.md)

To derive an import from a file path, drop `.lean` and replace each `/` with `.`. For `Gamelib/Time/Schedule.lean`, write `import Gamelib.Time.Schedule`. Add `open Gamelib` to refer to `Gamelib.Window` as `Window`.

For assignment problems, `import Gamelib.Verification.Assignment` still exposes the complete API. To load a smaller set, use a submodule such as `Gamelib.Verification.Assignment.Path`. The submodules use the `Gamelib.Assignment` namespace.

For asset catalogs, `import Gamelib.Presentation.Selection.Basic` provides selection, viable IDs and direct attachments. The full `Gamelib.Presentation.Selection` import includes the count, budget and preference modules. All four use `Gamelib.AssetPlan`.

For nested assets, `import Gamelib.Presentation.Hierarchy.Paths` loads path operations without the catalog or assignment solver. Use `Gamelib.Presentation.Hierarchy.Basic` to assemble and audit instances. The full `Gamelib.Presentation.Hierarchy` import includes optimization, rebuilding and the complete selection API.

For cue recordings, `import Gamelib.Presentation.Attribution.Basic` provides exclusive assignment and synchronization. Choose `Attribution.Diagnosis` to inspect conflicts, `Attribution.Slack` to minimize the largest change or `Attribution.Cost` to minimize the total cost. Each includes `Basic`. The `Cost` module also includes `Slack` for searches that minimize the largest change before total cost. The full `Gamelib.Presentation.Attribution` import keeps all six modules and the complete assignment API available under their existing names.

For tap charts, `import Gamelib.Interaction.TapPlan` loads all four modules under `Gamelib.InputCue`. The following imports let you load just the definitions or stop at a particular planner.

| Import | Available operations |
|---|---|
| `Gamelib.Interaction.TapPlan.Basic` | Describe timing rules, state feasibility conditions and build tap or hold traces. |
| `Gamelib.Interaction.TapPlan.Instant` | Add `plan` and its failure row and feasibility proofs. |
| `Gamelib.Interaction.TapPlan.Spaced` | Add `planSpaced` and `greatestGap`. |
| `Gamelib.Interaction.TapPlan.Held` | Add `planHeld` and `greatestHold`. |

`Gamelib.Interaction.TimingAudit` imports only `TapPlan.Basic` from this family. Import `TapPlan` explicitly if you also need a planner.

## Choose an API by task

[Rules and verification](#rules-and-verification) · [Routes and AI](#routes-and-ai) · [Economy and strategy](#economy-and-strategy) · [Saves and sessions](#saves-and-sessions) · [Assets and constraints](#assets-and-constraints) · [Loading and scene transitions](#loading-and-scene-transitions) · [Controls and focus](#controls-and-focus) · [Text and accessibility](#text-and-accessibility) · [Audio and feedback](#audio-and-feedback)

### Rules and verification

| Task | API |
|---|---|
| Locate the first rejected input or failed transition | [`ReplayAudit.inspect`, `ReplayReport`](Verification.md#inspect-the-first-stop-in-a-recording) |
| Reproduce a specific error or rejected input | [`ReplayAudit.findStop`, `StopFilter`](Verification.md#find-a-specific-first-error-or-rejection) |
| Collect simultaneous and later errors in a replay | [`ReplayAudit.collect`, `timeline`, `filterMap`](Verification.md#report-failures-after-the-first-error) |
| Check several opening and transition rules in one search | [`ReplayAudit.combine`](Verification.md#search-several-checks-in-one-pass) |
| Reproduce a recorded sequence of signals | [`System.signalRoute`](Verification.md#reproduce-an-exact-event-sequence) |
| Select an event channel or reconstruct inputs from observed steps | [`System.mapSignals`, `Observation.capture`, `Observation.reproduce`](Verification.md#reproduce-selected-events-or-complete-steps) |
| Check whether a recording identifies one input list or find an alternative route | [`Observation.classifyRecording`, `System.otherRoute`](Verification.md#check-whether-a-recording-identifies-the-inputs) |
| Test a recording format for ambiguous input histories | [`Observation.findAmbiguity`](Verification.md#find-the-shortest-ambiguous-recording) |
| Find the longest reproducible prefix and distinguish an unreachable final state | [`System.signalPrefix`, `System.diagnoseSignals`](Verification.md#diagnose-a-recording-that-fails-to-replay) |
| Check requirements on an object | [`Requirement`, `Specification.Valid`](Verification.md#compose-design-requirements) |
| Check properties of related objects | [`Graph`, `Rule.needs`, `violations`](../Gamelib/Logic/Basic.lean) |
| Find inputs that match multiple rows | [`Decision.labels`, `Decision.audit`](Verification.md#1-find-overlapping-rules) |
| Find a path that selects a row or explain why it never wins | [`Decision.branch`, `Decision.blocker`, `System.findTransition`](../Gamelib/Verification/Branch.lean) |
| Size a pool of rechargeable uses | [`Recharge.State.run`, `Recharge.minimumCapacity`](Recharge.md#size-a-pool-of-rechargeable-uses) |
| Recharge spent uses independently | [`Recharge.parallelFull`, `Recharge.Parallel.minimumCapacity`](Recharge.md#recharge-spent-uses-independently) |
| Compare recharge policies | [`Recharge.parallel_of_serial`, `Recharge.parallel_minimum_le_serial`, `Recharge.parallel_wait_le_serial`](Recharge.md#compare-recharge-policies) |
| Find the longest recharge period | [`Recharge.Mode.periodLimit`, `Recharge.PeriodLimit.allows`](Recharge.md#find-the-longest-recharge-period) |
| Tune one period against several play patterns | [`Recharge.tune`, `Band.common`, `Band.conflict`](Recharge.md#tune-one-period-against-several-play-patterns) |
| Tune storage at a fixed recharge period | [`Recharge.tuneCapacity`, `Band.closest?`](Recharge.md#tune-storage-at-a-fixed-recharge-period) |
| Diagnose a failed trial | [`Recharge.audit`, `Recharge.auditPool`](Recharge.md#diagnose-a-failed-trial) |
| Tune period and storage together | [`Recharge.regions`, `Recharge.Adjustment.fit`](Recharge.md#tune-period-and-storage-together) |
| Summarize a replay in chunks | [`System.foldSignals`, `System.endpoint`](Verification.md#summarize-a-long-replay) |
| Keep the event summary before a rejected input or rule violation | [`System.monitorFold`, `System.monitorFoldFrom`](Verification.md#keep-the-total-before-a-failed-input) |
| Search for a shortest accepted run that violates a rule | [`System.findBreach`](Verification.md#find-a-shortest-contract-violation) |
| Find the first failure in an input trace | [`System.monitor`, `Failure`](Verification.md#2-find-the-first-violation-in-a-trace) |
| Prove that at least one trace exists and each trace meets its obligations | [`Rulebook.Valid`](Verification.md#distinguish-sampled-histories-from-exhaustive-checks) |
| Prove exact coverage of all natural numbers | [`Band.partitioned_iff`, `Band.resolve`](../Gamelib/Logic/Bands.lean) |
| Prove that every reachable state has a path to a goal | [`Progress.faults`, `Progress.safe`](Verification.md#3-prove-that-a-goal-remains-reachable) |
| Find reachable states without a route back | [`Transitions.audit`](../Gamelib/Space/Navigation.lean) |
| Find an infinite run violating an LTL formula | [`Model.countertrace`](Finite.md#search-for-an-ltl-violation) |
| Distinguish an unreachable goal from a run that postpones it forever | [`Model.softlock`, `Model.avoiding`](Finite.md#replay-a-progress-failure) |

### Routes and AI

| Task | API |
|---|---|
| Find jump speeds that reach a platform under a ceiling | [`Jump.speeds?`, `Jump.clears`](Platforming.md#check-a-platform-jump) |
| Check which ledge catches a jump after a direction change | [`Jump.steer`, `Jump.landings`](Platforming.md#change-direction-in-the-air) |
| Detect a thin ledge between ticks | [`Jump.sweptLandings`, `Jump.crossingTime`](Platforming.md#catch-a-ledge-between-ticks) |
| Check for walls and solid undersides before landing | [`Flight.blockers`, `Flight.safeLandings`](Platforming.md#check-the-approach-to-a-ledge) |
| Check a moving obstacle against a jump or another path | [`Trajectory.blockers`, `Flight.safeLandingsWith`](Platforming.md#move-obstacles-during-a-jump) |
| Land on a rising or reversing platform | [`Flight.movingLandings`, `Flight.safeMovingLandings`](Platforming.md#land-on-a-moving-platform) |
| Follow a platform after touchdown and find the edge time | [`Flight.rides`, `Ride.position?`, `Ride.edgeTime?`](Platforming.md#ride-and-walk-after-touchdown) |
| Check clearance while riding or walking | [`Ride.blockers`, `Ride.sweep`](Platforming.md#check-collisions-after-boarding) |
| Calculate sliding or bouncing velocity | [`Body.impact?`, `Impact.outgoing?`](Platforming.md#slide-or-bounce-after-impact) |
| Resolve simultaneous contacts or detect a squeeze | [`Body.respond`, `Impact.joint?`](Platforming.md#resolve-simultaneous-contacts) |
| Continue through multiple collisions in a tick | [`TickMotion.run`, `Result.resume`](Platforming.md#continue-after-a-bounce) |
| Limit slip against a moving surface | [`Friction.tangent`, `TickMotion.respondWith`](Platforming.md#apply-friction-at-impact) |
| Verify the minimum input count for each state | [`System.checkedDepths`, `System.checkDepths`, `System.depthIssues`, `System.DepthSpec.minimal`](Planning.md#count-the-fewest-inputs-to-each-state) |
| List states reachable within a limit or at any depth | [`System.checkedStates`, `StateReport`](Planning.md#list-reachable-states) |
| Choose actions at each state | [`System.findRouteBy`](Planning.md#choose-actions-at-each-state) |
| Separate a search cutoff from an unreachable goal | [`System.findRoute`](Planning.md#find-a-reachable-goal) |
| Minimize action costs that depend on state and emitted events | [`System.cheapest`, `System.checkCost`](Planning.md#find-the-cheapest-action-sequence) |
| Price actions available at each state | [`System.cheapestBy`, `System.cheapestWithinBy`](Planning.md#price-actions-available-at-each-state) |
| Minimize one cost while limiting another | [`System.cheapestWithin`, `System.capped`](Planning.md#minimize-energy-under-a-deadline) |
| Minimize two natural or rational costs | [`Pareto.frontier₂`, `Pareto.frontierRat`](Economy.md#minimize-two-costs) |
| Compare paths with state-dependent choices across budgets | [`System.tradeoffsBy`, `FrontierBySpec.bestWithin`](Planning.md#reuse-local-choices-across-budgets) |
| Query many budgets | [`BudgetIndex.build`, `Tradeoff.index`](Planning.md#query-many-budgets) |
| Reuse time and energy alternatives across budgets | [`System.tradeoffs`, `Tradeoff.bestWithin`](Planning.md#compare-time-and-energy-across-deadlines) |
| Reschedule appointments with travel time and shared resources | [`Agenda.revise`, `Agenda.Request.prefer`, `Agenda.issue`](Planning.md#revise-a-timetable-without-moving-past-appointments) |
| Maximize scheduled visits or minimize rescheduling and cancellation costs | [`Agenda.optimize`, `Agenda.timetable`, `Agenda.isolate`](Planning.md#optimize-appointments-across-the-whole-timetable) |
| Split independent timetable and assignment rows | [`Agenda.optimizeGroups`, `Assignment.minimizeComponents`](Planning.md#split-independent-appointments-before-optimization) |
| Notify players when visible appointments change | [`Bulletin.diff`, `Bulletin.system`, `Bulletin.apply_run`](Planning.md#notify-players-about-visible-timetable-changes) |
| Resume AI actions or interrupt them when priorities change | [`Routine.sequence`, `Routine.selector`, `Routine.system`](Planning.md#resume-or-interrupt-a-running-behavior) |
| Find the shortest replay exceeding a consecutive input cap | [`System.findRunOver`](Planning.md#check-a-limit-on-consecutive-inputs) |
| Find a repeatable loop or bound consecutive qualifying inputs | [`System.findLoop`, `System.longestRun`, `System.Loops.repeatable`](Planning.md#find-a-repeatable-input-sequence) |
| Distinguish a running cycle from a search cutoff | [`Routine.inspect`, `Orbit.scan`](Planning.md#detect-a-routine-that-keeps-running) |
| Query distant ticks on a repeating route | [`Orbit.prepare`, `Orbit.Table.get?`, `Routine.timeline`](Planning.md#query-a-distant-tick) |
| Find a maximum reachable value and a shortest witness | [`System.peak`](Planning.md#find-the-maximum-reachable-value) |
| Find a trapping input or the shortest escape keys from each reachable state | [`System.recovery`, `System.recoveryKeys`](Planning.md#check-for-an-escape-from-every-reachable-state) |
| Check whether every screen has a way back without a purchase | [`System.recoveryWith`, `System.worstRecoveryWith`, `System.permitting`](Planning.md#check-for-a-way-back-without-a-purchase) |
| Verify goal access from every reachable trigger state | [`System.recoveryWhen`, `System.recoveryWhen_sound`](Planning.md#check-recovery-after-a-trigger) |
| Measure the largest minimum input count after a trigger | [`System.worstRecoveryWhen`, `System.recoveryWhen_optimal`](Planning.md#measure-the-largest-number-of-required-inputs) |
| Find the shortest setup that misses a state-dependent budget | [`System.recoveryMiss`, `System.canEscape`, `System.recoveryMiss_pass`](Planning.md#find-the-shortest-setup-that-misses-an-input-budget) |
| Reproduce the longest minimum escape | [`System.worstRecovery`, `System.recoveryPath`](Planning.md#find-the-longest-return-to-a-goal) |
| Follow a subject inside map bounds | [`CameraRig.follow`, `CameraRig.camera`](Modeling.md#follow-a-subject-inside-map-bounds) |
| Keep several subjects inside screen windows | [`CameraRig.frame`, `CameraRig.frame_spec`](Modeling.md#keep-several-subjects-inside-screen-windows) |
| Keep subjects clear of the HUD | [`CameraRig.frameClear`, `Unobscured.project`](Modeling.md#keep-subjects-clear-of-the-hud) |
| Limit movement and diagnose a missed camera shot | [`CameraRig.trackWithin`, `panOptions`](Modeling.md#limit-camera-movement-per-frame) |
| Find HUD crossings between shots | [`CameraRig.checkTransition`, `Shot.obstructions`, `Tween.overlap`](Modeling.md#find-hud-crossings-between-shots) |
| Search every valid camera origin | [`CameraRig.gridRoute`, `gridShots`, `clearRegions`](Modeling.md#search-every-valid-camera-origin) |
| Route a camera around a panel | [`CameraRig.cameraRoute`, `detours`](Modeling.md#route-a-camera-around-a-panel) |
| Follow a subject from a fractional camera origin | [`CameraRig.trackZoom`, `Zoom.track_still`](Modeling.md#track-a-subject-across-zoom-changes) |
| Choose a zoom level and camera origin | [`CameraRig.autoZoom`, `Shot.camera`](Modeling.md#choose-a-zoom-level) |
| Check whether an actor fits through a doorway | [`FloorPlan.route`, `FloorPlan.follow`](Modeling.md#test-a-doorway-with-different-footprints) |
| Plan around timed doors and pressure plates | [`PhasePlan.route`, `PhasePlan.follow`](Modeling.md#wait-for-a-timed-door) |
| Avoid obstacles that move during the turn | [`Traffic.route`, `Traffic.conflicts`](Modeling.md#route-past-moving-obstacles) |

### Economy and strategy

| Task | API |
|---|---|
| Combine stat modifiers and find the choices that reach each extreme | [`Modifier.bounds`, `Tuning.validWith`](Modeling.md#combine-stat-modifiers) |
| Find the first recovery or depletion threshold by a deadline | [`TimedEffect.timeToLevel?`, `Capacity.FirstAt.by_deadline`](Modeling.md#keep-a-resource-within-its-limits) |
| Cap resource recovery and depletion each tick | [`TimedEffect.balance`, `Tuning.Level.evolve`, `Capacity.foldSpans`](Modeling.md#keep-a-resource-within-its-limits) |
| Find the earliest cumulative target crossing | [`TimedEffect.timeTo?`, `Capacity.firstTotal?`](Modeling.md#find-the-first-time-a-total-reaches-a-target) |
| Sum a signed rate or count ticks above a threshold | [`TimedEffect.total`, `TimedEffect.uptime`, `Capacity.integralRatOn`](Modeling.md#schedule-temporary-stat-changes) |
| Maximize complete requests under a slot limit | [`Window.select`, `TimedEffect.selectKey`](Modeling.md#fit-the-most-requests-into-a-fixed-number-of-slots) |
| Size stack limits and identify peak requests | [`TimedEffect.requiredLimit`, `peakSources`, `noBlocks_iff`](Modeling.md#size-a-stack-limit) |
| Identify blocked requests and trace replacements | [`TimedEffect.audit`, `TimedEffect.audit_entry`](Modeling.md#explain-a-blocked-or-replaced-effect) |
| Schedule temporary stat changes and find the first violation | [`TimedEffect.compile`, `TimedEffect.firstFailure?`](Modeling.md#schedule-temporary-stat-changes) |
| Restrict bonuses by equipment or prior choices | [`Modifier.Policy.bounds`, `Tuning.validUnder`](Modeling.md#restrict-modifier-combinations) |
| Trigger an effect by current value or find the least reachable value above a threshold | [`Modifier.Conditional.bounds`, `Conditional.least?`](Modeling.md#trigger-a-modifier-at-a-stat-threshold) |
| Compare multiple stats on the same choices | [`Modifier.Policy.tradeoffs`, `Policy.track`, `Policy.frontier`](Modeling.md#compare-stats-on-the-same-equipment-choices) |
| Limit the total cost of upgrades | [`Modifier.Policy.budget`](Modeling.md#share-a-budget-across-stages) |
| Replay recorded payouts and check the final inventory | [`FirstHit.replayStock`, `FirstHit.replayStock_spec`](Economy.md#replay-recorded-payouts) |
| Check transfers against individual balances | [`Ledger.byOwner`, `Exchange.transfer`](Economy.md#verify-the-sender-and-recipient) |
| Reconcile inventory snapshots with ordered grants and costs | [`Ledger.findIssue`, `Exchange.discrepancy?`](Economy.md#reconcile-item-counts-with-events) |
| Track balances when payouts vary by outcome | [`FirstHit.stockOutcomes`, `FirstHit.PayoutAttempt`](Economy.md#track-balances-when-payouts-vary-by-outcome) |
| Fund repeated attempts with several resources and refunds | [`FirstHit.minimumStock`, `FirstHit.minimumGrant`, `FirstHit.stockDraw`, `Exchange.affordablePrefix`](Economy.md#fund-repeated-attempts-with-several-resources) |
| Find the fewest attempts at a fixed budget | [`AttemptMenu.minimumAttempts`, `Threshold.findGrowing?`](Finite.md#find-the-fewest-attempts-at-a-fixed-budget) |
| Trade attempts for budget at a target probability | [`AttemptMenu.resourceFrontier`, `Threshold.minimalPairs`, `Threshold.minimalPairsFrom`](Finite.md#trade-attempts-for-budget) |
| Find budgets that improve success | [`AttemptMenu.budgetCurve`, `Threshold.changePoints`](Finite.md#find-budgets-that-improve-success) |
| Compare first draws, success probabilities and spending | [`AttemptMenu.actionValues`, `AttemptMenu.startWith?`](Finite.md#compare-first-draws-and-their-costs) |
| Minimize expected spending at maximum success | [`AttemptMenu.efficient`, `AttemptPolicy.expectedSpend`](Finite.md#minimize-spending-at-maximum-success) |
| Reuse optimal decisions across repeated draws | [`AttemptMenu.solve`, `AttemptMenu.solveEfficient`, `AttemptMenu.minimumBudgetCached`](Finite.md#reuse-decisions-across-repeated-draws) |
| Maximize success within a budget and an attempt limit | [`AttemptMenu.best`, `AttemptMenu.policy`, `AttemptMenu.minimumBudget`](Finite.md#choose-the-best-draw-after-each-result) |
| Adapt each draw to remaining funds and attempts | [`AttemptPolicy.outcomes`, `AttemptPolicy.successChance`, `AttemptPolicy.minimumBudget`](Finite.md#choose-a-draw-using-the-remaining-budget) |
| Change prices and odds after each result | [`AttemptPlan.outcomes`, `AttemptPlan.stopReason`, `AttemptPlan.completionCosts`](Finite.md#change-the-next-attempt-after-a-draw) |
| Budget for multiple rewards with independent resets | [`FirstHit.completionCosts`, `Distribution.chanceWithin`, `Distribution.minimumCost`](Finite.md#budget-for-several-rewards-after-odds-reset) |
| Find a reward budget and expected spending | [`FirstHit.probabilityWithin`, `FirstHit.minimumBudget`, `FirstHit.spending`, `FirstHit.expectedSpend`](Finite.md#budget-for-a-sequence-of-attempts) |
| Find when a reward reaches or exceeds a target probability | [`FirstHit.firstAtLeast`, `FirstHit.firstAbove`](Finite.md#find-the-earliest-attempt-for-a-target-probability) |
| Compare rewards after a win | [`Distribution.given`, `Distribution.expectation_given`, `Distribution.bayes`](Finite.md#compare-rewards-after-a-win) |
| Combine conditional and independent draws | [`Distribution.bind`, `Distribution.productWith`](Finite.md#combine-weighted-draws) |
| Prove a mean stays constant over time | [`Distribution.expectation_evolve_of_step`](Finite.md#prove-a-mean-stays-constant-over-time) |
| Find a ticket for a recorded outcome | [`Distribution.ticketFor`, `Distribution.draw?`](Finite.md#find-a-ticket-for-a-recorded-outcome) |
| Merge repeated outcomes and preserve probabilities | [`Distribution.compact`, `Distribution.probability_compact`](Finite.md#merge-repeated-outcomes) |
| Check changing odds and guaranteed rewards after misses | [`FirstHit.draw`, `FirstHit.probabilityBy`, `FirstHit.guarantee`, `FirstHit.expectedAttempts`](Finite.md#find-the-first-success-after-repeated-misses) |
| Draw a hand without replacement and count matches | [`Deck.draw`, `Deck.probabilityAt`, `Deck.weights`](Finite.md#draw-cards-without-replacement) |
| Replay card draws and recover tickets from original positions | [`Deck.deal`, `Deck.firstInvalid`, `Deck.ticketsFor`](Finite.md#replay-an-ordered-draw) |
| Compute the starting reserve for a plan | [`Budget.required`, `Budget.solvent_iff`](../Gamelib/Core/Resources.lean) |
| Sum resource changes over repeated cycles | [`Orbit.Table.totals`, `Orbit.Totals.get?`](Economy.md#sum-production-and-consumption-over-many-cycles) |
| Size a sustainable reserve or quantify recurring losses | [`Orbit.Totals.reserve`](Economy.md#size-a-reserve-for-repeated-production) |
| Find the first tick with insufficient stock | [`Orbit.Totals.firstShortage`](Economy.md#find-the-first-inventory-shortage) |
| Find the maximum cash balance or a repeatable gain | [`System.auditCash`](Economy.md#bound-cash-over-any-number-of-trades) |
| Explain why a recipe failed and list missing quantities | [`SlotBag.preview`, `Exchange.shortfalls`](Economy.md#explain-a-failed-recipe) |
| Keep equipment and reserved slots out of crafting | [`SlotBag.craftWithin`, `SlotBag.restrict`](Economy.md#protect-equipment-and-reserved-space) |
| Place crafting results in slots with different restrictions | [`SlotBag.craft`, `SlotBag.craft_iff`](Economy.md#fit-a-recipe-into-restricted-slots) |
| Split, merge or swap stacks in fixed slots | [`SlotBag.applyEdit`, `SlotBag.replay`](Economy.md#move-items-between-fixed-slots) |
| Check whether a recipe fits after merging item stacks | [`StackBag.occupancy`, `StackBag.settle`](Economy.md#check-stack-limits-after-crafting) |
| Find grants that fit an inventory budget | [`Exchange.supplies`](Economy.md#find-the-smallest-grants-that-unlock-crafting) |
| Compare crafting actions with inventory grants | [`Exchange.supplyFrontier`](Economy.md#trade-off-grants-against-crafting-steps) |
| Minimize crafting time or recipe count under a deadline | [`Exchange.leastCost`, `Exchange.planWithin`](Economy.md#compare-crafting-time-with-recipe-count) |
| Check whether crafting can produce unlimited resources | [`Exchange.audit`](Economy.md#check-for-unlimited-production) |
| Find the first outcome when restarts are possible | [`Chain.firstOutcome`, `Chain.absorb`](Finite.md#which-outcome-comes-first) |
| Compare successful runs with all attempts | [`Chain.passage`, `Chain.hitting`, `Chain.byStep`](Finite.md#separate-successful-runs-from-abandoned-attempts) |
| Find mixed strategy profiles and check deviations | [`Contest.equilibria`, `Contest.nash`](Finite.md#find-mixtures-beyond-two-choices) |

### Saves and sessions

| Task | API |
|---|---|
| Combine relationship changes and suppress duplicate rewards | [`Standing.settle`, `Standing.system`, `Standing.signal_keys`](Systems.md#settle-relationship-changes-at-scene-boundaries) |
| Distinguish first rewards, lost access and re-entry | [`Milestone.system`, `Milestone.activeKeys`, `Milestone.replay_rewards`](Systems.md#grant-a-reward-once-and-track-re-entry) |
| Retry blocked rewards and prevent duplicate claims | [`Claims.system`, `Claims.request`, `System.run_receipts`](Systems.md#retry-a-reward-when-inventory-is-full) |
| Verify a saved route and lap splits before resuming | [`TrialClock.snapshot`, `TrialClock.restore`](Systems.md#verify-a-saved-time-trial-against-its-log) |
| Exclude pauses from timestamped trial results | [`TimeTrial.beginAt`, `TrialClock.read`, `TrialClock.result_total`](Systems.md#read-time-trials-from-wall-timestamps) |
| Reconcile accepted runs and report conflicting scores | [`ReceiptBook.merge`, `ReceiptBook.merge_runs_iff`](Systems.md#merge-receipts-from-two-devices) |
| Keep late results off the current panel | [`RemoteView.complete`, `RemoteView.complete_changes_iff`](Systems.md#keep-late-results-off-the-current-panel) |
| Resume interrupted requests in order | [`Outbox.recover`, `Outbox.system`, `Outbox.run_tickets`](Systems.md#resume-a-queue-after-a-restart) |
| Retry saved submissions and ignore late replies | [`Outbox.start`, `Outbox.finish`, `Outbox.resolve`](Systems.md#retry-a-timed-out-submission) |
| Return the first accepted result on submission retries | [`ReceiptBook.run`, `ReceiptBook.Event.fresh`](Systems.md#count-a-submitted-run-only-once) |
| Merge new scores without replaying earlier submissions | [`Index.update`, `Direction.update_eq`](Systems.md#merge-a-batch-of-new-scores) |
| Reject backdated submissions and freeze results | [`Season.beginLedger`, `Ledger.ingest`, `Ledger.advance`](Systems.md#reject-backdated-submissions-during-live-play) |
| Close play before the submission deadline | [`Season.accepted`, `Season.settle`, `Season.settled_stable`](Systems.md#close-a-season-after-a-submission-grace-period) |
| Retry a season award without partial credit | [`Index.rewards`, `Claims.bundles`, `Claims.bundles_rollback`](Systems.md#claim-a-season-reward-as-one-bundle) |
| Budget prizes and overlapping bonuses | [`Index.rewardBudget`, `Leaderboard.grants`](Systems.md#budget-rank-rewards-with-ties) |
| Include every player tied at a cutoff | [`Index.ranks`, `Index.rankOffset`](Systems.md#include-every-player-tied-at-a-cutoff) |
| Page through standings and center the display on a player | [`Leaderboard.higher.index`, `Index.page`, `Index.around`](Systems.md#reuse-a-leaderboard-across-player-queries) |
| Rank lower times or penalties in their original units | [`Leaderboard.lower.rows`, `Leaderboard.lower.view`](Systems.md#rank-lower-times-first) |
| Rank personal bests and show a player outside the top rows | [`Leaderboard.rows`, `Leaderboard.view`](Systems.md#rank-personal-bests-and-display-ties) |
| Check lap order, resume a time trial and update personal records | [`TimeTrial.run`, `TimeTrial.finish`, `Result.updated`](Systems.md#save-a-time-trial-after-the-final-lap) |
| Save relationship history and replay long campaigns | [`Standing.Index.system`, `Index.load?`, `Index.resume_eq`](Systems.md#save-and-resume-relationship-history) |
| Locate missing, duplicate or changed save rows | [`TableAudit.diagnose`, `Standing.Index.rebuild`](Systems.md#compare-saved-rows-with-a-trusted-checkpoint) |
| Identify changed saves and pairs of states with identical data | [`SaveCodec.findLoss`, `SaveCodec.findCollisionIndexed`](Systems.md#check-a-save-format-for-lost-progress) |
| Detect changed gameplay after a partial save | [`SaveCodec.firstLoss`, `SaveCodec.findDrift`, `Observation.findDifference`, `Observation.diagnose`](Systems.md#check-gameplay-after-a-partial-save) |
| Find reloads that fix an observed difference | [`SaveCodec.singleRepairs`, `SaveCodec.repairRecord`](Systems.md#check-gameplay-after-a-partial-save) |
| Check save compatibility across releases | [`Migration.findFailure`, `Migration.resume`](Systems.md#check-saves-across-game-versions) |
| Locate the first rejected multiplayer turn | [`Session.replayChecked`](Modeling.md#recover-a-session) |

### Assets and constraints

| Task | API |
|---|---|
| Resolve nested sockets and preserve a world pose across parents | [`Assembly.placeAt`, `Assembly.preparePlacements`, `Rigid3.attach`, `Rigid3.relativeTo`](Assets.md#place-a-nested-attachment-in-world-space) |
| Sample a 3D orientation and rotate attachment offsets | [`Rotation3.mix`, `Rotation3.rotate`, `Rotation3.compose`](Assets.md#rotate-a-model-and-its-attachment-points) |
| Interpolate a heading across zero or preserve whole turns | [`Circular.wrap`, `Circular.delta`, `Animation.Layer.circular`](Assets.md#rotate-across-zero-or-keep-full-turns) |
| Choose one marker source during a crossfade | [`Animation.MarkerTrack.leader`, `Animation.MarkerTrack.events`](Assets.md#choose-one-footstep-track-during-a-crossfade) |
| Emit clip markers across loops, cuts and skipped ticks | [`Animation.Clip.markers`, `Animation.Layer.events`](Assets.md#emit-footsteps-across-playback-updates) |
| Reuse a pause schedule across frames | [`PausePlan.index`, `PausePlan.Index.apply`, `PausePlan.Index.nextFree`](Assets.md#reuse-a-pause-schedule-across-frames) |
| Pause selected tracks across overlapping intervals | [`PausePlan.prepare`, `PausePlan.apply`](Assets.md#pause-selected-tracks-on-a-shared-timeline) |
| Switch speed while retaining fractional progress | [`PlaybackClock.change`, `PlaybackClock.events`](Assets.md#switch-speeds-during-playback) |
| Change pose and marker speed together | [`PlaybackRate.sourceAt`, `PlaybackRate.events`](Assets.md#change-playback-speed) |
| Seek within clips and replay a layer stack | [`Animation.Clip.index`](Assets.md#rotate-a-model-and-its-attachment-points), [`Animation.prepareLayers`, `Animation.Playback.poseAt`](Assets.md#layer-a-landing-over-a-walk-cycle) |
| Layer a masked animation over a loop and interrupt it | [`Animation.prepare`, `Animation.Layer`, `Animation.poseAt`](Assets.md#layer-a-landing-over-a-walk-cycle) |
| Rank themes by the cost of unmet preferences | [`Assembly.preferVariants`, `Assembly.VariantReport`](Assets.md#keep-mounted-assets-in-one-theme) |
| Replay the first use of an exception | [`MountPlan.findWaiverUse`, `findWaiverChange`, `waiverChanges`](Assets.md#replay-the-first-use-of-an-exception) |
| Review exceptions across game states | [`MountPlan.reviewWaivers`, `reviewReachable`, `activeWaivers`, `activeReachable`, `withWaivers`](Assets.md#review-exceptions-across-game-states) |
| Review exceptions after an edit | [`Assembly.reviewWaivers`, `WaiverReview`, `reviewWaivers_minimum`](Assets.md#review-exceptions-after-an-edit) |
| Apply an exception at one path | [`MountWaiver`, `Assembly.auditWithWaivers`, `repairWithWaivers`, `staleWaivers`](Assets.md#apply-an-exception-at-one-path) |
| Compare exceptions for one asset | [`Assembly.contentAlternatives`, `contentAlternatives_waive`](Assets.md#compare-exceptions-for-one-asset) |
| Explain conflicting rules on a shared asset | [`Assembly.contentConflicts`, `Assembly.contentRules`](Assets.md#explain-conflicting-rules-on-a-shared-asset) |
| Repair a shared payload across all required paths | [`Assembly.repairContent`, `repairContent_iff`](Assets.md#repair-a-payload-shared-by-several-paths) |
| Apply several content edits and reject inconsistent replacements | [`Assembly.reviseMany`, `ContentEdit`, `RevisionIssue`](Assets.md#revise-a-shared-asset-and-check-every-required-path) |
| Replace parts and rewire mounts | [`Assembly.partDiff`, `Assembly.applyPatch`, `PartEdit`, `PatchIssue`](Assets.md#replace-parts-and-rewire-mounts) |
| Merge edits to individual content fields | [`Assembly.mergeChangesWith`, `Assembly.mergeField`, `Visual.mergeFields?`](Assets.md#merge-fields-inside-an-asset), [`Audio.mergeFields?`](Audio.md#merge-clip-and-mix-edits) |
| Merge independent changes to parts and mount slots | [`Assembly.mergeChanges`, `MergeIssue`, `MergeConflict`](Assets.md#merge-independent-assembly-changes) |
| Check a patch against a changed assembly | [`Assembly.patchConflicts`, `Assembly.applyPatchFrom`, `ReplayIssue`](Assets.md#replace-parts-and-rewire-mounts) |
| Replay or undo changes to shared asset content | [`Assembly.contentDiff`, `reviseMany_replay`, `reviseMany_undo`](Assets.md#revise-a-shared-asset-and-check-every-required-path) |
| Verify batch order independence and repeated application | [`Assembly.reviseMany_iff`, `reviseMany_congr`, `reviseMany_idempotent`](Assets.md#revise-a-shared-asset-and-check-every-required-path) |
| Revise a shared asset and check every required path | [`Assembly.reviseAt`, `Assembly.editContent`, `Assembly.mapContent`](Assets.md#revise-a-shared-asset-and-check-every-required-path) |
| Keep mounted assets in one theme | [`Assembly.matchVariants`, `VariantMatch`](Assets.md#keep-mounted-assets-in-one-theme) |
| Check mounted assets, palettes and allowed slots | [`Assembly.audit`, `VisualRule`](Assets.md#check-a-character-and-its-mounted-assets) |
| Check attachment and appearance changes across game states | [`MountPlan.findIssue`, `Assembly.auditChange`](Assets.md#check-a-carried-item-across-game-states) |
| Detect lost or duplicated attachments | [`MountPlan.attachmentLedger`, `MountPlan.ledger`](Assets.md#detect-duplicated-or-lost-attachments) |
| Verify handoffs and required owners | [`MountPlan.attachmentAudit`, `MountPlan.ownerAudit`](Assets.md#check-inventory-across-several-characters) |
| Verify recorded moves between slots | [`MountPlan.placementAudit`, `MountPlan.placementLedger`](Assets.md#check-the-destination-slot-of-a-move) |
| Move a container with all nested items | [`MountPlan.relocationAudit`, `Relocation.check`](Assets.md#move-a-container-with-its-contents) |
| Mix container moves, grants and consumption | [`MountPlan.editAudit`, `PlacementEdit.check`](Assets.md#mix-moves-with-grants-and-consumption) |
| Check party changes and equipment together | [`MountPlan.rosterAudit`, `RosterEdit.check`](Assets.md#check-joins-and-departures-during-a-handoff) |
| Declare equipment on arrival or departure | [`Loadout`, `RosterEdit.joinWith`, `RosterEdit.leaveWith`](Assets.md#bring-equipment-into-and-out-of-the-party) |
| Count matching slots or distinct asset IDs across alternatives | [`MountQuota`, `Assembly.auditQuotas`, `Assembly.explainQuota`](Assets.md#require-a-matching-asset-in-either-hand) |
| Check details under every matching mount | [`MountGroup`, `Assembly.auditGroups`](Assets.md#check-details-under-every-matching-mount) |
| Break preference ties across layouts | [`AssetPlan.repairLayouts`, `AssetPlan.repairRebuild`](Assets.md#break-preference-ties-across-layouts) |
| Minimize penalties for unmet assembly rules | [`AssetPlan.repairTree`, `TreeRules.accepts`, `Hierarchy.bindings`](Assets.md#minimize-penalties-for-unmet-assembly-rules) |
| Isolate conflicting assembly rules | [`AssetPlan.TreeRules`, `AssetPlan.diagnoseTree`](Assets.md#isolate-conflicting-assembly-rules) |
| Select catalog parts with relative mount rules | [`AssetPlan.minimizeGroupedTree`, `AssetPlan.screenLayout`, `AssetPlan.groupLimits`, `Hierarchy.acceptsGroups`, `Hierarchy.auditSourceGroups`](Assets.md#select-catalog-parts-with-relative-mount-rules) |
| Compare IDs and visual properties across mounted parts | [`Assembly.auditPairs`, `MountPair.allPairs`](Assets.md#compare-mounted-assets) |
| Skip layouts the catalog cannot fill | [`AssetPlan.canAssign`, `AssetPlan.feasibleLayouts`](Assets.md#skip-layouts-the-catalog-cannot-fill) |
| Limit paths during generation | [`AssetPlan.pathLayoutsWithin`, `AssetPlan.pathLayoutsWhere`](Assets.md#limit-paths-during-generation) |
| Choose optional branches | [`AssetPlan.completePaths`, `AssetPlan.pathLayouts`](Assets.md#choose-optional-branches) |
| Optimize nested assets under a budget | [`AssetPlan.minimizeTree`, `AssetPlan.minimizeTrees`](Assets.md#optimize-nested-assets-under-a-budget) |
| Mount nested assets with independent children | [`AssetPlan.assembleTree`](Assets.md#assemble-nested-assets) |
| Check supplied paths, links and source data against a catalog | [`AssetPlan.auditTree`](Assets.md#check-a-supplied-assembly-against-the-plan) |
| Select compatible assets and isolate conflicting slots | [`AssetPlan.select`, `AssetPlan.viableIds`, `AssetPlan.assemble`](Assets.md#select-compatible-assets-from-a-catalog) |
| Select assets and diagnose conflicting quotas | [`AssetPlan.diagnoseCounts`, `AssetPlan.assembleCounted`, `AssetPlan.assembleWhere`, `Assignment.solveCounted`, `Assignment.solveWhere`](Assets.md#select-assets-under-a-shared-quota) |
| Isolate conflicting asset requirements | [`AssetPlan.diagnose`, `AssetPlan.constrain`](Assets.md#identify-conflicting-asset-rules) |
| Charge for blocks and tiers | [`Charge`, `Assignment.repairLimitsWith`, `AssetPlan.repairLimitsWith`](Assets.md#charge-for-blocks-and-tiers) |
| Price the smallest budget increases | [`Assignment.repairLimits`, `AssetPlan.repairLimits`, `Assignment.Objective.overages`](Assets.md#price-the-smallest-budget-increases) |
| Isolate conflicting budgets | [`Assignment.diagnoseLimits`, `AssetPlan.diagnoseLimits`](Assets.md#isolate-conflicting-budgets) |
| Inspect complete selections for each alternative | [`AssetPlan.assembliesById`, `AssetPlan.classifyMinimum`, `Assignment.solutionsByKey`](Assets.md#compare-the-cost-of-slot-alternatives) |
| Compare the cost of slot alternatives | [`AssetPlan.minimumById`, `AssetPlan.optimalIds`, `Assignment.minimumByKey`, `Assignment.cheapestKeys`](Assets.md#compare-the-cost-of-slot-alternatives) |
| Keep several budgets while minimizing delay | [`Assignment.Limit`, `Assignment.minimizeWithin`, `AssetPlan.minimizeWithin`](Assets.md#keep-several-budgets-while-minimizing-delay) |
| Limit or price distinct resources | [`Assignment.Limit.distinct`, `Assignment.Objective.shared`, `Assignment.sharedKeys`, `Assignment.forcedKeys`](Assets.md#charge-once-for-shared-resources) |
| Combine mounting costs and quotas | [`AssetPlan.minimizeWith`, `Assignment.minimizeWith`, `Assignment.Objective`](Assets.md#combine-mounting-costs-and-quotas) |
| Price each missing or extra unit | [`AssetPlan.balanceCounts`, `Assignment.CountCost`, `Assignment.balanceCounts`](Assets.md#select-assets-under-a-shared-quota) |
| Minimize the cost of missed quotas | [`AssetPlan.repairCounts`, `Assignment.repairCounts`](Assets.md#select-assets-under-a-shared-quota) |
| Minimize the cost of unmet asset rules | [`AssetPlan.repair`, `Preference.minimize`](Assets.md#identify-conflicting-asset-rules) |
| Compare replacement and removal costs | [`AssetPlan.rebuildLayouts`, `Hierarchy.editCost`](Assets.md#compare-replacement-and-removal-costs) |
| Rebuild under a budget | [`AssetPlan.rebuildWithin`, `Hierarchy.changeCost`](Assets.md#rebuild-under-a-budget) |
| Minimize asset replacements after a rule change | [`AssetPlan.prefer`, `AssetPlan.rebuild`](Assets.md#rebuild-a-costume-after-a-rule-change) |
| Check for forced choices or find two distinct solutions | [`Assignment.support`, `Assignment.classifyBy`, `Assignment.classifyMinimumBy`, `Assignment.optimalSupport`](Modeling.md#check-whether-a-design-choice-is-forced) |
| Explain the cost of combined requests | [`Assignment.requestCost`, `Assignment.compareCosts`, `Assignment.compareWithin`, `AssetPlan.requestCost`](Modeling.md#explain-the-cost-of-combined-requests) |
| Diagnose a combination of design requests | [`Assignment.diagnose`, `Booking.routePinned`](Modeling.md#isolate-conflicting-design-requests) |
| Find the least costly preferences to relax | [`Assignment.repair`, `Assignment.repairWithin`](Modeling.md#minimize-the-cost-of-unmet-preferences) |

### Loading and scene transitions

| Task | API |
|---|---|
| Schedule a cut under audio and memory limits | [`LoadBudget.transitionRule`, `TransitionRule.Resources.plan?`](Transitions.md#schedule-a-cut-under-audio-and-memory-limits) |
| Minimize peak memory across loading windows | [`Assignment.Objective.peakShared`, `Capacity.peakBy`, `Capacity.peakTimeBy`, `Capacity.sharedOverloadWindows`](Transitions.md#minimize-peak-memory-across-loading-windows) |
| Minimize cumulative memory under a peak limit | [`Assignment.Objective.totalShared`, `Capacity.integralBy`](Transitions.md#minimize-cumulative-memory-under-a-peak-limit) |
| Choose between keeping and reloading an asset | [`Assignment.Objective.acquisitions`, `Capacity.acquisitionCost`](Transitions.md#choose-between-keeping-and-reloading-an-asset) |
| Carry assets across a scene transition | [`Capacity.acquisitionsFrom`, `Capacity.releasesFrom`, `Assignment.Objective.acquisitionsFrom`](Transitions.md#carry-assets-across-a-scene-transition) |
| Limit loading costs across consecutive ticks | [`Capacity.acquisitionWindows`, `Assignment.Objective.peakAcquisitions`](Transitions.md#limit-loading-costs-across-consecutive-ticks) |
| Keep a rolling budget across scene transitions | [`LoadBudget.advance`, `Assignment.Objective.peakAcquisitionsWithHistory`](Transitions.md#keep-a-rolling-budget-across-scene-transitions) |
| Resume a schedule and find its remaining peak | [`Booking.suffixAt`, `Capacity.peakAfter`, `Capacity.peakTimeAfter`](Transitions.md#resume-a-schedule-and-find-its-remaining-peak) |
| Find the earliest affordable transition | [`LoadBudget.earliestTransition`, `Threshold.firstBetween?`](Transitions.md#find-the-earliest-affordable-transition) |
| Find a cut that fits graphics, audio and cue timing | [`LoadBudget.transitionRule`, `TransitionRule.all`, `TransitionRule.resolve`](Transitions.md#find-a-cut-that-fits-graphics-audio-and-cue-timing) |
| Allow for a delayed scene change | [`TransitionRule.firstFailure?`, `TransitionRule.tolerate`, `TransitionRule.longestWindow?`](Transitions.md#allow-for-a-delayed-scene-change) |
| Minimize the cost of missed transition cues | [`TransitionRule.prefer`, `TransitionRule.tradeoffs`, `TransitionRule.withinPenalty`](Transitions.md#minimize-the-cost-of-missed-transition-cues) |
| Reserve memory while waiting for a beat | [`Capacity.roomFor`, `TransitionRule.storedPlan?`, `TransitionRule.Plan.reserve`](Transitions.md#reserve-memory-while-waiting-for-a-beat) |
| Query active tasks at many ticks | [`Capacity.index`, `BookingIndex.lookup`](Transitions.md#query-one-calendar-at-many-ticks) |
| Budget all three transition phases | [`TransitionRule.Resources.plan?`, `Resources.bookings`, `Resources.requiredLimit`, `Resources.peakReport`, `Resources.minimumLimit?`](Transitions.md#budget-all-three-transition-phases) |

### Controls and focus

| Task | API |
|---|---|
| Turn analog readings into button presses | [`Analog.Axis.read`, `Analog.Gate.active`, `Analog.system`](Controls.md#turn-analog-readings-into-button-presses) |
| Read a stick with a circular dead zone | [`Analog.Stick.read`, `Stick.heading`, `Stick.level`](Controls.md#read-a-stick-with-a-circular-dead-zone) |
| Keep a menu direction near a sector boundary | [`Analog.Stick.system`, `Stick.next`, `Stick.next_zero`](Controls.md#keep-a-menu-direction-near-a-sector-boundary) |
| Fit a direction margin to recorded inputs | [`Stick.limits`, `Stick.tune`, `Stick.closest`](Controls.md#fit-a-direction-margin-to-recorded-inputs) |
| Distinguish a tap from a held button | [`Hold.system`, `Hold.between`, `System.pipe`](Controls.md#distinguish-a-tap-from-a-held-button) |
| Isolate one key in a recording | [`Hold.isolateInput`, `Hold.isolate_run`, `System.runFrom_project`](Controls.md#isolate-one-key-in-a-recording) |
| Fit hold delays and repeat periods | [`Hold.Trial.limit`, `Hold.tune`, `Hold.observed`](Controls.md#fit-hold-delays-and-repeat-periods) |
| Fit a shared delay and period together | [`Hold.tuneRepeating`, `Hold.schedule`](Controls.md#fit-a-shared-delay-and-period-together) |
| Constrain a repeating event by its deadlines | [`Cadence.Schedule.fit`, `Schedule.periods`, `Schedule.delays`](Controls.md#constrain-a-repeating-event-by-its-deadlines) |
| Wait for a second tap | [`DoubleTap.system`, `DoubleTap.replay_count`](Controls.md#wait-for-a-second-tap) |
| Inspect pending taps for one key | [`DoubleTap.isolate_replay`, `DoubleTap.isolate_run`](Controls.md#inspect-pending-taps-for-one-key) |
| Remove intermediate ticks from a replay | [`DoubleTap.compact`, `compactFrom_eq`, `replay_compact`](Controls.md#remove-intermediate-ticks-from-a-replay) |
| Fit double-tap gaps and single-tap deadlines | [`DoubleTap.tune`, `DoubleTap.tune_spec`](Controls.md#fit-a-double-tap-gap-and-a-single-tap-deadline) |
| Choose which taps form a double | [`DoubleTap.Group.trialsFor`, `Group.forecast`, `Group.tune_forecast`](Controls.md#choose-which-taps-form-a-double) |
| Check press durations against a tap sequence | [`DoubleTap.Group.recording`, `Group.recording_iff`](Controls.md#check-press-durations-against-a-tap-sequence) |
| Replay overlapping keys and check event order | [`DoubleTap.KeyTrack.audit`, `KeyTrack.compare`, `TraceDiff.find`](Controls.md#replay-overlapping-keys) |
| Fit and verify overlapping keys | [`DoubleTap.KeyTrack.fit`, `fit_exists_iff`, `fit_iff`, `play_track`](Controls.md#fit-and-verify-overlapping-keys) |
| Buffer an action until it becomes available | [`InputBuffer.system`, `InputBuffer.replay_correct`](Controls.md#buffer-an-action-until-it-becomes-available) |
| Tune a buffer without changing a replay | [`InputBuffer.profile`, `InputBuffer.Bounds.combine`](Controls.md#tune-a-buffer-without-changing-a-replay) |
| Resolve conflicts between buffer recordings | [`InputBuffer.Bounds.tune`, `Band.fit`](Controls.md#resolve-conflicts-between-buffer-recordings) |
| Rebind keys across contexts with minimum changes | [`Keymap.rebind`, `Keymap.missing`](Controls.md#rebind-controls-across-contexts) |
| Minimize distinct physical controls | [`Keymap.compact`, `Keymap.compact_covers`](Controls.md#reduce-the-number-of-physical-controls) |
| Migrate a recorded replay between input layouts | [`Binding.remap`, `Binding.controller`](Controls.md#replay-the-same-actions-after-rebinding) |
| Minimize replay effort and forbid key transitions | [`Binding.remapCheapest`, `Assignment.cheapestPath`](Controls.md#minimize-effort-across-a-replay) |
| Find actions blocked by input restrictions | [`Binding.findPolicyGap`, `Binding.effortPolicy`](Controls.md#find-actions-blocked-by-input-restrictions) |
| Choose controls without future inputs | [`Binding.live`, `ResponseGame.synthesize`, `ResponseGame.reply`](Controls.md#choose-controls-during-live-play) |
| Explain a failed live controller | [`ResponseGame.challenges`, `ResponseGame.impossible_iff`](Controls.md#explain-why-live-controls-fail) |
| Find a shortest replay lost after rebinding | [`Binding.findGap`](Controls.md#find-an-action-lost-after-rebinding) |
| Reproduce the first screen that breaks a fixed target | [`RegionPanel.areaIssue`, `RegionPanel.findAreaIssue`, `AreaReport`](Controls.md#reproduce-a-blocked-button-at-a-fixed-position) |
| Measure a fixed target after every pointer replay | [`RegionPanel.largestReachableArea`](Controls.md#measure-a-button-across-reachable-screens) |
| Keep one hit area across layouts and states | [`PointerTarget.sharedArea`, `PointerTarget.largestSharedArea`](Controls.md#keep-a-button-usable-at-the-same-position) |
| Measure the largest usable button | [`Panel.largestActionArea`, `RegionPanel.largestActionArea`, `Rect.largestRegionPatch`, `Threshold.greatest?`](Controls.md#measure-the-largest-usable-button) |
| Check a hit area across neighboring regions | [`RegionPanel.actionArea`, `RegionPanel.actionWorks`, `Rect.findRegionPatch`](Controls.md#sample-rectangular-controls-at-their-edges) |
| Locate the first failure in row order | [`Rect.firstRegionIssue`, `Rect.firstRegionIssue_spec`](Modeling.md#find-the-first-failing-pixel) |
| Sample rectangular controls at their edges | [`RegionPanel.pointerInputs`, `RegionPanel.findPointerIssue`, `Rect.samplePoints`](Controls.md#sample-rectangular-controls-at-their-edges) |
| Place widgets and check screen margins | [`Rect.inset`, `FrameSpec.place`, `FrameSpec.minimum`, `Panel.outsideSafe`](Layout.md#place-widgets-inside-a-safe-area) |
| Stack notices or buttons and fit the largest permitted gap | [`StackLayout.place`, `StackLayout.required`, `StackLayout.fitGap`](Layout.md#stack-notices-or-menu-buttons) |
| Turn pages and preserve selection after resizing | [`Pager.rows`, `Pager.select`, `Pager.address`, `StackLayout.pager`](Layout.md#page-through-a-list-and-keep-the-preferred-slot) |
| Restore a saved selection or report duplicate IDs | [`Pager.locate`, `Pager.Location`](Layout.md#restore-selection-after-sorting-or-filtering) |
| Scroll to a focused control and translate pointer input | [`ScrollView.reveal`, `Panel.revealFocus`, `Panel.scrolled`](Layout.md#scroll-to-a-focused-control) |
| Keep a focused row and its hint clear of overlays | [`Panel.focusFrame`, `Panel.revealFocusClear`, `ScrollView.revealClear`](Layout.md#keep-a-focused-row-clear-of-fixed-overlays) |
| Reproduce an obscured focus target after controller input | [`FocusScroll.findIssue`, `FocusScroll.diagnose`, `FocusScroll.resolve`](Layout.md#find-the-shortest-focus-replay-that-leaves-a-control-obscured) |
| Set a scroll speed for a focus deadline | [`FocusScroll.motion`, `FocusScroll.arrival`, `FocusScroll.minimumSpeed`, `ScrollMotion.atTick`](Layout.md#set-a-scroll-speed-for-a-focus-deadline) |
| Replay rapid focus changes and locate missed deadlines | [`FocusScroll.playback`, `FocusScroll.firstFault`, `FocusScroll.findMiss`](Layout.md#replay-interrupted-scrolling) |
| Fit one scroll speed to several recordings | [`FocusScroll.fitSpeed`, `FocusScroll.PassesAll`](Layout.md#fit-one-scroll-speed-to-several-recordings) |
| Search every pointer position across changing screens | [`Panel.pointerInputs`, `Panel.findPointerIssue`](Controls.md#search-every-pointer-position) |
| Find a button that the game rejects or handles incorrectly | [`Panel.checkAction`, `Panel.firstActionIssue`, `Panel.findActionIssue`](Controls.md#find-a-button-that-stops-working) |
| Find a hit area that triggers one action | [`Panel.actionArea`, `Rect.findPatch`](Modeling.md#find-a-region-that-triggers-one-action) |
| Preview settings and restore the saved display on timeout | [`EditSession.Preview.system`, `Preview.displayed`](Controls.md#preview-settings-with-a-confirmation-deadline) |
| Ignore delayed confirmations from previous dialogs | [`Preview.Queued.system`, `Queued.request_iff`, `System.audit_runFrom`](Controls.md#ignore-replies-from-an-earlier-preview) |
| Locate the first rejected save event across log chunks | [`EditSession.inspect`, `EditSession.inspectFrom`](Controls.md#diagnose-a-rejected-save-event) |
| Apply or discard a draft across tabs and audit save events | [`EditSession.system`, `EditSession.canApply`, `EditSession.audit`](Controls.md#apply-or-discard-edits-across-tabs) |
| Find unreachable widgets and focus traps by device | [`Panel.focusPaths`](Controls.md#find-focus-traps-on-one-screen) |
| Verify access to each required action from every reachable focus position | [`Panel.activationPath`, `Panel.auditActions`](Controls.md#check-whether-a-device-can-perform-every-action) |
| Minimize presses across several actions | [`Panel.actionSequence`](Controls.md#minimize-presses-for-a-sequence-of-actions) |
| Check controller input across screens | [`Panel.controller`, `Panel.requiredKeys`](Controls.md#follow-controller-focus-across-screens) |
| Restore the opening widget after nested dialogs | [`Panel.modalController`, `Panel.modalStep`](Controls.md#restore-focus-through-nested-dialogs) |
| Check maximum nesting and repeatable dialog loops | [`Panel.nesting`, `System.focusOverflow`, `Panel.findFocusGrowth`](Controls.md#detect-unbounded-dialog-nesting) |

### Text and accessibility

| Task | API |
|---|---|
| Find the first unreadable tick per visible widget | [`TextFade.firstMiss`, `Panel.fadeIssues`, `Panel.readableFades`](Systems.md#find-the-first-unreadable-tick-on-a-panel) |
| Find the minimum text opacity and check a fade | [`Contrast.minimumInkOpacity`, `inkPasses`, `fadePasses`](Systems.md#check-text-opacity-during-a-fade) |
| Check opaque sRGB colors | [`SRGB.contrast`](Systems.md#check-opaque-srgb-colors) |
| Check text over changing backgrounds | [`Contrast.passes`, `Panel.readable`](Systems.md#check-hud-contrast-over-a-changing-scene) |
| Repair shared theme colors with the fewest edits | [`Palette.repair`](Systems.md#repair-a-shared-ui-palette) |
| Price individual colors | [`Palette.choose`](Systems.md#price-individual-colors) |
| Budget for changes to shared colors | [`Palette.repairWith`, `Palette.changeCost`](Systems.md#budget-for-shared-colors) |
| Separate palette conflicts from uncertain comparisons | [`Palette.diagnose`](Systems.md#isolate-conflicting-palette-requirements) |
| Write conditional dialogue and find a shortest path to a broken menu | [`Dialogue.Script.choices`, `Dialogue.Script.audit`](Text.md#check-branching-dialogue) |
| Find a dialogue trap, replay a loop or bound every conversation | [`Dialogue.Script.completion`](Text.md#check-whether-every-conversation-ends) |
| Identify a choice that blocks a specific ending and find a shortest alternative | [`Dialogue.Script.endingAccess`](Text.md#find-the-choice-that-closes-a-route) |
| Reproduce a translation or layout error on a playable path | [`Dialogue.Script.auditText`](Text.md#find-a-missing-translation-during-play) |
| Find two visible replies that display the same label | [`Dialogue.Script.auditLabels`](Text.md#check-for-indistinguishable-replies) |
| Check translations and substituted UI text | [`Localization.audit`](Text.md#check-translations-and-display-budgets) |
| Find focus labels that collide after substitution | [`LabelPlan.audit`, `LabelPlan.findFailure`](Text.md#find-ambiguous-controls-after-translation) |
| Fit dialogue into a fixed number of lines | [`LineWrap.fit`, `Localizer.substitute`](Text.md#fit-translated-dialogue-into-a-text-box) |
| Size one box for several translations | [`LineWrap.sharedWidth`](Text.md#size-one-dialogue-box-for-several-translations) |
| Adjust caption times to fit a shared panel | [`Caption.Panel.retime`](Text.md#adjust-caption-times-to-fit-a-shared-panel) |
| Schedule clipped fades and custom per-row timing rules | [`Caption.FadePanel.retimeTogether`, `Caption.FadePanel.minimumTogether`, `Caption.Panel.retimeWhere`, `Caption.Panel.minimumWhere`](Text.md#schedule-captions-with-clipped-fades) |
| Budget readable ticks across fading captions | [`Caption.readableTicks`, `Caption.Panel.checkFades`, `withTextFade`](Text.md#budget-reading-time-during-caption-fades) |
| Generate caption times from playback | [`Caption.timeRows`, `Caption.readingShortfalls`](Text.md#generate-caption-times-from-playback) |
| End captions when a protected sound takes over | [`Stealing.duration_iff`, `Caption.auditTrace`, `Caption.gapTrace_spec`](Text.md#end-captions-when-a-voice-is-replaced) |
| Check captions across ducking intervals | [`Caption.duckGaps`, `Duck.firstUncovered`, `VoicePool.traceDucks`](Text.md#check-captions-across-ducking-intervals) |
| Check captions after volume and fades | [`Caption.auditMix`, `Fade.levelFor`, `Caption.mixGap_spec`](Text.md#check-captions-after-volume-and-fades) |
| Require both playback and captions | [`Caption.auditPlayback`, `Caption.minimumVoices`](Text.md#require-both-playback-and-captions) |
| Align captions with a gain threshold | [`Caption.auditGain`, `Caption.gainGap_spec`](Text.md#align-captions-with-a-gain-threshold) |
| Find missing or lingering captions after voice stealing | [`Caption.audit`, `Window.coveredUntil`](Text.md#check-captions-against-audible-playback) |
| Fit overlapping captions within a shared line limit | [`Caption.Panel.minimumWidth`, `Caption.Panel.crowded`](Text.md#size-a-panel-for-overlapping-captions) |
| Synchronize caption times across languages | [`Caption.Panel.retimeTogether`, `Caption.Panel.minimumTogether`](Text.md#synchronize-caption-times-across-languages) |
| Check substitutions and synchronize translated tracks | [`Caption.synchronize`, `Caption.synchronizeFades`](Text.md#check-substitutions-and-synchronize-translated-tracks) |
| Adjust timing independently for each locale | [`Caption.Panel.sharedRetime`, `Caption.Panel.minimumRetimedWidth`](Text.md#adjust-timing-independently-for-each-locale) |
| Size a caption panel across locales and identify failures | [`Caption.translate`, `Caption.Panel.sharedWidth`](Text.md#share-a-caption-panel-across-locales) |

### Audio and feedback

| Task | API |
|---|---|
| Give sound and effects a shared period | [`Cadence.Tracks.fit`, `Tracks.conflict`, `Timing.events`](Audio.md#give-sound-and-effects-a-shared-period) |
| Count channels for repeating clips across a window | [`Cadence.Timing.bookings`, `Timing.demand`, `Timing.channels_iff`](Audio.md#count-channels-for-repeating-clips-across-a-window) |
| Size a bus for indefinite playback | [`Cadence.Timing.peakDemand`, `Timing.firstDemand`, `Timing.peakDemand_le_iff`](Audio.md#size-a-bus-for-indefinite-playback) |
| Combine tracks with different periods | [`Cadence.Mix.onBus`, `Mix.startCount`, `Mix.firstDemand`](Audio.md#combine-tracks-with-different-periods) |
| Find the first simultaneous start | [`Cycle.intersect`, `Cycle.common`, `Cadence.Mix.alignedStarts`](Audio.md#find-the-first-simultaneous-start) |
| Change tempo inside a judgment window | [`TempoMap.change`, `TempoMap.schedule`](Modeling.md#change-tempo-inside-a-judgment-window) |
| Check many rests on one key | [`KeyChange.index`, `KeyChange.Index.quiet`](Modeling.md#check-many-rests-on-one-key) |
| Plan hold and release times | [`InputCue.planHeld`, `InputCue.heldTrace`, `InputCue.greatestHold`](Modeling.md#plan-hold-and-release-times) |
| Require a gap between taps | [`InputCue.planSpaced`, `InputCue.greatestGap`](Modeling.md#require-a-gap-between-taps) |
| Find a playable tap schedule | [`InputCue.plan`, `InputCue.tapTrace`](Modeling.md#find-a-playable-tap-schedule) |
| Prove a tap replay hits every row | [`InputCue.replayEnd`, `InputCue.Fits.replay`](Modeling.md#prove-a-tap-replay-hits-every-row) |
| Prove a held replay hits every row | [`InputCue.HeldFits.replay`, `InputCue.heldTrace_edges`](Modeling.md#prove-a-held-replay-hits-every-row) |
| Check holds, recovery, chart hits and extra presses in a recording | [`InputCue.review`, `Timing.audit`](Modeling.md#check-a-complete-input-recording) |
| Judge presses and rests in one chart | [`BeatCue.compile`, `InputCue.judge`](Modeling.md#judge-presses-and-rests-in-one-chart) |
| Judge inputs and rests in beats | [`Tempo.due`, `Tempo.window?`, `Tempo.prompt?`](Modeling.md#judge-inputs-in-beats) |
| Align a scene change with musical beats | [`TransitionRule.earliestOn?`, `TransitionRule.earliestAligned?`, `TransitionRule.onCycle`](Audio.md#align-a-scene-change-with-musical-beats) |
| Start preparation before a beat | [`TransitionRule.plan?`, `TransitionRule.requestFor?`, `TransitionRule.withLead`](Audio.md#start-preparation-before-a-beat) |
| Hold a prepared scene until the beat | [`TransitionRule.bufferedPlan?`, `TransitionRule.minimumHold?`, `TransitionRule.Plan.waitAfter`](Audio.md#hold-a-prepared-scene-until-the-beat) |
| Find the first overlap of recurring windows | [`Cycle.Pulse.firstCommon`, `Cycle.peakPulse`, `Cadence.Mix.peakPulses`](Audio.md#find-the-first-overlap-of-recurring-windows) |
| Size a bus when only some tracks can peak together | [`Cadence.Mix.overlapCount`, `Cycle.Pulse.overlaps`](Audio.md#size-a-bus-when-only-some-tracks-can-peak-together) |
| Size an audio bus and identify overlapping clips | [`Capacity.peak`, `Capacity.overloadWindows`](Audio.md#limit-overlapping-sounds-and-effects) |
| Check music ducking during interrupted playback | [`VoicePool.ducks`, `Duck.Request.fixedAttack`, `Duck.attenuation`, `Duck.firstGap`, `Duck.firstExcess`](Audio.md#duck-music-during-playback) |
| Protect dialogue and replace the oldest ambience | [`VoicePool.Stealing.frames`, `Stealing.victim_spec`](Audio.md#protect-dialogue-and-replace-the-oldest-ambience) |
| Size a voice pool and identify the first dropped clip | [`VoicePool.required`, `VoicePool.firstLoss`, `VoicePool.prepare`, `VoicePool.frames`](Audio.md#simulate-voice-stealing-on-an-audio-bus) |
| Require playback above a gain threshold | [`VoicePool.gainMinimum`, `VoicePool.gainDurations`](Audio.md#require-playback-above-a-gain-threshold) |
| Adjust music while keeping dialogue fixed | [`GainMix.fitSlider`, `GainMix.sliderVolume`](Audio.md#keep-dialogue-fixed-while-reducing-music) |
| Find the first gain excess and reduce the master volume | [`GainMix.firstExcess`, `GainMix.fit`](Audio.md#fit-a-mix-to-a-gain-limit) |
| Find the peak combined gain across overlapping fades | [`GainMix.peakTick`, `GainMix.peak_le_iff`](Audio.md#find-the-peak-combined-gain) |
| Crossfade two clips | [`Fade.crossfade`, `Fade.above`, `VoicePool.gains`](Audio.md#crossfade-two-clips) |
| Carry playback across scene transitions | [`Booking.Segment.compile`](Audio.md#carry-playback-across-scene-transitions) |
| Share one priority policy across scenes | [`VoicePool.Scenario`, `VoicePool.bestAcross`](Audio.md#share-one-priority-policy-across-scenes) |
| Compare sound priorities at a fixed voice limit | [`VoicePool.bestPriority`, `VoicePool.shortfallCost`](Audio.md#choose-priorities-for-a-fixed-voice-limit) |
| Guarantee minimum playback for selected sounds | [`VoicePool.minimumFor`, `VoicePool.shortfalls`](Audio.md#guarantee-a-minimum-playback-time) |
| Maximize total value under a shared budget | [`Capacity.allocate`, `Capacity.frontier`](Audio.md#choose-effects-under-a-shared-budget) |
| Maximize clip value across a fixed channel pool | [`Booking.scheduleWithin`, `Booking.scheduleWithin_channels`](Audio.md#maximize-playback-value-across-a-fixed-channel-pool) |
| Schedule whole clips on one channel | [`Booking.schedule`](Audio.md#schedule-uninterrupted-clips-on-one-channel) |
| Pack every clip into the fewest channels | [`Booking.channels`](Audio.md#play-every-clip-with-the-fewest-channels) |
| Assign eligible channels or isolate a conflict | [`Booking.routeChannels`, `Booking.channelConflict`](Audio.md#route-clips-to-eligible-channels) |
| Keep fixed channels and limit the cost of reassignments | [`Booking.routePreferred`, `Booking.routeWithin`](Audio.md#keep-channel-changes-within-budget) |
| Count pulses after alpha blending | [`LightLayer.composite`, `LightLayer.bounds`, `LightLayer.above`](Audio.md#count-pulses-after-alpha-blending) |
| Count distinct pulses and limit starts in a rolling window | [`Window.runs`, `Window.onsets`, `Window.onsetOverloads`](Audio.md#count-distinct-pulses-across-layers) |
| Track feedback across repeated rejections | [`System.withFeedback`, `System.acceptedInputs`](Audio.md#suppress-repeated-warnings-after-a-rejection) |
| Find missing feedback on accepted or rejected inputs | [`System.findInputIssue`, `System.firstInputIssue`](Audio.md#check-feedback-on-accepted-and-rejected-inputs) |
| Find a selected first feedback failure by time and input count | [`CueProgram.earliestIssue`, `earliestIssueWithin`, `issueTradeoffs`, `failureTime`](Systems.md#find-the-earliest-failure-in-game-time) |
| Bound consecutive pauses with pending feedback | [`CueProgram.findStall`, `longestStall`, `findStallOver`](Systems.md#find-the-earliest-failure-in-game-time) |
| Inspect simultaneous feedback failures | [`CueTick.issues`, `CueProgram.firstIssues`](Systems.md#advance-several-feedback-ticks-per-input) |
| Check pauses and multi-tick inputs | [`CueProgram.watchBatches`, `runTicks`, `ReplayAudit.firstSignal`](Systems.md#advance-several-feedback-ticks-per-input) |
| Search repeating games with bounded feedback windows | [`CueProgram.watch`, `findTickIssue`](Systems.md#check-feedback-in-a-repeating-game) |
| Generate response windows from gameplay events | [`CueProgram.replayAudit`, `CueSession`](Systems.md#generate-feedback-rules-from-actual-triggers) |
| Catch late or duplicated feedback during gameplay | [`CuePlan.liveIssues`, `CuePlan.replayAudit`](Systems.md#check-feedback-while-a-game-runs) |
| Check timing and repetition of feedback | [`CueRule.satisfied`, `Quota.violations`](../Gamelib/Presentation/Feedback.lean) |
| Assign one recorded output to one trigger | [`CuePlan.assign`](Systems.md#assign-each-cue-to-one-trigger) |
| Synchronize each trigger occurrence separately | [`CueProgram.plan`, `CuePlan.groupOffsets`](Systems.md#synchronize-each-trigger-occurrence-separately) |
| Set different lead and delay limits for each channel pair | [`CuePlan.triggerOffsets`, `CuePlan.offsetsBy`](Systems.md#synchronize-each-trigger-occurrence-separately) |
| Identify the trigger, channels and required change for a conflict | [`CuePlan.explainSync`, `CuePlan.conflictWitness?`, `ConflictWitness.repaired`](Systems.md#synchronize-each-trigger-occurrence-separately) |
| Synchronize UI, sound and effects | [`CuePlan.synchronize`, `CuePlan.minimumSlack`, `CuePlan.assignAtMinimumSlack`, `CuePlan.explainSync`, `Matching.solvePairs`](Systems.md#synchronize-ui-sound-and-effects) |
| Price early and late responses separately | [`CuePlan.SlackPrice`, `CuePlan.minimumSlackCost`, `CuePlan.minimumSlackCostWithin`](Systems.md#price-early-and-late-responses-separately) |
| Minimize the largest change before comparing prices | [`CuePlan.repairAtMinimumSlack?`, `CuePlan.repairAtMinimumSlackWithin?`](Systems.md#price-early-and-late-responses-separately) |
| Inspect a least-cost timing repair and its individual charges | [`CuePlan.repairSlack?`, `CuePlan.repairSlackWithin?`, `SlackRepair.repaired`](Systems.md#price-early-and-late-responses-separately) |
| Minimize total timing changes | [`CuePlan.minimumTotalSlack`, `CuePlan.minimumTotalSlackWithin`, `Matching.minimizePairs`, `Matching.minimizePairsWith`](Systems.md#minimize-the-sum-of-timing-changes) |
| Bound the time between every pair of feedback channels | [`CuePlan.Offset.group`, `CuePlan.minimumSlack`](Systems.md#synchronize-ui-sound-and-effects) |
| Preserve cue order while adjusting timing | [`CuePlan.OffsetBudget`, `CuePlan.minimumSlackWithin`, `CuePlan.assignAtMinimumSlackWithin`, `CuePlan.Offset.required`](Systems.md#synchronize-ui-sound-and-effects) |
| Measure transient load in a playback log | [`Playback.peak`](Systems.md#measure-peak-load-during-playback) |
| Find the highest transition cost and a shortest input sequence | [`System.stepPeak`, `Presentation.explainLoad`](Systems.md#find-the-heaviest-reachable-transition) |

## Module index

[AI](#ai-modules) · [Core](#core-modules) · [Interaction](#interaction-modules) · [Logic](#logic-modules) · [Physics](#physics-modules) · [Presentation](#presentation-modules) · [Simulation](#simulation-modules) · [Space](#space-modules) · [Tactic](#tactic-modules) · [Time](#time-modules) · [Verification](#verification-modules)

### AI modules

| Module | Features |
|---|---|
| [Planning](../Gamelib/AI/Planning.lean) | Behavior trees, utility scores, shadowed branches and unit-cost plans |
| [Routine](../Gamelib/AI/Routine.lean) | Typed behavior memory, interruption, world replay and rejected action search |

### Core modules

| Module | Features |
|---|---|
| [BudgetIndex](../Gamelib/Core/BudgetIndex.lean) | Lowest price under an inclusive usage limit with stable ties |
| [Charge](../Gamelib/Core/Charge.lean) | Nondecreasing costs with setup fees, blocks and marginal price tiers |
| [Checked](../Gamelib/Core/Checked.lean) | Validated values, scoped references and capacity bounds |
| [Circular](../Gamelib/Core/Circular.lean) | Periodic scalar coordinates, normalization and shortest signed displacements |
| [CompletionCost](../Gamelib/Core/CompletionCost.lean) | Independent reward schedules, completion costs and minimum budgets |
| [ConditionalModifier](../Gamelib/Core/ConditionalModifier.lean) | Stat-dependent choices, transition tests and minimum reachable targets |
| [Deck](../Gamelib/Core/Deck.lean) | Uniform match counts, ordered draws, ticket recovery and invalid logs |
| [FirstHit](../Gamelib/Core/FirstHit.lean) | First success, deadlines, guarantees, minimum budgets and actual spending in weighted trials |
| [Foundation](../Gamelib/Core/Foundation.lean) | Distinct `Key` and `Quantity` types, closed intervals, properties, requirements and executable checks |
| [Frontier](../Gamelib/Core/Frontier.lean) | Indexed selection of incomparable pairs with input order and tie guarantees |
| [Grouping](../Gamelib/Core/Grouping.lean) | Stable key grouping and first conflicting values for a shared key |
| [History](../Gamelib/Core/History.lean) | First-value retention, recovery candidates, sequence numbers, threshold crossings, percentiles and the first unequal trace events |
| [Linear](../Gamelib/Core/Linear.lean) | Rational linear systems with one or more right-hand sides and residual checks |
| [Modifier](../Gamelib/Core/Modifier.lean) | Ordered stat changes, state-dependent choices, shared budgets and attainable extremes |
| [ModifierFrontier](../Gamelib/Core/ModifierFrontier.lean) | Shared choice traces, secondary stats and Pareto frontiers |
| [Pareto](../Gamelib/Core/Pareto.lean) | Incomparable choices, tie handling and coverage under a preorder |
| [Probability](../Gamelib/Core/Probability.lean) | Conditional distributions, variance, independent draws, weighted composition and repeated transitions |
| [Resources](../Gamelib/Core/Resources.lean) | Resource spending, balance conservation, minimum reserves and distributions with integer weights |
| [Scale](../Gamelib/Core/Scale.lean) | Rates with units, ramps, geometric growth, rounding, clamping, expected values and probabilities |
| [Structure](../Gamelib/Core/Structure.lean) | Composition of entities, components and relations |
| [Threshold](../Gamelib/Core/Threshold.lean) | Least and greatest passing inputs, witnesses and changes across constant intervals |
| [Tickets](../Gamelib/Core/Tickets.lean) | Look up recorded tickets, locate ranked matches and prove event reachability |

### Interaction modules

| Module | Features |
|---|---|
| [Access](../Gamelib/Interaction/Access.lean) | Input routing, action-specific hit regions, game responses and shortest failing replays, focus navigation and accessible names |
| [Analog](../Gamelib/Interaction/Analog.lean) | Axis calibration, dead zones, hysteresis and button changes from device samples |
| [Basic](../Gamelib/Interaction/Basic.lean) | State-dependent controllers, feedback memory, accepted inputs and timing checks |
| [Buffer](../Gamelib/Interaction/Buffer.lean) | Bounded action queues, inclusive deadlines, cancellation and replay of executed actions |
| [BufferTuning](../Gamelib/Interaction/BufferTuning.lean) | Lifetime and capacity ranges, nearest settings and conflicting recordings |
| [Consumption](../Gamelib/Interaction/Consumption.lean) | Fresh presses, exclusive input ownership and partial rest judgments |
| [Contrast](../Gamelib/Interaction/Contrast.lean) | Luminance ranges, minimum ink opacity, fades, panels and visible widget diagnostics |
| [DoubleTap](../Gamelib/Interaction/DoubleTap.lean) | Pair short releases by key, defer singles and preserve hold events |
| [DoubleTapTracks](../Gamelib/Interaction/DoubleTapTracks.lean) | Multi-key recordings, per-key forecasts and event order across keys |
| [DoubleTapTuning](../Gamelib/Interaction/DoubleTapTuning.lean) | Closest per-key tap timing and conflicting trial pairs |
| [EditPreview](../Gamelib/Interaction/EditPreview.lean) | Timed draft previews, rollback, dialog IDs and save confirmation |
| [EditSession](../Gamelib/Interaction/EditSession.lean) | Tabbed drafts, discard confirmation, pending writes, save acknowledgements and first-error diagnostics |
| [Focus](../Gamelib/Interaction/Focus.lean) | Controller replay, modal focus scopes, required keys and focus restoration |
| [FocusScroll](../Gamelib/Interaction/FocusScroll.lean) | Shortest focus replays that expose scroll failures and their causes |
| [HeldReplay](../Gamelib/Interaction/HeldReplay.lean) | Fresh presses, rest exclusions and complete replay proofs for held inputs |
| [Hold](../Gamelib/Interaction/Hold.lean) | Timed taps, holds, repeat schedules and cancellation across simultaneous keys |
| [HoldTuning](../Gamelib/Interaction/HoldTuning.lean) | Per-key timing ranges, shared repeating rules and conflicting press requirements |
| [Interface](../Gamelib/Interaction/Interface.lean) | Widget visibility, focus, overlapping hit areas and minimum sizes |
| [Keymap](../Gamelib/Interaction/Keymap.lean) | Rebinding, replay conversion and shortest paths to missing actions |
| [Labels](../Gamelib/Interaction/Labels.lean) | Localized control names, rendering failures and shortest paths to ambiguous labels |
| [Layout](../Gamelib/Interaction/Layout.lean) | Safe areas, aligned frames, minimum viewport sizes and spacing for rows and columns |
| [LightLayer](../Gamelib/Interaction/LightLayer.lean) | Linear-light compositing and threshold crossings for fading layers |
| [Pagination](../Gamelib/Interaction/Pagination.lean) | Page capacity, cyclic navigation, preferred slots, stable ID lookup and list partition proofs |
| [Palette](../Gamelib/Interaction/Palette.lean) | Shared color roles, per-pair contrast audits and minimum edit count or cost |
| [Pointer](../Gamelib/Interaction/Pointer.lean) | Viewport scans, shared hit areas across layouts, replay preservation and shortest paths to failed action probes |
| [PointerArea](../Gamelib/Interaction/PointerArea.lean) | Fixed hit rectangles, failing coordinates and shortest pointer replays |
| [Policy](../Gamelib/Interaction/Policy.lean) | Online key selection, shortest replay gaps and cumulative effort budgets |
| [Rebinding](../Gamelib/Interaction/Rebinding.lean) | Shared controls, conflicts, missing actions, weighted key changes and minimum distinct key cost |
| [Remap](../Gamelib/Interaction/Remap.lean) | Replay conversion with state-dependent bindings and transition costs |
| [Rhythm](../Gamelib/Interaction/Rhythm.lean) | Tempo changes, fractional BPM, signed beat origins and mixed cue charts |
| [Scroll](../Gamelib/Interaction/Scroll.lean) | Minimum scroll distances, viewport clipping and pointer coordinates |
| [ScrollClear](../Gamelib/Interaction/ScrollClear.lean) | Minimum scroll distance for multiple targets and fixed overlays |
| [ScrollMotion](../Gamelib/Interaction/ScrollMotion.lean) | Bounded scroll paths, earliest arrival and minimum speed for a focus deadline |
| [ScrollReplay](../Gamelib/Interaction/ScrollReplay.lean) | Interrupted focus motion, first failed input and shortest deadline misses |
| [ScrollTuning](../Gamelib/Interaction/ScrollTuning.lean) | Least common speed across recordings with interrupted focus changes |
| [SRGB](../Gamelib/Interaction/SRGB.lean) | Byte decoding, rational luminance bounds and contrast verdicts |
| [Stick](../Gamelib/Interaction/Stick.lean) | Radial calibration and exclusive direction selection for two-axis controls |
| [StickTuning](../Gamelib/Interaction/StickTuning.lean) | Exact direction margins, nearest valid settings and conflicting transitions |
| [TapPlan](../Gamelib/Interaction/TapPlan.lean) | All tap planning modules |
| [TapPlan.Basic](../Gamelib/Interaction/TapPlan/Basic.lean) | Timing parameters, trace construction and feasibility conditions |
| [TapPlan.Held](../Gamelib/Interaction/TapPlan/Held.lean) | Hold and recovery planning, maximum minimum hold |
| [TapPlan.Instant](../Gamelib/Interaction/TapPlan/Instant.lean) | Earliest available taps and failing row indices |
| [TapPlan.Spaced](../Gamelib/Interaction/TapPlan/Spaced.lean) | Per-key separation and maximum feasible gap |
| [TapReplay](../Gamelib/Interaction/TapReplay.lean) | Replay proofs for planned taps, closed rests and press consumption |
| [TextFade](../Gamelib/Interaction/TextFade.lean) | Readable intervals, missed ticks and panel diagnostics for scheduled text |
| [TimingAudit](../Gamelib/Interaction/TimingAudit.lean) | Per-key hold, release and press spacing checks for recordings |

### Logic modules

| Module | Features |
|---|---|
| [Bands](../Gamelib/Logic/Bands.lean) | Natural-number ranges, cached nearest settings by key, conflicting pairs and exact decision table coverage |
| [Basic](../Gamelib/Logic/Basic.lean) | Property rules, source and target counts, and checks on every linked node |
| [Contract](../Gamelib/Logic/Contract.lean) | Checks on states before and after a transition, event checks and first-failure reports |
| [Decision](../Gamelib/Logic/Decision.lean) | Ordered decision tables with checks for gaps, overlaps and unused rows |
| [Leaderboard](../Gamelib/Logic/Leaderboard.lean) | Per-player minima or maxima, competition ranks, inclusive rank ranges, batch updates, personal lookup and pages around tied players |
| [Ranking](../Gamelib/Logic/Ranking.lean) | Comparators with ordered tie breakers |
| [RankRewards](../Gamelib/Logic/RankRewards.lean) | Personal rewards, grant lists and indexed reward budgets for rank bands with ties and overlapping bonuses |
| [Specification](../Gamelib/Logic/Specification.lean) | Composable specifications, reachability goals, invariants and sampled or exhaustive histories |
| [Unlock](../Gamelib/Logic/Unlock.lean) | Permanent prerequisites, blocked producers and unreachable facts |

### Physics modules

| Module | Features |
|---|---|
| [Capsule](../Gamelib/Physics/Capsule.lean) | Closest-axis direction and continuous contact for translating 3D capsules |
| [Contact](../Gamelib/Physics/Contact.lean) | 2D box normals, overlap depth and axial separation |
| [Drag](../Gamelib/Physics/Drag.lean) | Rational bounds and tolerance checks for exponential damping |
| [Flight](../Gamelib/Physics/Flight.lean) | Solid obstacles along a jump path and clearance before touchdown |
| [Friction](../Gamelib/Physics/Friction.lean) | Tangential impulses, moving surfaces and simultaneous face limits |
| [Impact](../Gamelib/Physics/Impact.lean) | Frictionless response against a translating box and separation after impact |
| [JointImpact](../Gamelib/Physics/JointImpact.lean) | Joint velocity bounds for simultaneous contacts and incompatible constraints |
| [Jump](../Gamelib/Physics/Jump.lean) | Discrete jump height, ceiling clearance and landing speeds |
| [Landing](../Gamelib/Physics/Landing.lean) | Horizontal steering, end-of-tick and interpolated landings |
| [Motion](../Gamelib/Physics/Motion.lean) | Box overlap on integer coordinates and axis-aligned movement between waypoints |
| [MovingPlatform](../Gamelib/Physics/MovingPlatform.lean) | Relative crossings and first touchdown on translating spans |
| [Ride](../Gamelib/Physics/Ride.lean) | Exact contact coordinates, carried positions and walking limits |
| [RideCollision](../Gamelib/Physics/RideCollision.lean) | Solid overlap from fractional touchdown through the edge or deadline |
| [Sweep](../Gamelib/Physics/Sweep.lean) | Quarter turns, continuous box overlap, indexed queries and reachable positions |
| [TickMotion](../Gamelib/Physics/TickMotion.lean) | Bounded collision sequences, exact remaining time and resumable motion |
| [Trajectory](../Gamelib/Physics/Trajectory.lean) | First overlap between moving boxes, including ties and changes of direction |

### Presentation modules

| Module | Features |
|---|---|
| [Animation](../Gamelib/Presentation/Animation.lean) | Validated keyframes, interpolation, looping, masked offsets and overrides |
| [Assembly](../Gamelib/Presentation/Assembly.lean) | Part paths, checked mounts, attachment rules, duplicate IDs, missing parts and cycles |
| [Attribution](../Gamelib/Presentation/Attribution.lean) | Exclusive cue counts and relative timing across overlapping response windows |
| [Attribution.Adjustment](../Gamelib/Presentation/Attribution/Adjustment.lean) | Early and late changes required by a fixed assignment |
| [Attribution.Basic](../Gamelib/Presentation/Attribution/Basic.lean) | Exclusive assignment, count checks and synchronization |
| [Attribution.Cost](../Gamelib/Presentation/Attribution/Cost.lean) | Minimum total changes and directional prices with optional endpoint limits |
| [Attribution.Diagnosis](../Gamelib/Presentation/Attribution/Diagnosis.lean) | Conflicting timing constraints, witness assignments and local repairs |
| [Attribution.Offsets](../Gamelib/Presentation/Attribution/Offsets.lean) | Group and channel timing bounds generated from cue rules |
| [Attribution.Slack](../Gamelib/Presentation/Attribution/Slack.lean) | Minimum worst-case timing changes under early and late limits |
| [CaptionDucking](../Gamelib/Presentation/CaptionDucking.lean) | First missing caption per voice across fades, interruptions and ducking intervals |
| [CaptionFade](../Gamelib/Presentation/CaptionFade.lean) | Readable ticks, fade shortfalls and scheduling with uncut ramps |
| [CaptionGain](../Gamelib/Presentation/CaptionGain.lean) | Playback minimums, caption coverage, lead and linger after per-voice volume and fades |
| [CaptionLocale](../Gamelib/Presentation/CaptionLocale.lean) | Translation with per-occurrence substitutions and preserved timing |
| [CaptionPanel](../Gamelib/Presentation/CaptionPanel.lean) | Minimum panel width, line breaks, overlapping rows and per-caption reading time |
| [Captions](../Gamelib/Presentation/Captions.lean) | Caption timing against audible intervals with lead and linger allowances |
| [CaptionSchedule](../Gamelib/Presentation/CaptionSchedule.lean) | Joint timing, reading time and panel line limits |
| [CaptionSync](../Gamelib/Presentation/CaptionSync.lean) | Translation errors by occurrence and minimum width for a common schedule with optional fades |
| [CaptionTiming](../Gamelib/Presentation/CaptionTiming.lean) | Reading windows, minimum deficits and automatic timing from playback |
| [ContentRepair](../Gamelib/Presentation/ContentRepair.lean) | Select replacements that pass every mount rule for each shared ID |
| [Feedback](../Gamelib/Presentation/Feedback.lean) | Asset channels, closed cue recordings, counts and delays, audio loops, animation pulses and display budgets |
| [Hierarchy](../Gamelib/Presentation/Hierarchy.lean) | All hierarchy and asset selection submodules |
| [Hierarchy.Basic](../Gamelib/Presentation/Hierarchy/Basic.lean) | Instance assembly, catalog feasibility and audits |
| [Hierarchy.Diagnosis](../Gamelib/Presentation/Hierarchy/Diagnosis.lean) | Diagnose conflicts and minimize penalties across labeled groups, counts and budgets |
| [Hierarchy.Groups](../Gamelib/Presentation/Hierarchy/Groups.lean) | Screen relative mount rules and minimize tree cost under group constraints |
| [Hierarchy.Optimization](../Gamelib/Presentation/Hierarchy/Optimization.lean) | Minimum cost across layouts under count and resource limits |
| [Hierarchy.Paths](../Gamelib/Presentation/Hierarchy/Paths.lean) | Missing parents, path completion and optional branches under limits |
| [Hierarchy.Rebuild](../Gamelib/Presentation/Hierarchy/Rebuild.lean) | Minimum cost of changing an existing assembly |
| [Hierarchy.Repair](../Gamelib/Presentation/Hierarchy/Repair.lean) | Minimize preference penalties across layouts before pricing edits or other costs |
| [Lifecycle](../Gamelib/Presentation/Lifecycle.lean) | Playback, catalog checks, transition contracts and mounted appearance |
| [Localization](../Gamelib/Presentation/Localization.lean) | Translation coverage, slot counts and bounds on formatted text |
| [Markers](../Gamelib/Presentation/Markers.lean) | Local clip events, crossfade selection, stable playback order and adjacent update windows |
| [Merge](../Gamelib/Presentation/Merge.lean) | Three-way assembly merge, conflicting fields and final mount checks |
| [Placement](../Gamelib/Presentation/Placement.lean) | World poses and joint diagnostics along assembly paths |
| [Playback](../Gamelib/Presentation/Playback.lean) | Track changes, playback log audits and peak snapshots |
| [RemoteView](../Gamelib/Presentation/RemoteView.lean) | Loading generations, live and cached results, offline fallback and duplicate callbacks |
| [Representation](../Gamelib/Presentation/Representation.lean) | Assets, colors, visuals, audio, animation, cameras and layout |
| [Revision](../Gamelib/Presentation/Revision.lean) | Batch content edits, reversible part and mount changes, shared asset conflicts and final checks |
| [Selection](../Gamelib/Presentation/Selection.lean) | All asset selection submodules |
| [Selection.Basic](../Gamelib/Presentation/Selection/Basic.lean) | Catalog eligibility, directed slot rules, viable IDs and direct attachments |
| [Selection.Budgets](../Gamelib/Presentation/Selection/Budgets.lean) | Cost objectives, hard limits, flexible budget increases and per-unit count penalties |
| [Selection.Counts](../Gamelib/Presentation/Selection/Counts.lean) | Whole-assembly checks, required counts and conflicting quotas |
| [Selection.Preferences](../Gamelib/Presentation/Selection/Preferences.lean) | Slot preferences, named requests and minimum penalties for missed rules or quotas |
| [Sequence](../Gamelib/Presentation/Sequence.lean) | Expansion and ordering of cues with relative timing |
| [Template](../Gamelib/Presentation/Template.lean) | Channel-specific references, inherited edits and parameter sampling |
| [Wrapping](../Gamelib/Presentation/Wrapping.lean) | Minimum line counts, token preservation and shared box widths |

### Simulation modules

| Module | Features |
|---|---|
| [AttemptEfficiency](../Gamelib/Simulation/AttemptEfficiency.lean) | Optimal success with minimum mean spending |
| [AttemptMenu](../Gamelib/Simulation/AttemptMenu.lean) | Optimal draws after each result and least budget across policies |
| [AttemptPlan](../Gamelib/Simulation/AttemptPlan.lean) | State-dependent draws, budget-dependent choices, spending and completion costs |
| [Bulletin](../Gamelib/Simulation/Bulletin.lean) | Ordered notices for public state changes and view reconstruction |
| [Claims](../Gamelib/Simulation/Claims.lean) | Eligibility, atomic reward bundles, blocked inventory grants, retries and payment receipts |
| [Dialogue](../Gamelib/Simulation/Dialogue.lean) | Typed speakers, message keys, guarded replies, effects and endings |
| [Dynamics](../Gamelib/Simulation/Dynamics.lean) | State transitions, replay, system composition, projections, event summaries, trace audits, final transition inspection and reachability |
| [Equilibrium](../Gamelib/Simulation/Equilibrium.lean) | Best-response vertices for finite two-player games and payoff checks at equilibrium |
| [Exchange](../Gamelib/Simulation/Exchange.lean) | Sequential exchanges, missing ingredients, minimum opening stock and participant submission checks |
| [Milestone](../Gamelib/Simulation/Milestone.lean) | First rewards, re-entry and loss of access at action boundaries |
| [Outbox](../Gamelib/Simulation/Outbox.lean) | FIFO requests, duplicate keys, timeouts and acknowledgements for saved jobs |
| [Policy](../Gamelib/Simulation/Policy.lean) | Finite-horizon optimization, clear rates and balance histories |
| [Reaction](../Gamelib/Simulation/Reaction.lean) | Ordered event delivery, exclusive writes and bounded cascades |
| [ReceiptBook](../Gamelib/Simulation/ReceiptBook.lean) | First accepted results by key, ordered replies, retry handling and merge conflicts |
| [Season](../Gamelib/Simulation/Season.lean) | Play and receipt windows, first valid submissions, grace periods, incremental processing and settlement |
| [Session](../Gamelib/Simulation/Session.lean) | Packet order invariance, rejected turns, replay and checkpoint recovery |
| [SlotBag](../Gamelib/Simulation/SlotBag.lean) | Named slots, per-slot limits, moves, swaps and item conservation across replay |
| [SlotCraft](../Gamelib/Simulation/SlotCraft.lean) | Exact search for legal layouts after crafting, with protected cells and failure diagnostics |
| [StackBag](../Gamelib/Simulation/StackBag.lean) | Slot allocation, per-kind stack limits and capacity after crafting |
| [Standing](../Gamelib/Simulation/Standing.lean) | Relationship axes, per-scene limits, cause history and change reports |
| [StandingIndex](../Gamelib/Simulation/StandingIndex.lean) | Indexed relationship updates, save validation and replay equivalence |
| [StockAttempt](../Gamelib/Simulation/StockAttempt.lean) | Success probabilities, minimum opening stock and grants with fixed refunds, final balances and ticket replay with outcome-specific payouts |
| [Strategy](../Gamelib/Simulation/Strategy.lean) | Nash checks, pure equilibria, interior mixtures and private observations |
| [Workflow](../Gamelib/Simulation/Workflow.lean) | Route selection, retry limits and atomic batches of effects |

### Space modules

| Module | Features |
|---|---|
| [Basic](../Gamelib/Space/Basic.lean) | Rectangle subtraction, grid points, region selection and alignment |
| [CameraRoute](../Gamelib/Space/CameraRoute.lean) | Selected shots, full grids and shortest camera paths with pan, zoom and visibility constraints |
| [Clearance](../Gamelib/Space/Clearance.lean) | Search for a rectangle that avoids blockers or passes a point test |
| [Framing](../Gamelib/Space/Framing.lean) | Fixed-size camera placement, projection and conflicting screen windows |
| [Interpolation](../Gamelib/Space/Interpolation.lean) | Exact overlap intervals for moving and resizing screen rectangles |
| [Navigation](../Gamelib/Space/Navigation.lean) | Depth-limited pathfinding, stimuli, memory, unlock conditions and transition tables |
| [Occlusion](../Gamelib/Space/Occlusion.lean) | Nearest camera origins that keep required subjects clear of screen overlays |
| [Passage](../Gamelib/Space/Passage.lean) | Shortest routes for rectangular footprints with clearance checks along each move |
| [PhasePlan](../Gamelib/Space/PhasePlan.lean) | Grid routes with waiting, periodic layouts and player-triggered changes |
| [Rigid](../Gamelib/Space/Rigid.lean) | Rigid transforms, socket alignment, relative poses and distance preservation |
| [Rotation](../Gamelib/Space/Rotation.lean) | Rational quaternion rotations, composition, inversion and sign-aligned interpolation |
| [Space3](../Gamelib/Space/Space3.lean) | 3D boxes, intersections, contact, penetration and attachment points |
| [Traffic](../Gamelib/Space/Traffic.lean) | Linear obstacle motion, collision times and shortest safe routes |
| [Zoom](../Gamelib/Space/Zoom.lean) | Rational scales, HUD clearance and minimum camera movement across zoom changes |

### Tactic modules

| Module | Features |
|---|---|
| [Tactic](../Gamelib/Tactic.lean), [Attr](../Gamelib/Tactic/Attr.lean) | Named simplification rules for `simp only [game_simps]` |

### Time modules

| Module | Features |
|---|---|
| [Acquisition](../Gamelib/Time/Acquisition.lean) | Loads, releases, initial resources and rolling load budgets |
| [Admission](../Gamelib/Time/Admission.lean) | Maximum number of complete windows in a shared pool, with deadline guarantees |
| [Agenda](../Gamelib/Time/Agenda.lean) | Frozen appointments, directed travel times, priority choices and conflict reports |
| [AgendaPlan](../Gamelib/Time/AgendaPlan.lean) | Mandatory and optional appointments, global cost minimization and minimal conflicts |
| [Allocation](../Gamelib/Time/Allocation.lean) | Optimal task selection and reusable cost and value tradeoffs |
| [BookingIndex](../Gamelib/Time/BookingIndex.lean) | Repeated point queries in booking order and distinct endpoints per pool |
| [BoundedRate](../Gamelib/Time/BoundedRate.lean) | Bounded resource levels under signed rates and resumable updates |
| [Cadence](../Gamelib/Time/Cadence.lean) | Exact delay and period ranges for indexed event deadlines |
| [Capacity](../Gamelib/Time/Capacity.lean) | Load profiles, signed rate totals, peak demand, overload windows and priority admission per resource pool |
| [Channels](../Gamelib/Time/Channels.lean) | Minimum channel assignments for all fixed bookings in a pool |
| [Clock](../Gamelib/Time/Clock.lean) | Independent cursors, pause and resume, loop phase and fades |
| [Coverage](../Gamelib/Time/Coverage.lean) | First uncovered tick across a list of half-open windows |
| [CycleIntersection](../Gamelib/Time/CycleIntersection.lean) | First simultaneous start and recurrence of multiple cycles |
| [Ducking](../Gamelib/Time/Ducking.lean) | Peak attenuation across playback requests and the first tick outside a required range |
| [Fade](../Gamelib/Time/Fade.lean) | Linear gain ramps, matched crossfades and surviving voice levels |
| [GainMix](../Gamelib/Time/GainMix.lean) | Peak combined gain, first budget violation and master volume and slider settings with fixed voices |
| [ParallelRecharge](../Gamelib/Time/ParallelRecharge.lean) | Independent recharge timers, earliest reuse and peak outstanding uses |
| [PausePlan](../Gamelib/Time/PausePlan.lean) | Shared pause windows and indexed lookups for elapsed playback and marker deadlines |
| [Playback](../Gamelib/Time/Playback.lean) | Maximum-value schedules for fixed windows on one resource |
| [PlaybackRate](../Gamelib/Time/PlaybackRate.lean) | Fixed and changing playback speeds, fractional progress and event windows |
| [Preparation](../Gamelib/Time/Preparation.lean) | Shared memory limits during preparation, waiting and playback |
| [Pulse](../Gamelib/Time/Pulse.lean) | First common active tick and simultaneous counts for recurring half-open windows |
| [RateTarget](../Gamelib/Time/RateTarget.lean) | First state matches, inclusive deadlines and cumulative targets under signed rates |
| [Recharge](../Gamelib/Time/Recharge.lean) | Serial recharge, exact wait times, rejected requests and minimum capacity |
| [RechargePeriod](../Gamelib/Time/RechargePeriod.lean) | Exact range of feasible serial and parallel periods for a fixed capacity |
| [RechargeRegions](../Gamelib/Time/RechargeRegions.lean) | Joint feasibility and least-cost changes to period and capacity |
| [RechargeTuning](../Gamelib/Time/RechargeTuning.lean) | Shared periods and capacities for required successes, rejections and first failures |
| [Routing](../Gamelib/Time/Routing.lean) | Eligible channels, fixed pins, conflicts and minimum-cost routing |
| [Runs](../Gamelib/Time/Runs.lean) | Continuous coverage, onset ticks and rolling counts across layers |
| [Schedule](../Gamelib/Time/Schedule.lean) | Half-open windows, periods, scheduling conflicts, rolling quotas, cooldowns and continuous durations |
| [Segments](../Gamelib/Time/Segments.lean) | Local booking windows, exit rules and global indices across segments |
| [Spacetime](../Gamelib/Time/Spacetime.lean) | Timestamped events, filtered chronological merges and coordinate transforms |
| [TimedModifier](../Gamelib/Time/TimedModifier.lean) | Overlapping effects, admission logs, replacement, stack limits and first stat violations |
| [TrackBookings](../Gamelib/Time/TrackBookings.lean) | Clip recurring playback to a window and count simultaneous occurrences per bus |
| [TrackPeak](../Gamelib/Time/TrackPeak.lean) | Peak channel demand and first overload for tracks with shared or independent periods |
| [TimeTrial](../Gamelib/Time/TimeTrial.lean) | Ordered gates, lap splits, frozen finish times and personal records |
| [Tracks](../Gamelib/Time/Tracks.lean) | Shared periods, independent first ticks, track conflicts and timed events in a window |
| [Transition](../Gamelib/Time/Transition.lean) | Scene cuts across rolling budgets, cue windows, recurring beats and bounded delays |
| [TrialClock](../Gamelib/Time/TrialClock.lean) | Wall timestamps, overlapping pauses, rewind detection, finish times and snapshot checks against replay |
| [VoicePlan](../Gamelib/Time/VoicePlan.lean) | Mandatory playback and weighted priority selection across scenes |
| [VoiceStealing](../Gamelib/Time/VoiceStealing.lean) | Sequential arrivals, protected voices, oldest-first replacement within a priority and playback snapshots |
| [Voices](../Gamelib/Time/Voices.lean) | Priority admission, interruption, playback durations and snapshots on a shared bus |
| [WeightedAdmission](../Gamelib/Time/WeightedAdmission.lean) | Maximum total booking score under a fixed channel limit |

### Verification modules

| Module | Features |
|---|---|
| [Activation](../Gamelib/Verification/Activation.lean) | Shortest key sequences for game actions and device coverage across screens |
| [Allocation](../Gamelib/Verification/Allocation.lean) | Enumeration of conflict-free assignments and backward rank calculation from a goal |
| [Ambiguity](../Gamelib/Verification/Ambiguity.lean) | Shortest indistinguishable input lists and uniqueness of successful recordings |
| [Assignment](../Gamelib/Verification/Assignment.lean) | All assignment submodules |
| [Assignment.Basic](../Gamelib/Verification/Assignment/Basic.lean) | Pairwise compatibility, row selection and conflict isolation |
| [Assignment.Components](../Gamelib/Verification/Assignment/Components.lean) | Additive optimization across independent groups with a final compatibility check |
| [Assignment.Constraints](../Gamelib/Verification/Assignment/Constraints.lean) | Forced choices, distinct solutions, named restrictions and diagnosis |
| [Assignment.Impact](../Gamelib/Verification/Assignment/Impact.lean) | Baseline and constrained costs, requests forcing a price increase and conflicts |
| [Assignment.Limits](../Gamelib/Verification/Assignment/Limits.lean) | Budget conflicts and least-cost increases to flexible limits |
| [Assignment.Optimization](../Gamelib/Verification/Assignment/Optimization.lean) | Final predicates, count rules, cost objectives and hard limits |
| [Assignment.Path](../Gamelib/Verification/Assignment/Path.lean) | Minimum-cost paths through rows with forbidden transitions |
| [Assignment.Shared](../Gamelib/Verification/Assignment/Shared.lean) | Shared resource costs, distinct key limits and keys forced by candidate rows |
| [Balance](../Gamelib/Verification/Balance.lean) | Repeatable gains, startup costs, growth limits and payoff comparisons |
| [Branch](../Gamelib/Verification/Branch.lean) | Peak transition scores, shortest paths and priority checks for reachable decision rows |
| [CostRoute](../Gamelib/Verification/CostRoute.lean) | Dijkstra search, replay costs and checked lower bounds |
| [Cover](../Gamelib/Verification/Cover.lean) | Exact cell coverage, rotated footprints and exhaustive placement search |
| [Cues](../Gamelib/Verification/Cues.lean) | Live cue windows, clock and recording consistency across inputs |
| [CueWindow](../Gamelib/Verification/CueWindow.lean) | Relative feedback deadlines, ID reuse and bounded window counts |
| [Dialogue](../Gamelib/Verification/Dialogue.lean) | Shortest paths to empty menus, ambiguous replies and missing inputs |
| [DialogueEndings](../Gamelib/Verification/DialogueEndings.lean) | Ending reachability, repeatable choices and shortest and longest conversations |
| [DialogueText](../Gamelib/Verification/DialogueText.lean) | Visible lines, reply labels and state-dependent text budgets |
| [Economy](../Gamelib/Verification/Economy.lean) | Funded setup paths, unbounded gains and attainable balance ceilings |
| [Flow](../Gamelib/Verification/Flow.lean) | First-match transitions, duplicate actions, undeclared states, unreachable states and paths to goals |
| [Generation](../Gamelib/Verification/Generation.lean) | Playable starting states, rejected outcomes and conditional diversity |
| [Inspection](../Gamelib/Verification/Inspection.lean) | Checks on image and mesh measurements |
| [Ledger](../Gamelib/Verification/Ledger.lean) | Ordered exchanges, unexplained item counts and replay balances |
| [LinearTime](../Gamelib/Verification/LinearTime.lean) | LTL counterexamples over finite models with optional fairness assumptions |
| [LoopRoute](../Gamelib/Verification/LoopRoute.lean) | Shortest repeatable input loops and longest consecutive runs of qualifying steps |
| [Markov](../Gamelib/Verification/Markov.lean) | Competing outcomes, first-hit probabilities by deadline, hitting times and stationary distributions |
| [Matching](../Gamelib/Verification/Matching.lean) | Count bounds, pair constraints, minimum-cost assignments and proofs of infeasibility |
| [Migration](../Gamelib/Verification/Migration.lean) | Save conversion, progress checks, continuation replay and chained upgrades |
| [Modal](../Gamelib/Verification/Modal.lean) | Focus paths, shortest nesting overflows and proofs of repeatable caller growth |
| [Model](../Gamelib/Verification/Model.lean) | CTL on finite graphs, LTL and fairness on repeating traces, inductive safety certificates |
| [Mounts](../Gamelib/Verification/Mounts.lean) | State-specific assembly rules and shortest failing mount transitions |
| [MountWaivers](../Gamelib/Verification/MountWaivers.lean) | Shared exceptions across listed or reachable states and transition reports |
| [Observation](../Gamelib/Verification/Observation.lean) | Shortest input failures, rejection diagnostics and differences in states or events |
| [Orbit](../Gamelib/Verification/Orbit.lean) | First repeat, stop reason and periodicity for deterministic transitions |
| [Production](../Gamelib/Verification/Production.lean) | Minimal grants, shortest crafting plans, production cycles and inventory bounds |
| [Progress](../Gamelib/Verification/Progress.lean) | Proofs of finite paths from reachable states to a goal |
| [Reachability](../Gamelib/Verification/Reachability.lean) | Shortest routes with fixed or state-dependent choices, maximum state values, depth certificates and unreachability proofs |
| [RecipeCost](../Gamelib/Verification/RecipeCost.lean) | Sequential recipe costs, inclusive budgets and global cost bounds |
| [Recovery](../Gamelib/Verification/Recovery.lean) | Closed traps, conditional recovery, minimum escape distances and recovery inputs |
| [Recurrence](../Gamelib/Verification/Recurrence.lean) | Rank certificates that exclude infinite counterexamples |
| [Relocation](../Gamelib/Verification/Relocation.lean) | Ordered subtree moves, grants, consumption, roster changes and item balances |
| [Repair](../Gamelib/Verification/Repair.lean) | Required requests, weighted preferences and a proof of minimum cost |
| [Replay](../Gamelib/Verification/Replay.lean) | Proofs that finite loop evaluation agrees with infinite runs at every time |
| [ReplayAudit](../Gamelib/Verification/ReplayAudit.lean) | Opening conditions, typed transition errors and shortest combined failures |
| [Residency](../Gamelib/Verification/Residency.lean) | Peak memory, cumulative usage, loading costs, transition conflicts and weighted preferences |
| [Response](../Gamelib/Verification/Response.lean) | Online controller synthesis, safe state sets and inconclusive searches |
| [Rig](../Gamelib/Verification/Rig.lean) | Skeleton, skin, animation clip and keyframe checks |
| [Save](../Gamelib/Verification/Save.lean) | Save restoration, encoding collisions and replay after conversion |
| [Search](../Gamelib/Verification/Search.lean) | Shared inputs, bounded counterexamples, state checks and contract failures |
| [SignalRoute](../Gamelib/Verification/SignalRoute.lean) | Shortest inputs matching an exact signal sequence and final state condition |
| [StateSet](../Gamelib/Verification/StateSet.lean) | State membership and minimum input counts for bounded and exhaustive searches |
| [Stream](../Gamelib/Verification/Stream.lean) | LTL semantics on infinite runs and consistent temporal annotations |
| [TableAudit](../Gamelib/Verification/TableAudit.lean) | Exact table comparison and evidence for the first rejected row or a missing key |
| [Temporal](../Gamelib/Verification/Temporal.lean) | Response deadlines and progress on every path |
| [Tradeoffs](../Gamelib/Verification/Tradeoffs.lean) | Pareto frontiers of replayable paths and optimal choices under changing budgets |
| [Witness](../Gamelib/Verification/Witness.lean) | Shortest paths, closed traps and infinite goal avoidance |

## API behavior and limits

`Core.Foundation` now defines `Interval` and the shared check operations `on`, `when` and `failures`. Existing imports of `Time.Spacetime` and `Verification.Search` still expose them.

### Units and identifiers

Use type parameters on `Key`, `Quantity` and `Rate` to distinguish values with different meanings. You can use unit types without defining `DecidableEq` or `Repr` for them. For the numeric type in `Quantity`, supply the instances your operations require.

```lean
import Gamelib.Core.Scale
open Gamelib

inductive Meter
inductive Second

def speed : Rate Meter Second := ⟨3/2⟩
def elapsed : Quantity Second Rat := ⟨3⟩
def distance : Quantity Meter Rat := speed.apply elapsed

#guard distance == ⟨9/2⟩
```

### Time, space and input

For consecutive turns, use adjacent windows such as `[0, 10)` and `[10, 20)`. At tick 10, only the second turn is active. Use `Interval` when both endpoints should count.

| API | Boundary behavior |
|---|---|
| `Interval.contains` | Includes both endpoints. |
| `Window.active` | Includes the start and excludes the end. |
| `Rect.contains` | Includes the left and top edges and excludes the right and bottom edges. |
| `Motion.overlaps` | Requires positive overlap area. Edge contact and boxes with zero half-width or half-height do not count. |
| `Walker.step` (`Gamelib.Motion`) | Keeps the previous direction if the position stays the same. Drops waypoints the walker has reached. |
| `Box3.touches` / `Box3.penetrates` | Surface contact suffices for `touches`. For `penetrates`, the boxes must overlap by a positive length on all three axes. |
| `Panel.exposed` | Requires a valid panel. Returns a visible enabled hit area of the requested size after accounting for overlays. |
| `Panel.binding` | A disabled widget blocks input to the widgets below it when it is the topmost visible widget at the input position. |

### Search and transitions

- `Network.distance` includes paths whose length equals the limit. A result of `none` rules out paths within that limit. For multiple destinations, `Network.unreachable` runs one breadth-first search and returns the destinations it missed in input order, including duplicates.
- `Transitions.network` includes every declared edge. If several rows match the same state and action, `Transitions.step` executes the first. Use `Transitions.effective` to follow the first matching row for each action. The theorem `mem_effective` connects each edge to a successful `step`. In `Transitions.audit`, undeclared nodes still participate in the search. A stranded node must be reachable from the start and have no path to any goal.
- If any operation in `Effect.batch` fails, the batch discards all changes and events. If the selected route's effect fails, `Workflow.dispatch` stops without trying the next route.

### Economy and timing

- Pass signed changes to `Budget.required` in settlement order. The opening balance and every intermediate balance must stay nonnegative. The model assumes no overdraft, interest or storage cap.
- `Growth.value` starts at index zero. After the opening list, the first value is the base, followed by the base times successive powers of the factor. `Ramp.sample` uses exact rational time and holds the endpoints outside the interpolation interval.
- Start `Retry.next` at attempt one. A failure below the limit repeats the stage. Success or exhaustion advances to the next stage at attempt one, or returns `none` at the end.
- `Quota.violations` reports zero-based starts of overlapping blocks of a fixed number of observations. Use `Quota.blocks` for disjoint blocks starting at index zero. A short trace has no complete block. `Timeline.debounce` sorts by time and keeps the first event per key. The next event qualifies at the exact cooldown boundary. Suppressed events leave the boundary unchanged.

### Feedback and presentation

For a closed recording, `CuePlan.issues` reports unfinished observation windows, invalid variants, count errors and unexpected outputs. See [presentation checks](Systems.md#check-a-complete-feedback-recording).

Use a distinct trigger ID for each occurrence. `CueRule.satisfied` counts events that match the trigger, channel, asset list and inclusive delay range. Check the full response window before interpreting a missing cue. Other events do not affect the count. Use `Catalog.issue` to catch missing IDs, duplicate IDs and unsupported channels.

`CueRule.conflicts` detects a minimum count above the cap of a rule covering the same trigger and channel, a superset of the variants and a containing delay range. The theorem `incompatible` proves that such a pair cannot share a satisfying trace. A negative result leaves other causes of inconsistency open.

Use one time unit for `Audio.loopFits` and supply an exclusive loop end. For a full clip, `Animation.fits` requires a first key at zero and strictly increasing times below the duration. `Animation.pulses` counts entries into a pose condition in frame order. For `textFits`, choose a measurement function that matches the budget. `String.length` counts Unicode code points.

### Asset checks

Use `LinkRule` to constrain the number of sources and targets and check every linked target. Use `Assembly.mount` to bind a path to a checked payload after validating the entire assembly. See [link checks](Assets.md#require-exactly-one-matching-accessory).

Read asset files in your project and pass measurements to `Inspection`. The results apply only to the values you supply.

- `Assembly.issues` reports the first cycle it finds. For `1 → 2 → 3 → 2`, the cycle is `[2, 3, 2]`.
- `ImageFacts.consistent` checks that the visible region fits inside the image and that the visible pixel count fits the region. The dominant color count must be at most the opaque pixel count, which must be at most the visible pixel count. `transparentMargin` and `color` reject inconsistent measurements. `dimensions` compares width and height alone.
- `RigFacts.skin` rejects invalid weights, empty skeletons, duplicate names, missing parents and cycles. You can list parents and children in either order.
- `RigFacts.motion` compares key times across tracks that change. Each list must contain at least two times in nondecreasing order. The final time must fall within the clip duration. Rounding to milliseconds can give two keys the same time.
