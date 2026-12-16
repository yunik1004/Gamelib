import VersoManual
import Gamelib

open Verso.Genre Manual InlineLean
open Gamelib

#doc (Manual) "Choose an API by task" =>
%%%
tag := "tasks"
%%%

Select a task to open the relevant guide section.
Hover over an API name to see its type and full namespace.

# Rules and verification
%%%
tag := "tasks-rules-and-verification"
%%%

:::table +header
*
  * Task
  * API
*
  * {ref "verification-button-availability"}[Check accepted and rejected inputs with different choices on each screen]
  * {name}`System.findInputIssueBy`, {name}`System.findInputIssueBy_sound`, {name}`System.diagnoseInputIssueBy`, {name}`System.diagnoseInputIssueBy_sound`
*
  * {ref "verification-button-availability"}[Check that enabled buttons match the actions the game accepts]
  * {name}`System.availabilityIssue`, {name}`System.availability_eq`, {name}`System.findInputIssue_clear_after`, {name}`System.findInputIssue_clear`
*
  * {ref "verification-inspect-the-first-stop-in-a-recording"}[Locate the first rejected input or failed transition]
  * {name}`ReplayAudit.inspect`, {name}`ReplayReport`
*
  * {ref "verification-find-a-specific-first-error-or-rejection"}[Reproduce a specific error or rejected input]
  * {name}`ReplayAudit.findStop`, {name}`StopFilter`
*
  * {ref "verification-index-snapshot-warnings"}[Compare large warning lists by asset ID]
  * {name}`IssueDelta.indexedBy`, {name}`ReplayAudit.indexedChangesBy`, {name}`ReplayAudit.indexedRegressionsBy`
*
  * {ref "verification-snapshot-regressions"}[Find when a warning appears, disappears or returns]
  * {name}`IssueDelta.between`, {name}`ReplayAudit.changes`, {name}`ReplayAudit.regressions`, {name}`ReplayAudit.changesBy`, {name}`ReplayAudit.regressionsBy`
*
  * {ref "verification-report-failures-after-the-first-error"}[Collect simultaneous and later errors in a replay]
  * {name}`ReplayAudit.collect`, {name}`ReplayAudit.ofLists`, {name}`ReplayAudit.filterEach`, {name Gamelib.ReplayAudit.timeline}`timeline`, {name Gamelib.ReplayAudit.filterMap}`filterMap`
*
  * {ref "verification-search-several-checks-in-one-pass"}[Check several opening and transition rules in one search]
  * {name}`ReplayAudit.combine`
*
  * {ref "verification-reproduce-an-exact-event-sequence"}[Reproduce a recorded sequence of signals]
  * {name}`System.signalRoute`
*
  * {ref "verification-reproduce-selected-events-or-complete-steps"}[Select an event channel or reconstruct inputs from observed steps]
  * {name}`System.mapSignals`, {name}`Observation.capture`, {name}`Observation.reproduce`
*
  * {ref "verification-check-whether-a-recording-identifies-the-inputs"}[Check whether a recording identifies one input list or find an alternative route]
  * {name}`Observation.classifyRecording`, {name}`System.otherRoute`
*
  * {ref "verification-find-the-shortest-ambiguous-recording"}[Test a recording format for ambiguous input histories]
  * {name}`Observation.findAmbiguity`
*
  * {ref "verification-check-whether-one-guess-becomes-too-likely"}[Detect a guess that becomes too likely after a clue]
  * {name}`Disclosure.posterior`, {name}`Disclosure.firstRisk?`, {name}`Disclosure.firstExposure?`
*
  * {ref "verification-rule-out-a-short-question-budget"}[Rule out insufficient question and spending budgets]
  * {name}`Inquiry.depthBound`, {name}`Inquiry.budgetBound`
*
  * {ref "verification-minimize-the-cost-of-clues"}[Minimize the cost of clues or cap questions and spending together]
  * {name}`Inquiry.minimumCost?`, {name}`Inquiry.solveWith`, {name}`Inquiry.runWith`
*
  * {ref "verification-find-the-fewest-questions-needed-to-solve-a-mystery"}[Find scenarios that no question can distinguish]
  * {name}`Inquiry.ambiguity?`
*
  * {ref "verification-find-the-fewest-questions-needed-to-solve-a-mystery"}[Minimize the worst-case question count in a mystery]
  * {name}`Inquiry.minimum?`, {name}`Inquiry.solve`, {name}`Inquiry.run`
*
  * {ref "verification-check-whether-clues-identify-a-guest"}[Check how many secrets remain possible after each clue]
  * {name}`Disclosure.possible`, {name}`Disclosure.firstBelow?`
*
  * {ref "verification-detect-an-early-reveal"}[Detect a premature reveal in text, art or sound]
  * {name}`Disclosure.firstLeak?`, {name}`Disclosure.Safe`
*
  * {ref "verification-diagnose-a-recording-that-fails-to-replay"}[Find the longest reproducible prefix and distinguish an unreachable final state]
  * {name}`System.signalPrefix`, {name}`System.diagnoseSignals`
*
  * {ref "verification-compose-design-requirements"}[Check requirements on an object]
  * {name}`Requirement`, {name}`Specification.Valid`
*
  * {ref "assets-require-exactly-one-matching-accessory"}[Check properties of related objects]
  * {name}`Graph`, {name}`Rule.needs`, {name}`violations`
*
  * {ref "verification-1-find-overlapping-rules"}[Find inputs that match multiple rows]
  * {name}`Decision.labels`, {name}`Decision.audit`
*
  * {ref "verification-find-a-playable-route-to-a-choice"}[Find a path that selects a row or explain why it never wins]
  * {name}`Decision.branch`, {name}`Decision.blocker`, {name}`System.findTransition`
*
  * {ref "recharge-size-a-pool-of-rechargeable-uses"}[Size a pool of rechargeable uses]
  * {name}`Recharge.State.run`, {name}`Recharge.minimumCapacity`
*
  * {ref "recharge-signal-parallel-charge-returns"}[Signal simultaneous charge returns]
  * {name Gamelib.System.Clock.parallelRecharge}`Clock.parallelRecharge`, {name Gamelib.System.Clock.Cues.parallelRestored}`Clock.Cues.parallelRestored`
*
  * {ref "recharge-recharge-spent-uses-independently"}[Recharge spent uses independently]
  * {name}`Recharge.parallelFull`, {name}`Recharge.Parallel.minimumCapacity`
*
  * {ref "recharge-compare-recharge-policies"}[Compare recharge policies]
  * {name}`Recharge.parallel_of_serial`, {name}`Recharge.parallel_minimum_le_serial`, {name}`Recharge.parallel_wait_le_serial`
*
  * {ref "recharge-find-the-longest-recharge-period"}[Find the longest recharge period]
  * {name}`Recharge.Mode.periodLimit`, {name}`Recharge.PeriodLimit.allows`
*
  * {ref "recharge-tune-one-period-against-several-play-patterns"}[Tune one period against several play patterns]
  * {name}`Recharge.tune`, {name}`Band.common`, {name}`Band.conflict`
*
  * {ref "recharge-tune-storage-at-a-fixed-recharge-period"}[Tune storage at a fixed recharge period]
  * {name}`Recharge.tuneCapacity`, {name}`Band.closest?`
*
  * {ref "recharge-diagnose-a-failed-trial"}[Diagnose a failed trial]
  * {name}`Recharge.audit`, {name}`Recharge.auditPool`
*
  * {ref "recharge-tune-period-and-storage-together"}[Tune period and storage together]
  * {name}`Recharge.regions`, {name}`Recharge.Adjustment.fit`
*
  * {ref "verification-charge-for-a-mode-switch"}[Retry or skip a failed input while preserving earlier inputs at the same tick]
  * {name}`System.Checked.diagnose`, {name Gamelib.System.Checked.Interruption.retry}`Interruption.retry`, {name Gamelib.System.Checked.Interruption.repair?}`Interruption.repair?`
*
  * {ref "verification-charge-for-a-mode-switch"}[Charge for a mode switch and record refusals]
  * {name}`System.modeRules`, {name}`System.Checked`
*
  * {ref "verification-switch-a-resource-rate-during-play"}[Switch a resource rate during play]
  * {name}`System.withModes`, {name Gamelib.System.Clock.byMode}`Clock.byMode`, {name Gamelib.System.Clock.Cues.byMode}`Clock.Cues.byMode`
*
  * {ref "verification-pause-a-clock-without-blocking-input"}[Pause a clock without blocking input]
  * {name Gamelib.System.Clock.pausable}`Clock.pausable`, {name Gamelib.System.Clock.Cues.pausable}`Clock.Cues.pausable`
*
  * {ref "verification-combine-timer-and-resource-signals"}[Combine timer and resource signals]
  * {name Gamelib.System.Clock.Cues.remaining}`Clock.Cues.remaining`, {name Gamelib.System.Clock.Cues.restored}`Clock.Cues.restored`, {name Gamelib.System.Clock.Cues.reached}`Clock.Cues.reached`
*
  * {ref "verification-skip-silent-ticks-in-a-recording"}[Skip silent ticks between inputs]
  * {name Gamelib.System.Recording.Forecast}`Recording.Forecast`, {name Gamelib.System.Recording.sparseReader}`Recording.sparseReader`
*
  * {ref "verification-read-clock-and-input-signals-together"}[Read clock and input signals together]
  * {name Gamelib.System.Recording.signalReader}`Recording.signalReader`, {name Gamelib.System.Recording.signalsAt}`Recording.signalsAt`
*
  * {ref "verification-advance-time-between-recorded-inputs"}[Advance time between inputs]
  * {name}`System.clockedRecording`, {name}`System.Clock.byTick`, {name Gamelib.System.Recording.stateReader}`Recording.stateReader`
*
  * {ref "verification-seek-and-branch-a-gameplay-recording"}[Seek and branch a gameplay recording]
  * {name}`System.recording`, {name Gamelib.System.Recording.resume}`Recording.resume`, {name Gamelib.System.Recording.fork?}`Recording.fork?`
*
  * {ref "verification-summarize-a-long-replay"}[Summarize a replay in chunks]
  * {name}`System.foldSignals`, {name}`System.endpoint`
*
  * {ref "verification-keep-the-total-before-a-failed-input"}[Keep the event summary before a rejected input or rule violation]
  * {name}`System.monitorFold`, {name}`System.monitorFoldFrom`
*
  * {ref "verification-find-a-shortest-contract-violation"}[Search for a shortest accepted run that violates a rule]
  * {name}`System.findBreach`
*
  * {ref "verification-2-find-the-first-violation-in-a-trace"}[Find the first failure in an input trace]
  * {name}`System.monitor`, {name}`Failure`
*
  * {ref "verification-distinguish-sampled-histories-from-exhaustive-checks"}[Prove that at least one trace exists and each trace meets its obligations]
  * {name}`Rulebook.Valid`
*
  * {ref "verification-compare-two-versions-of-a-range-table"}[Find every range where a revised rule changes the result]
  * {name}`Band.diff`, {name}`Band.mapOutput`
*
  * {ref "verification-measure-the-impact-of-a-reward-change"}[Measure the share of players affected by a rule change]
  * {name}`Band.impact`, {name Gamelib.Band.affectedShare}`affectedShare`, {name Gamelib.Band.meanChange}`meanChange`, {name Gamelib.Band.meanAmong?}`meanAmong?`
*
  * {ref "verification-budget-compensation-for-a-reward-change"}[Budget compensation for a reward change]
  * {name}`Band.compensation`
*
  * {ref "verification-budget-compensation-for-a-reward-change"}[Minimize the largest remaining loss within a budget]
  * {name}`Compensation.minimumLoss`
*
  * {ref "verification-check-every-natural-number"}[Prove exact coverage of all natural numbers]
  * {name}`Band.partitioned_iff`, {name}`Band.resolve`
*
  * {ref "verification-3-prove-that-a-goal-remains-reachable"}[Prove that every reachable state has a path to a goal]
  * {name}`Progress.faults`, {name}`Progress.safe`
*
  * {ref "planning-find-rooms-without-a-way-back"}[Find reachable states without a route back]
  * {name}`Transitions.audit`, {name}`Transitions.mem_unreachable`, {name}`Transitions.mem_stranded`
*
  * {ref "planning-find-rooms-without-a-way-back"}[Prove that every reachable room has a route back]
  * {name}`Transitions.stranded_eq_nil_iff`, {name}`Transitions.stranded_eq_nil_iff_follow`
*
  * {ref "planning-repair-buttons"}[Repair missing and stale buttons on every reachable screen]
  * {name}`Transitions.reachableStates`, {name}`Transitions.buttonChanges`, {name}`Transitions.applyButtonChanges`, {name}`Transitions.buttonChangesAt_minimal`
*
  * {ref "planning-table-buttons"}[Compare enabled buttons with every action available in a transition table]
  * {name}`Transitions.diagnoseAvailability`, {name}`Transitions.availabilityAttempts`, {name}`Transitions.availability_iff`
*
  * {ref "planning-shortest-trap"}[Reproduce a trap with the fewest inputs]
  * {name}`Transitions.findStranded`, {name}`Transitions.Strands`, {name}`Transitions.findStranded_sound`
*
  * {ref "planning-repair-escapes"}[Add escape routes at minimum cost]
  * {name}`Transitions.repairEscapes?`, {name}`Transitions.repairEscapes_spec`, {name}`Transitions.follow_append_rows`
*
  * {ref "planning-shortest-trap"}[Find a shortest input sequence to a destination]
  * {name}`Transitions.findRoute`, {name}`Transitions.findRoute_sound`
*
  * {ref "planning-find-rooms-without-a-way-back"}[Replay a sequence of room transitions]
  * {name}`Transitions.follow`, {name}`Transitions.follow_append`, {name}`Transitions.path_iff_follow`
*
  * {ref "planning-find-rooms-without-a-way-back"}[Identify duplicate actions and undeclared rooms]
  * {name}`Transitions.mem_collisions`, {name}`Transitions.collisions_eq_nil_iff`, {name}`Transitions.mem_undeclared`
*
  * {ref "finite-search-for-an-ltl-violation"}[Find an infinite run violating an LTL formula]
  * {name}`Model.countertrace`
*
  * {ref "finite-replay-a-progress-failure"}[Distinguish an unreachable goal from a run that postpones it forever]
  * {name}`Model.softlock`, {name}`Model.avoiding`
:::

# Routes and AI
%%%
tag := "tasks-routes-and-ai"
%%%

:::table +header
*
  * Task
  * API
*
  * {ref "platforming-check-a-platform-jump"}[Find jump speeds that reach a platform under a ceiling]
  * {name Gamelib.Motion.Jump.speeds?}`Jump.speeds?`, {name Gamelib.Motion.Jump.clears}`Jump.clears`
*
  * {ref "platforming-change-direction-in-the-air"}[Check which ledge catches a jump after a direction change]
  * {name Gamelib.Motion.Jump.steer}`Jump.steer`, {name Gamelib.Motion.Jump.landings}`Jump.landings`
*
  * {ref "platforming-catch-a-ledge-between-ticks"}[Detect a thin ledge between ticks]
  * {name Gamelib.Motion.Jump.sweptLandings}`Jump.sweptLandings`, {name Gamelib.Motion.Jump.crossingTime}`Jump.crossingTime`
*
  * {ref "platforming-check-the-approach-to-a-ledge"}[Check for walls and solid undersides before landing]
  * {name Gamelib.Motion.Jump.Flight.blockers}`Flight.blockers`, {name Gamelib.Motion.Jump.Flight.safeLandings}`Flight.safeLandings`
*
  * {ref "platforming-move-obstacles-during-a-jump"}[Check a moving obstacle against a jump or another path]
  * {name Gamelib.Motion.Trajectory.blockers}`Trajectory.blockers`, {name Gamelib.Motion.Jump.Flight.safeLandingsWith}`Flight.safeLandingsWith`
*
  * {ref "platforming-land-on-a-moving-platform"}[Land on a rising or reversing platform]
  * {name Gamelib.Motion.Jump.Flight.movingLandings}`Flight.movingLandings`, {name Gamelib.Motion.Jump.Flight.safeMovingLandings}`Flight.safeMovingLandings`
*
  * {ref "platforming-ride-and-walk-after-touchdown"}[Follow a platform after touchdown and find the edge time]
  * {name Gamelib.Motion.Jump.Flight.rides}`Flight.rides`, {name Gamelib.Motion.Jump.Ride.position?}`Ride.position?`, {name Gamelib.Motion.Jump.Ride.edgeTime?}`Ride.edgeTime?`
*
  * {ref "platforming-check-collisions-after-boarding"}[Check clearance while riding or walking]
  * {name Gamelib.Motion.Jump.Ride.blockers}`Ride.blockers`, {name Gamelib.Motion.Jump.Ride.sweep}`Ride.sweep`
*
  * {ref "platforming-slide-or-bounce-after-impact"}[Calculate sliding or bouncing velocity]
  * {name Gamelib.Motion.Body.impact?}`Body.impact?`, {name Gamelib.Motion.Impact.outgoing?}`Impact.outgoing?`
*
  * {ref "platforming-resolve-simultaneous-contacts"}[Resolve simultaneous contacts or detect a squeeze]
  * {name Gamelib.Motion.Body.respond}`Body.respond`, {name Gamelib.Motion.Impact.joint?}`Impact.joint?`
*
  * {ref "platforming-continue-after-a-bounce"}[Continue through multiple collisions in a tick]
  * {name Gamelib.Motion.TickMotion.run}`TickMotion.run`, {name Gamelib.Motion.TickMotion.Result.resume}`Result.resume`
*
  * {ref "platforming-apply-friction-at-impact"}[Limit slip against a moving surface]
  * {name Gamelib.Motion.Friction.tangent}`Friction.tangent`, {name Gamelib.Motion.TickMotion.respondWith}`TickMotion.respondWith`
*
  * {ref "planning-count-the-fewest-inputs-to-each-state"}[Verify the minimum input count for each state]
  * {name}`System.checkedDepths`, {name}`System.checkDepths`, {name}`System.depthIssues`, {name}`System.DepthSpec.minimal`
*
  * {ref "planning-list-reachable-states"}[List states reachable within a limit or at any depth]
  * {name}`System.checkedStates`, {name}`StateReport`
*
  * {ref "planning-choose-actions-at-each-state"}[Return the shortest route, destination and state diagnostic together]
  * {name}`System.findStateIssueBy`, {name}`System.findStateIssue`, {name}`RouteReport.route`
*
  * {ref "planning-choose-actions-at-each-state"}[Choose actions at each state]
  * {name}`System.findRouteBy`
*
  * {ref "planning-find-a-reachable-goal"}[Separate a search cutoff from an unreachable goal]
  * {name}`System.findRoute`
*
  * {ref "planning-find-the-cheapest-action-sequence"}[Minimize action costs that depend on state and emitted events]
  * {name}`System.cheapest`, {name}`System.checkCost`
*
  * {ref "planning-price-actions-available-at-each-state"}[Price actions available at each state]
  * {name}`System.cheapestBy`, {name}`System.cheapestWithinBy`
*
  * {ref "planning-minimize-energy-under-a-deadline"}[Minimize one cost while limiting another]
  * {name}`System.cheapestWithin`, {name}`System.capped`
*
  * {ref "economy-minimize-two-costs"}[Minimize two natural or rational costs]
  * {name}`Pareto.frontier₂`, {name}`Pareto.frontierRat`
*
  * {ref "planning-reuse-local-choices-across-budgets"}[Compare paths with state-dependent choices across budgets]
  * {name}`System.tradeoffsBy`, {name Gamelib.System.FrontierBySpec.bestWithin}`FrontierBySpec.bestWithin`
*
  * {ref "planning-query-many-budgets"}[Query many budgets]
  * {name}`BudgetIndex.build`, {name}`Tradeoff.index`
*
  * {ref "planning-compare-time-and-energy-across-deadlines"}[Reuse time and energy alternatives across budgets]
  * {name}`System.tradeoffs`, {name}`Tradeoff.bestWithin`
*
  * {ref "planning-revise-a-timetable-without-moving-past-appointments"}[Reschedule appointments with travel time and shared resources]
  * {name}`Agenda.revise`, {name}`Agenda.Request.prefer`, {name}`Agenda.issue`
*
  * {ref "planning-optimize-appointments-across-the-whole-timetable"}[Maximize scheduled visits or minimize rescheduling and cancellation costs]
  * {name}`Agenda.optimize`, {name}`Agenda.timetable`, {name}`Agenda.isolate`
*
  * {ref "planning-split-independent-appointments-before-optimization"}[Split independent timetable and assignment rows]
  * {name}`Agenda.optimizeGroups`, {name}`Assignment.minimizeComponents`
*
  * {ref "planning-warning-batches"}[Check warning changes against each input]
  * {name}`Bulletin.withNotices`, {name}`Bulletin.auditBatches`, {name}`Bulletin.BatchAudit`
*
  * {ref "planning-notify-players-about-visible-timetable-changes"}[Notify players when visible appointments change]
  * {name}`Bulletin.diff`, {name}`Bulletin.system`, {name}`Bulletin.apply_run`
*
  * {ref "planning-resume-or-interrupt-a-running-behavior"}[Resume AI actions or interrupt them when priorities change]
  * {name}`Routine.sequence`, {name}`Routine.selector`, {name}`Routine.system`
*
  * {ref "planning-check-a-limit-on-consecutive-inputs"}[Find the shortest replay exceeding a consecutive input cap]
  * {name}`System.findRunOver`
*
  * {ref "planning-find-a-repeatable-input-sequence"}[Find a repeatable loop or bound consecutive qualifying inputs]
  * {name}`System.findLoop`, {name}`System.longestRun`, {name}`System.Loops.repeatable`
*
  * {ref "planning-detect-a-routine-that-keeps-running"}[Distinguish a running cycle from a search cutoff]
  * {name}`Routine.inspect`, {name}`Orbit.scan`
*
  * {ref "planning-query-a-distant-tick"}[Query distant ticks on a repeating route]
  * {name}`Orbit.prepare`, {name}`Orbit.Table.get?`, {name}`Routine.timeline`
*
  * {ref "planning-find-the-maximum-reachable-value"}[Find a maximum reachable value and a shortest witness]
  * {name}`System.peak`
*
  * {ref "planning-check-for-an-escape-from-every-reachable-state"}[Find a trapping input or the shortest escape keys from each reachable state]
  * {name}`System.recovery`, {name}`System.recoveryKeys`
*
  * {ref "planning-check-for-a-way-back-without-a-purchase"}[Check whether every screen has a way back without a purchase]
  * {name}`System.recoveryWith`, {name}`System.worstRecoveryWith`, {name}`System.permitting`
*
  * {ref "planning-check-recovery-after-a-trigger"}[Verify goal access from every reachable trigger state]
  * {name}`System.recoveryWhen`, {name}`System.recoveryWhen_sound`
*
  * {ref "planning-measure-the-largest-number-of-required-inputs"}[Measure the largest minimum input count after a trigger]
  * {name}`System.worstRecoveryWhen`, {name}`System.recoveryWhen_optimal`
*
  * {ref "planning-find-the-shortest-setup-that-misses-an-input-budget"}[Find the shortest setup that misses a state-dependent budget]
  * {name}`System.recoveryMiss`, {name}`System.canEscape`, {name}`System.recoveryMiss_pass`
*
  * {ref "planning-find-the-longest-return-to-a-goal"}[Reproduce the longest minimum escape]
  * {name}`System.worstRecovery`, {name}`System.recoveryPath`
*
  * {ref "modeling-follow-a-subject-inside-map-bounds"}[Follow a subject inside map bounds]
  * {name}`CameraRig.follow`, {name}`CameraRig.camera`
*
  * {ref "modeling-check-overlapping-camera-shake"}[Check overlapping camera shake]
  * {name}`CameraShake.project`, {name}`CameraShake.firstExcess?`, {name}`Capacity.firstFailure?`
*
  * {ref "modeling-keep-subjects-visible-during-shake"}[Keep subjects visible during shake]
  * {name}`CameraShake.firstIssue?`, {name}`CameraShake.issues`
*
  * {ref "modeling-keep-several-subjects-inside-screen-windows"}[Keep several subjects inside screen windows]
  * {name}`CameraRig.frame`, {name}`CameraRig.frame_spec`
*
  * {ref "modeling-keep-subjects-clear-of-the-hud"}[Keep subjects clear of the HUD]
  * {name}`CameraRig.frameClear`, {name Gamelib.CameraRig.Unobscured.project}`Unobscured.project`
*
  * {ref "modeling-limit-camera-movement-per-frame"}[Limit movement and diagnose a missed camera shot]
  * {name}`CameraRig.trackWithin`, {name Gamelib.CameraRig.panOptions}`panOptions`
*
  * {ref "modeling-check-a-screen-animation-schedule"}[Check collisions across a screen animation schedule]
  * {name Gamelib.CameraRig.Tween.firstCollision?}`Tween.firstCollision?`, {name Gamelib.CameraRig.Tween.collisions}`Tween.collisions`, {name Gamelib.CameraRig.Tween.collisionTime?}`Tween.collisionTime?`
*
  * {ref "modeling-compare-transitions-on-different-clocks"}[Compare linear screen transitions on separate clocks]
  * {name Gamelib.CameraRig.Tween.overlapAt}`Tween.overlapAt`, {name Gamelib.CameraRig.Tween.sampleAt}`Tween.sampleAt`
*
  * {ref "modeling-find-hud-crossings-between-shots"}[Find HUD crossings between shots]
  * {name}`CameraRig.checkTransition`, {name Gamelib.CameraRig.Shot.obstructions}`Shot.obstructions`, {name Gamelib.CameraRig.Tween.overlap}`Tween.overlap`
*
  * {ref "modeling-find-hud-crossings-during-shake"}[Find HUD crossings during shake]
  * {name}`CameraShake.crossings`, {name Gamelib.CameraShake.Crossing.witness}`Crossing.witness`, {name}`Window.partition`
*
  * {ref "modeling-check-map-and-subject-edges-during-shake"}[Check map and subject edges during shake]
  * {name}`CameraShake.checkBounds`, {name Gamelib.CameraShake.breaches}`breaches`, {name Gamelib.CameraShake.gapAt}`gapAt`
*
  * {ref "modeling-review-a-camera-move-with-shake-on-and-off"}[Review a camera move with shake on and off]
  * {name}`CameraShake.review`, {name Gamelib.CameraShake.SafeMove}`SafeMove`, {name Gamelib.CameraShake.review_iff}`review_iff`
*
  * {ref "modeling-change-settings-during-a-camera-move"}[Change settings during a camera move]
  * {name}`CameraShake.withSettings`, {name Gamelib.CameraShake.review_withSettings}`review_withSettings`, {name}`Booking.selectBy`
*
  * {ref "modeling-combine-a-list-of-setting-timelines"}[Combine any number of setting timelines]
  * {name}`Timed.combineMany`
*
  * {ref "modeling-assign-shared-slots-by-name"}[Assign shared slots by name or isolate a smallest conflict]
  * {name}`Booking.routePool`, {name}`Booking.routePool_spec`
*
  * {ref "modeling-identify-the-bookings-at-peak-demand"}[Assign numbered slots in input order or identify a shortage]
  * {name}`Booking.routeNumbered`, {name}`Booking.routingPeakWitness`, {name}`Booking.routingShortage?`
*
  * {ref "modeling-diagnose-conflicting-fixed-slots"}[Diagnose fixed positions and find replacement slots]
  * {name}`Booking.routeStablePinned`, {name}`Booking.stableOptions`
*
  * {ref "modeling-repair-a-slot-assignment-within-budget"}[Repair a draft while keeping fixed slots and stable positions]
  * {name}`Booking.repairStable`, {name}`Booking.repairStableWithin`
*
  * {ref "modeling-check-a-proposed-slot-assignment"}[Check a proposed slot assignment]
  * {name}`Booking.auditRouting`, {name}`Booking.auditStable`
*
  * {ref "modeling-keep-returning-prompts-in-the-same-slot"}[Keep a returning prompt in the same slot]
  * {name}`Booking.routingPeak`, {name}`Booking.routeStable`, {name}`Booking.minimumStable`, {name}`Booking.stableConflict`
*
  * {ref "modeling-count-distinct-items-on-screen"}[Count distinct items across overlapping UI layers]
  * {name}`Window.bookingsBy`, {name}`Window.activeAt_bookingsBy`
*
  * {ref "modeling-find-the-longest-display-interval-and-gap"}[Find the longest display interval or interruption]
  * {name}`Window.longestRun?`, {name}`Window.gaps`
*
  * {ref "modeling-measure-how-long-settings-disagree"}[Count matching ticks and find the first uninterrupted run]
  * {name}`Timed.matchRuns`, {name}`Window.firstContinuous?`
*
  * {ref "modeling-find-the-first-replay-difference"}[Find the first disagreement or condition across two settings]
  * {name}`Timed.firstDifference?`, {name}`Timed.firstMatch?`
*
  * {ref "modeling-keep-only-changes-in-effective-value"}[Remove redundant setting assignments and compare replays]
  * {name}`Timed.compact`, {name}`Timed.compact_eq_iff`
*
  * {ref "modeling-combine-two-setting-timelines"}[Combine independent assignments at the same tick]
  * {name}`Timed.combine`, {name}`Timed.combine_replay`
*
  * {ref "modeling-seek-through-setting-changes"}[Seek through setting changes]
  * {name}`Timed.prepare`, {name}`Timed.prepare_eq`
*
  * {ref "modeling-search-every-valid-camera-origin"}[Search every valid camera origin]
  * {name}`CameraRig.gridRoute`, {name Gamelib.CameraRig.gridShots}`gridShots`, {name Gamelib.CameraRig.clearRegions}`clearRegions`
*
  * {ref "modeling-route-a-camera-around-a-panel"}[Route a camera around a panel]
  * {name}`CameraRig.cameraRoute`, {name Gamelib.CameraRig.detours}`detours`
*
  * {ref "modeling-track-a-subject-across-zoom-changes"}[Follow a subject from a fractional camera origin]
  * {name}`CameraRig.trackZoom`, {name Gamelib.CameraRig.Zoom.track_still}`Zoom.track_still`
*
  * {ref "modeling-choose-a-zoom-level"}[Choose a zoom level and camera origin]
  * {name}`CameraRig.autoZoom`, {name Gamelib.CameraRig.Shot.camera}`Shot.camera`
*
  * {ref "modeling-explain-an-inventory-capacity-failure"}[Identify stranded items and insufficient space or coverage]
  * {name}`Cover.capacityIssue`, {name}`Cover.reachableIssue`
*
  * {ref "modeling-find-an-overloaded-region"}[Find a region with more demand than space]
  * {name}`Cover.overload?`
*
  * {ref "modeling-isolate-competing-items"}[Isolate competing items and list their possible cells]
  * {name}`Cover.conflict?`, {name}`Cover.candidateCells`
*
  * {ref "modeling-find-incompatible-occupancy-requirements"}[Identify required cells that cannot all be occupied]
  * {name}`Cover.coverageConflict?`
*
  * {ref "modeling-pack-an-inventory-with-spare-cells"}[Pack multi-cell items with optional rotation and required cells]
  * {name}`Cover.pack?`, {name}`Cover.pack_iff`
*
  * {ref "modeling-test-a-doorway-with-different-footprints"}[Check whether an actor fits through a doorway]
  * {name}`FloorPlan.route`, {name}`FloorPlan.follow`
*
  * {ref "modeling-wait-for-a-timed-door"}[Plan around timed doors and pressure plates]
  * {name}`PhasePlan.route`, {name}`PhasePlan.follow`
*
  * {ref "modeling-route-past-moving-obstacles"}[Avoid obstacles that move during the turn]
  * {name}`Traffic.route`, {name}`Traffic.conflicts`
:::

# Economy and strategy
%%%
tag := "tasks-economy-and-strategy"
%%%

:::table +header
*
  * Task
  * API
*
  * {ref "modeling-combine-stat-modifiers"}[Combine stat modifiers and find the choices that reach each extreme]
  * {name}`Modifier.bounds`, {name}`Tuning.validWith`
*
  * {ref "modeling-keep-a-resource-within-its-limits"}[Find the first recovery or depletion threshold by a deadline]
  * {name}`TimedEffect.timeToLevel?`, {name}`Capacity.FirstAt.by_deadline`
*
  * {ref "modeling-keep-a-resource-within-its-limits"}[Cap resource recovery and depletion each tick]
  * {name}`TimedEffect.balance`, {name}`Tuning.Level.evolve`, {name}`Capacity.foldSpans`
*
  * {ref "modeling-find-the-first-time-a-total-reaches-a-target"}[Find the earliest cumulative target crossing]
  * {name}`TimedEffect.timeTo?`, {name}`Capacity.firstTotal?`
*
  * {ref "modeling-schedule-temporary-stat-changes"}[Sum a signed rate or count ticks above a threshold]
  * {name}`TimedEffect.total`, {name}`TimedEffect.uptime`, {name}`Capacity.integralRatOn`
*
  * {ref "modeling-fit-the-most-requests-into-a-fixed-number-of-slots"}[Maximize complete requests under a slot limit]
  * {name}`Window.select`, {name}`TimedEffect.selectKey`
*
  * {ref "modeling-size-a-stack-limit"}[Size stack limits and identify peak requests]
  * {name}`TimedEffect.requiredLimit`, {name Gamelib.TimedEffect.peakSources}`peakSources`, {name Gamelib.TimedEffect.noBlocks_iff}`noBlocks_iff`
*
  * {ref "modeling-explain-a-blocked-or-replaced-effect"}[Identify blocked requests and trace replacements]
  * {name}`TimedEffect.audit`, {name}`TimedEffect.audit_entry`
*
  * {ref "modeling-schedule-temporary-stat-changes"}[Schedule temporary stat changes and find the first violation]
  * {name}`TimedEffect.compile`, {name}`TimedEffect.firstFailure?`
*
  * {ref "modeling-restrict-modifier-combinations"}[Restrict bonuses by equipment or prior choices]
  * {name}`Modifier.Policy.bounds`, {name}`Tuning.validUnder`
*
  * {ref "modeling-trigger-a-modifier-at-a-stat-threshold"}[Trigger an effect by current value or find the least reachable value above a threshold]
  * {name}`Modifier.Conditional.bounds`, {name Gamelib.Modifier.Conditional.least?}`Conditional.least?`
*
  * {ref "modeling-compare-stats-on-the-same-equipment-choices"}[Compare multiple stats on the same choices]
  * {name}`Modifier.Policy.tradeoffs`, {name Gamelib.Modifier.Policy.track}`Policy.track`, {name Gamelib.Modifier.Policy.frontier}`Policy.frontier`
*
  * {ref "modeling-share-a-budget-across-stages"}[Limit the total cost of upgrades]
  * {name}`Modifier.Policy.budget`
*
  * {ref "economy-replay-recorded-payouts"}[Replay recorded payouts and check the final inventory]
  * {name}`FirstHit.replayStock`, {name}`FirstHit.replayStock_spec`
*
  * {ref "economy-verify-the-sender-and-recipient"}[Check transfers against individual balances]
  * {name}`Ledger.byOwner`, {name}`Exchange.transfer`
*
  * {ref "economy-reconcile-item-counts-with-events"}[Reconcile inventory snapshots with ordered grants and costs]
  * {name}`Ledger.findIssue`, {name}`Exchange.discrepancy?`
*
  * {ref "economy-track-balances-when-payouts-vary-by-outcome"}[Track balances when payouts vary by outcome]
  * {name}`FirstHit.stockOutcomes`, {name}`FirstHit.PayoutAttempt`
*
  * {ref "economy-fund-repeated-attempts-with-several-resources"}[Fund repeated attempts with several resources and refunds]
  * {name}`FirstHit.minimumStock`, {name}`FirstHit.minimumGrant`, {name}`FirstHit.stockDraw`, {name}`Exchange.affordablePrefix`
*
  * {ref "finite-find-the-fewest-attempts-at-a-fixed-budget"}[Find the fewest attempts at a fixed budget]
  * {name}`AttemptMenu.minimumAttempts`, {name}`Threshold.findGrowing?`
*
  * {ref "finite-trade-attempts-for-budget"}[Trade attempts for budget at a target probability]
  * {name}`AttemptMenu.resourceFrontier`, {name}`Threshold.minimalPairs`, {name}`Threshold.minimalPairsFrom`
*
  * {ref "finite-find-budgets-that-improve-success"}[Find budgets that improve success]
  * {name}`AttemptMenu.budgetCurve`, {name}`Threshold.changePoints`
*
  * {ref "finite-compare-first-draws-and-their-costs"}[Compare first draws, success probabilities and spending]
  * {name}`AttemptMenu.actionValues`, {name}`AttemptMenu.startWith?`
*
  * {ref "finite-minimize-spending-at-maximum-success"}[Minimize expected spending at maximum success]
  * {name}`AttemptMenu.efficient`, {name}`AttemptPolicy.expectedSpend`
*
  * {ref "finite-reuse-decisions-across-repeated-draws"}[Reuse optimal decisions across repeated draws]
  * {name}`AttemptMenu.solve`, {name}`AttemptMenu.solveEfficient`, {name}`AttemptMenu.minimumBudgetCached`
*
  * {ref "finite-choose-the-best-draw-after-each-result"}[Maximize success within a budget and an attempt limit]
  * {name}`AttemptMenu.best`, {name}`AttemptMenu.policy`, {name}`AttemptMenu.minimumBudget`
*
  * {ref "finite-choose-a-draw-using-the-remaining-budget"}[Adapt each draw to remaining funds and attempts]
  * {name}`AttemptPolicy.outcomes`, {name}`AttemptPolicy.successChance`, {name}`AttemptPolicy.minimumBudget`
*
  * {ref "finite-resume-a-save-across-a-policy-patch"}[Verify that a patch preserves seeded draws and save validation]
  * {name}`AttemptPolicy.replay_eq_of_no_change`, {name}`AttemptPolicy.resume_of_no_change`, {name}`AttemptPolicy.checkedResume_eq_of_no_change`
*
  * {ref "finite-find-a-policy-change-on-an-unrecorded-branch"}[Measure the chance of reaching a changed offer]
  * {name}`AttemptPolicy.exposure`, {name}`AttemptPolicy.exposureChance`, {name}`AttemptPolicy.exposureChance_eq_zero_iff`
*
  * {ref "finite-find-a-policy-change-on-an-unrecorded-branch"}[Find a shortest ticket log that exposes a policy change]
  * {name}`AttemptPolicy.firstChange`, {name}`AttemptPolicy.followTickets`, {name}`AttemptPolicy.changeAt`
*
  * {ref "finite-replay-a-policy-from-a-seed"}[Replay changing prices and odds from a seed]
  * {name}`AttemptPolicy.offer`, {name}`AttemptPolicy.replay`, {name}`AttemptPolicy.replay_possible`
*
  * {ref "finite-change-the-next-attempt-after-a-draw"}[Change prices and odds after each result]
  * {name}`AttemptPlan.outcomes`, {name}`AttemptPlan.stopReason`, {name}`AttemptPlan.completionCosts`
*
  * {ref "finite-budget-for-several-rewards-after-odds-reset"}[Budget for multiple rewards with independent resets]
  * {name}`FirstHit.completionCosts`, {name}`Distribution.chanceWithin`, {name}`Distribution.minimumCost`
*
  * {ref "finite-budget-for-a-sequence-of-attempts"}[Find a reward budget and expected spending]
  * {name}`FirstHit.probabilityWithin`, {name}`FirstHit.minimumBudget`, {name}`FirstHit.spending`, {name}`FirstHit.expectedSpend`
*
  * {ref "finite-find-the-earliest-attempt-for-a-target-probability"}[Find when a reward reaches or exceeds a target probability]
  * {name}`FirstHit.firstAtLeast`, {name}`FirstHit.firstAbove`
*
  * {ref "finite-compare-rewards-after-a-win"}[Compare rewards after a win]
  * {name}`Distribution.given`, {name}`Distribution.expectation_given`, {name}`Distribution.bayes`
*
  * {ref "finite-combine-weighted-draws"}[Combine conditional and independent draws]
  * {name}`Distribution.bind`, {name}`Distribution.productWith`
*
  * {ref "finite-prove-a-mean-stays-constant-over-time"}[Prove a mean stays constant over time]
  * {name}`Distribution.expectation_evolve_of_step`
*
  * {ref "finite-replay-a-policy-from-a-seed"}[Validate a saved draw log before resuming]
  * {name}`AttemptPolicy.checkedResume`
*
  * {ref "finite-draw-from-a-table-larger-than-the-source-range"}[Validate a saved log for a multiword draw]
  * {name}`TicketSource.checkedResumeWide`
*
  * {ref "finite-replay-a-policy-from-a-seed"}[Resume a draw without repeating paid attempts]
  * {name}`AttemptPolicy.resume`
*
  * {ref "finite-draw-from-a-table-larger-than-the-source-range"}[Resume a multiword draw without repeating paid attempts]
  * {name}`TicketSource.resumeWide`
*
  * {ref "finite-draw-from-a-table-larger-than-the-source-range"}[Combine source words for large draws]
  * {name}`TicketSource.widthFor`, {name}`TicketSource.pack`, {name}`TicketSource.runWide`
*
  * {ref "finite-replay-draws-from-a-seed"}[Replay draws from a seed and locate word consumption changes]
  * {name}`TicketSource.run`, {name}`TicketSource.sample`, {name}`TicketSource.Trace.firstDifference`
*
  * {ref "finite-check-recorded-draws-after-a-patch"}[Check whether old tickets still replay after a patch]
  * {name}`Distribution.firstReplayFailure`, {name}`Distribution.firstTicketChange`, {name}`Distribution.firstTicketWhere`
*
  * {ref "finite-find-a-ticket-for-a-recorded-outcome"}[Find a ticket for a recorded outcome]
  * {name}`Distribution.ticketFor`, {name}`Distribution.draw?`
*
  * {ref "finite-compare-two-versions-of-a-reward-table"}[Find the largest change in the probability of any group of rewards]
  * {name}`Distribution.totalVariation`, {name}`Distribution.increases`, {name}`Distribution.totalVariation_bind_le`
*
  * {ref "finite-check-displayed-reward-probabilities"}[Check displayed reward probabilities against the draw table]
  * {name}`Distribution.rates`, {name}`Distribution.sum_filter_rates`, {name}`ProbabilityText.audit`
*
  * {ref "finite-merge-repeated-outcomes"}[Merge repeated outcomes and preserve probabilities]
  * {name}`Distribution.compact`, {name}`Distribution.probability_compact`
*
  * {ref "finite-stop-collection"}[Find the time and state at first success or timeout]
  * {name}`FirstHit.runUntil`, {name}`FirstHit.reached`, {name}`FirstHit.minimumDeadline`
*
  * {ref "finite-inventory-odds"}[Change drop rates after collecting an item]
  * {name}`FirstHit.Streak.RewardPolicy`, {name}`FirstHit.Streak.RewardPolicy.outcomes`, {name}`FirstHit.Streak.RewardPolicy.chance_one`
*
  * {ref "finite-record-guaranteed-drops"}[Track individual items and inventory after guaranteed draws]
  * {name}`FirstHit.Streak.Guaranteed.check`, {name}`FirstHit.Streak.rewards`, {name}`FirstHit.Streak.advanceRewards`
*
  * {ref "finite-reset-after-each-hit"}[Count repeated rewards and carry misses across sessions]
  * {name}`FirstHit.Streak.outcomes`, {name}`FirstHit.Streak.advance`, {name}`FirstHit.Streak.chance`, {name}`FirstHit.Streak.minimumDraws`
*
  * {ref "finite-find-the-first-success-after-repeated-misses"}[Check changing odds and guaranteed rewards after misses]
  * {name}`FirstHit.draw`, {name}`FirstHit.probabilityBy`, {name}`FirstHit.guarantee`, {name}`FirstHit.expectedAttempts`
*
  * {ref "finite-draw-cards-without-replacement"}[Draw a hand without replacement and count matches]
  * {name}`Deck.draw`, {name}`Deck.probabilityAt`, {name}`Deck.weights`
*
  * {ref "finite-update-event-odds-after-an-observation"}[Update event odds after an observation]
  * {name}`Lineup.conditionalProbability`, {name}`Lineup.pairCount`
*
  * {ref "finite-calculate-event-odds-for-one-week"}[Calculate event odds in a shuffled schedule]
  * {name}`Lineup.slotProbability`, {name}`Lineup.slotCount`
*
  * {ref "finite-pick-one-event-per-group-and-shuffle-the-schedule"}[Assign shuffled events to distinct slots and replay them]
  * {name}`Lineup.schedule`, {name}`Lineup.scheduleIssue`, {name}`Lineup.ticketForSchedule`
*
  * {ref "finite-pick-one-event-per-group-and-shuffle-the-schedule"}[Pick one card per group and shuffle the schedule]
  * {name}`Lineup.draw`, {name}`Lineup.count`, {name}`Lineup.ticketFor`
*
  * {ref "finite-replay-an-ordered-draw"}[Replay card draws and recover tickets from original positions]
  * {name}`Deck.deal`, {name}`Deck.firstInvalid`, {name}`Deck.ticketsFor`
*
  * {ref "economy-fund-a-sequence-of-payments"}[Compute the starting reserve for a plan]
  * {name}`Budget.required`, {name}`Budget.solvent_iff`
*
  * {ref "economy-sum-production-and-consumption-over-many-cycles"}[Sum resource changes over repeated cycles]
  * {name}`Orbit.Table.totals`, {name}`Orbit.Totals.get?`
*
  * {ref "economy-size-a-reserve-for-repeated-production"}[Size a sustainable reserve or quantify recurring losses]
  * {name}`Orbit.Totals.reserve`
*
  * {ref "economy-find-the-first-inventory-shortage"}[Find the first tick with insufficient stock]
  * {name}`Orbit.Totals.firstShortage`
*
  * {ref "economy-bound-cash-over-any-number-of-trades"}[Find the maximum cash balance or a repeatable gain]
  * {name}`System.auditCash`
*
  * {ref "economy-explain-a-failed-recipe"}[Explain why a recipe failed and list missing quantities]
  * {name}`SlotBag.preview`, {name}`Exchange.shortfalls`
*
  * {ref "economy-protect-equipment-and-reserved-space"}[Keep equipment and reserved slots out of crafting]
  * {name}`SlotBag.craftWithin`, {name}`SlotBag.restrict`
*
  * {ref "economy-fit-a-recipe-into-restricted-slots"}[Place crafting results in slots with different restrictions]
  * {name}`SlotBag.craft`, {name}`SlotBag.craft_iff`
*
  * {ref "economy-move-items-between-fixed-slots"}[Split, merge or swap stacks in fixed slots]
  * {name}`SlotBag.applyEdit`, {name}`SlotBag.replay`
*
  * {ref "economy-check-stack-limits-after-crafting"}[Check whether a recipe fits after merging item stacks]
  * {name}`StackBag.occupancy`, {name}`StackBag.settle`
*
  * {ref "economy-find-the-smallest-grants-that-unlock-crafting"}[Find grants that fit an inventory budget]
  * {name}`Exchange.supplies`
*
  * {ref "economy-trade-off-grants-against-crafting-steps"}[Compare crafting actions with inventory grants]
  * {name}`Exchange.supplyFrontier`
*
  * {ref "economy-compare-crafting-time-with-recipe-count"}[Minimize crafting time or recipe count under a deadline]
  * {name}`Exchange.leastCost`, {name}`Exchange.planWithin`
*
  * {ref "economy-check-for-unlimited-production"}[Check whether crafting can produce unlimited resources]
  * {name}`Exchange.audit`
*
  * {ref "finite-which-outcome-comes-first"}[Find the first outcome when restarts are possible]
  * {name}`Chain.firstOutcome`, {name}`Chain.absorb`
*
  * {ref "finite-separate-successful-runs-from-abandoned-attempts"}[Compare successful runs with all attempts]
  * {name}`Chain.passage`, {name}`Chain.hitting`, {name}`Chain.byStep`
*
  * {ref "finite-find-mixtures-beyond-two-choices"}[Find mixed strategy profiles and check deviations]
  * {name}`Contest.equilibria`, {name}`Contest.nash`
:::

# Saves and sessions
%%%
tag := "tasks-saves-and-sessions"
%%%

:::table +header
*
  * Task
  * API
*
  * {ref "systems-checkpoint-record"}[Prove the timer formula for every trace through a search limit]
  * {name}`Checkpoint.findFailure_record`, {name}`RouteResult.ExcludesThrough`, {name}`RouteResult.Spec.excludes`, {name}`System.run_record`
*
  * {ref "systems-checkpoint-diagnosis"}[Find a retry that refunds elapsed time]
  * {name}`Checkpoint.findFailure`, {name}`Checkpoint.diagnose`, {name}`Checkpoint.findFailure_clear`
*
  * {ref "systems-partial-checkpoint"}[Restore a checkpoint without refunding retry costs]
  * {name}`Checkpoint.first`, {name}`Checkpoint.system`, {name}`Checkpoint.run_record`, {name}`Checkpoint.saved_origin`
*
  * {ref "systems-settle-relationship-changes-at-scene-boundaries"}[Combine relationship changes and suppress duplicate rewards]
  * {name}`Standing.settle`, {name}`Standing.system`, {name}`Standing.signal_keys`
*
  * {ref "systems-grant-a-reward-once-and-track-re-entry"}[Distinguish first rewards, lost access and re-entry]
  * {name}`Milestone.system`, {name}`Milestone.activeKeys`, {name}`Milestone.replay_rewards`
*
  * {ref "systems-retry-a-reward-when-inventory-is-full"}[Retry blocked rewards and prevent duplicate claims]
  * {name}`Claims.system`, {name}`Claims.request`, {name}`System.run_receipts`
*
  * {ref "systems-verify-a-saved-time-trial-against-its-log"}[Verify a saved route and lap splits before resuming]
  * {name Gamelib.TimeTrial.TrialClock.snapshot}`TrialClock.snapshot`, {name Gamelib.TimeTrial.TrialClock.restore}`TrialClock.restore`
*
  * {ref "systems-read-time-trials-from-wall-timestamps"}[Exclude pauses from timestamped trial results]
  * {name}`TimeTrial.beginAt`, {name Gamelib.TimeTrial.TrialClock.read}`TrialClock.read`, {name Gamelib.TimeTrial.TrialClock.result_total}`TrialClock.result_total`
*
  * {ref "systems-merge-receipts-from-two-devices"}[Reconcile accepted runs and report conflicting scores]
  * {name}`ReceiptBook.merge`, {name}`ReceiptBook.merge_runs_iff`
*
  * {ref "systems-keep-late-results-off-the-current-panel"}[Keep late results off the current panel]
  * {name}`RemoteView.complete`, {name}`RemoteView.complete_changes_iff`
*
  * {ref "systems-resume-a-queue-after-a-restart"}[Resume interrupted requests in order]
  * {name}`Outbox.recover`, {name}`Outbox.system`, {name}`Outbox.run_tickets`
*
  * {ref "systems-retry-a-timed-out-submission"}[Retry saved submissions and ignore late replies]
  * {name}`Outbox.start`, {name}`Outbox.finish`, {name}`Outbox.resolve`
*
  * {ref "systems-count-a-submitted-run-only-once"}[Return the first accepted result on submission retries]
  * {name}`ReceiptBook.run`, {name}`ReceiptBook.Event.fresh`
*
  * {ref "systems-merge-a-batch-of-new-scores"}[Merge new scores without replaying earlier submissions]
  * {name Gamelib.Leaderboard.Index.update}`Index.update`, {name Gamelib.Leaderboard.Direction.update_eq}`Direction.update_eq`
*
  * {ref "systems-reject-backdated-submissions-during-live-play"}[Reject backdated submissions and freeze results]
  * {name}`Season.beginLedger`, {name Gamelib.Season.Ledger.ingest}`Ledger.ingest`, {name Gamelib.Season.Ledger.advance}`Ledger.advance`
*
  * {ref "systems-close-a-season-after-a-submission-grace-period"}[Close play before the submission deadline]
  * {name}`Season.accepted`, {name}`Season.settle`, {name}`Season.settled_stable`
*
  * {ref "systems-claim-a-season-reward-as-one-bundle"}[Retry a season award without partial credit]
  * {name Gamelib.Leaderboard.Index.rewards}`Index.rewards`, {name}`Claims.bundles`, {name}`Claims.bundles_rollback`
*
  * {ref "systems-budget-rank-rewards-with-ties"}[Budget prizes and overlapping bonuses]
  * {name Gamelib.Leaderboard.Index.rewardBudget}`Index.rewardBudget`, {name}`Leaderboard.grants`
*
  * {ref "systems-include-every-player-tied-at-a-cutoff"}[Include every player tied at a cutoff]
  * {name Gamelib.Leaderboard.Index.ranks}`Index.ranks`, {name Gamelib.Leaderboard.Index.rankOffset}`Index.rankOffset`
*
  * {ref "systems-reuse-a-leaderboard-across-player-queries"}[Page through standings and center the display on a player]
  * {name Gamelib.Leaderboard.Direction.higher}`Leaderboard.higher`, {name}`Leaderboard.index`, {name Gamelib.Leaderboard.Index.page}`Index.page`, {name Gamelib.Leaderboard.Index.around}`Index.around`
*
  * {ref "systems-rank-lower-times-first"}[Rank lower times or penalties in their original units]
  * {name Gamelib.Leaderboard.Direction.lower}`Leaderboard.lower`, {name}`Leaderboard.rows`, {name}`Leaderboard.view`
*
  * {ref "systems-rank-personal-bests-and-display-ties"}[Rank personal bests and show a player outside the top rows]
  * {name}`Leaderboard.rows`, {name}`Leaderboard.view`
*
  * {ref "systems-save-a-time-trial-after-the-final-lap"}[Check lap order, resume a time trial and update personal records]
  * {name}`TimeTrial.run`, {name}`TimeTrial.finish`, {name Gamelib.TimeTrial.Result.updated}`Result.updated`
*
  * {ref "systems-save-and-resume-relationship-history"}[Save relationship history and replay long campaigns]
  * {name}`Standing.Index.system`, {name Gamelib.Standing.Index.load?}`Index.load?`, {name Gamelib.Standing.Index.resume_eq}`Index.resume_eq`
*
  * {ref "systems-compare-saved-rows-with-a-trusted-checkpoint"}[Locate missing, duplicate or changed save rows]
  * {name}`TableAudit.diagnose`, {name}`Standing.Index.rebuild`
*
  * {ref "systems-check-a-save-format-for-lost-progress"}[Identify changed saves and pairs of states with identical data]
  * {name}`SaveCodec.findLoss`, {name}`SaveCodec.findCollisionIndexed`
*
  * {ref "systems-check-gameplay-after-a-partial-save"}[Detect changed gameplay after a partial save]
  * {name}`SaveCodec.firstLoss`, {name}`SaveCodec.findDrift`, {name}`Observation.findDifference`, {name}`Observation.diagnose`
*
  * {ref "systems-check-gameplay-after-a-partial-save"}[Find reloads that fix an observed difference]
  * {name}`SaveCodec.singleRepairs`, {name}`SaveCodec.repairRecord`
*
  * {ref "systems-check-saves-across-game-versions"}[Check save compatibility across releases]
  * {name}`Migration.findFailure`, {name}`Migration.resume`
*
  * {ref "modeling-recover-a-session"}[Locate the first rejected multiplayer turn]
  * {name}`Session.replayChecked`
:::

# Assets and constraints
%%%
tag := "tasks-assets-and-constraints"
%%%

## Animation and particles
%%%
tag := "tasks-animation-and-particles"
%%%

:::table +header
*
  * Task
  * API
*
  * {ref "assets-swept-contact"}[Trigger an event for contact between ticks]
  * {name}`Assembly.firstSlideContact`, {name}`Assembly.firstSlideContact_boundary`, {name}`Assembly.firstSlideContact_spec`
*
  * {ref "assets-contact-ticks"}[Find the first and last contact ticks on a slide]
  * {name}`Assembly.slideContactTicks`, {name}`Assembly.slideContactTicks_spec`, {name}`Assembly.slideFraction`
*
  * {ref "assets-closest-slide"}[Find the closest approach of two sliding parts]
  * {name}`Assembly.closestSlide`, {name}`Assembly.closestSlide_contact_iff`, {name}`Vector3.closestFraction`
*
  * {ref "assets-slide-contact"}[Prove contact between keyframes for sliding joints]
  * {name}`JointSlide`, {name}`Assembly.slideFrames`, {name}`Assembly.slideContact_iff`
*
  * {ref "assets-hand-contact"}[Find the first frame where a hand leaves a handle]
  * {name}`MountContact`, {name}`Assembly.contactIssue`, {name}`Assembly.firstContactIssue`
*
  * {ref "assets-place-a-nested-attachment-in-world-space"}[Resolve nested sockets and preserve a world pose across parents]
  * {name}`Assembly.placeAt`, {name}`Assembly.preparePlacements`, {name}`Rigid3.attach`, {name}`Rigid3.relativeTo`
*
  * {ref "assets-rotate-a-model-and-its-attachment-points"}[Sample a 3D orientation and rotate attachment offsets]
  * {name}`Rotation3.mix`, {name}`Rotation3.rotate`, {name}`Rotation3.compose`
*
  * {ref "assets-rotate-across-zero-or-keep-full-turns"}[Interpolate a heading across zero or preserve whole turns]
  * {name}`Circular.wrap`, {name}`Circular.delta`, {name}`Animation.Layer.circular`
*
  * {ref "assets-repeat-markers-after-an-intro"}[Repeat clip markers after an intro]
  * {name}`Window.loopEvents`, {name}`Window.loopEvents_append`
*
  * {ref "assets-choose-one-footstep-track-during-a-crossfade"}[Choose one marker source during a crossfade]
  * {name}`Animation.MarkerTrack.leader`, {name}`Animation.MarkerTrack.events`
*
  * {ref "assets-emit-footsteps-across-playback-updates"}[Emit clip markers across loops, cuts and skipped ticks]
  * {name}`Animation.Clip.markers`, {name}`Animation.Layer.events`
*
  * {ref "assets-reuse-a-pause-schedule-across-frames"}[Reuse a pause schedule across frames]
  * {name}`PausePlan.index`, {name}`PausePlan.Index.apply`, {name}`PausePlan.Index.nextFree`
*
  * {ref "assets-pause-selected-tracks-on-a-shared-timeline"}[Pause selected tracks across overlapping intervals]
  * {name}`PausePlan.prepare`, {name}`PausePlan.apply`
*
  * {ref "assets-switch-speeds-during-playback"}[Switch speed while retaining fractional progress]
  * {name}`PlaybackClock.change`, {name}`PlaybackClock.events`
*
  * {ref "assets-change-playback-speed"}[Change pose and marker speed together]
  * {name}`PlaybackRate.sourceAt`, {name}`PlaybackRate.events`
*
  * {ref "assets-rotate-a-model-and-its-attachment-points"}[Seek within an animation clip]
  * {name}`Animation.Clip.index`
*
  * {ref "assets-layer-a-landing-over-a-walk-cycle"}[Replay an animation layer stack]
  * {name}`Animation.prepareLayers`, {name}`Animation.Playback.poseAt`
*
  * {ref "assets-budget-overlapping-particle-effects"}[Size a particle pool and locate the first budget overrun]
  * {name}`Particle.Emitter`, {name}`Particle.peak`, {name}`Particle.firstOverload`
*
  * {ref "assets-sample-a-late-tick-in-a-looping-effect"}[Sample delayed effects after many loops]
  * {name}`Particle.loopLoadAt`
*
  * {ref "assets-count-overlapping-fractional-streams"}[Count births and expirations from repeating fractional streams]
  * {name Gamelib.Particle.Emitter.cycleBirthsBefore}`Emitter.cycleBirthsBefore`, {name Gamelib.Particle.Emitter.cycleLive}`Emitter.cycleLive`, {name}`Series.floorSum`
*
  * {ref "assets-size-a-particle-pool-for-indefinite-playback"}[Size a particle pool for indefinite playback]
  * {name}`Particle.loopPeak`, {name}`Particle.loopPeakIn`, {name}`Particle.loopWindowLoad`
*
  * {ref "assets-independent-particle-loops"}[Budget effects that start independently]
  * {name}`Particle.loopLayer`, {name}`Particle.LoopLayer.copyLimit`, {name}`Particle.LoopLayer.combined`
*
  * {ref "assets-launch-peak"}[Bound particle load during a launch window]
  * {name}`Particle.launchPeakIn`, {name}`Particle.launchCopyLimitIn`, {name}`Particle.firstLaunchOverloadIn`, {name}`Particle.LaunchPeak`
*
  * {ref "assets-launch-contributions"}[Trace an overload to its particle emitters]
  * {name}`Particle.launchContributions`, {name}`Particle.mem_launchContributions`, {name}`Particle.firstLaunchOverloadIn_total`
*
  * {ref "assets-loop-copy-limit"}[Fit synchronized effects into a particle budget]
  * {name}`Particle.loopCopyLimit`, {name}`Particle.copyCost`, {name}`Particle.loopCopyLimit_iff`
*
  * {ref "assets-diagnose-the-first-particle-overload"}[Locate the first particle budget violation and identify its sources]
  * {name}`Particle.loopOverloadReport`, {name}`Particle.loopContributions`
*
  * {ref "assets-bound-a-dense-particle-stream"}[Bound demand from dense emission before searching for a peak]
  * {name Gamelib.Particle.Emitter.liveBound}`Emitter.liveBound`, {name Gamelib.Particle.Emitter.cycleLiveBound}`Emitter.cycleLiveBound`, {name}`Particle.loopPeakBound`
*
  * {ref "assets-reduce-bursts-in-priority-order"}[Reserve minimum particle counts and trim bursts in priority order]
  * {name}`Particle.Request`, {name}`Particle.fitBursts`, {name}`Particle.fitBursts_spec`
*
  * {ref "assets-layer-a-landing-over-a-walk-cycle"}[Layer a masked animation over a loop and interrupt it]
  * {name}`Animation.prepare`, {name}`Animation.Layer`, {name}`Animation.poseAt`
:::

## Asset edits and equipment
%%%
tag := "tasks-asset-edits-and-equipment"
%%%

:::table +header
*
  * Task
  * API
*
  * {ref "assets-keep-mounted-assets-in-one-theme"}[Rank themes by the cost of unmet preferences]
  * {name}`Assembly.preferVariants`, {name}`Assembly.VariantReport`
*
  * {ref "assets-replay-the-first-use-of-an-exception"}[Replay the first use of an exception]
  * {name}`MountPlan.findWaiverUse`, {name Gamelib.MountPlan.findWaiverChange}`findWaiverChange`, {name Gamelib.MountPlan.waiverChanges}`waiverChanges`
*
  * {ref "assets-review-exceptions-across-game-states"}[Review exceptions across game states]
  * {name}`MountPlan.reviewWaivers`, {name Gamelib.MountPlan.reviewReachable}`reviewReachable`, {name Gamelib.MountPlan.activeWaivers}`activeWaivers`, {name Gamelib.MountPlan.activeReachable}`activeReachable`, {name Gamelib.MountPlan.withWaivers}`withWaivers`
*
  * {ref "assets-review-exceptions-after-an-edit"}[Review exceptions after an edit]
  * {name}`Assembly.reviewWaivers`, {name}`WaiverReview`, {name Gamelib.Assembly.reviewWaivers_minimum}`reviewWaivers_minimum`
*
  * {ref "assets-apply-an-exception-at-one-path"}[Apply an exception at one path]
  * {name}`MountWaiver`, {name}`Assembly.auditWithWaivers`, {name Gamelib.Assembly.repairWithWaivers}`repairWithWaivers`, {name Gamelib.Assembly.staleWaivers}`staleWaivers`
*
  * {ref "assets-compare-exceptions-for-one-asset"}[Compare exceptions for one asset]
  * {name}`Assembly.contentAlternatives`, {name Gamelib.Assembly.contentAlternatives_waive}`contentAlternatives_waive`
*
  * {ref "assets-explain-conflicting-rules-on-a-shared-asset"}[Explain conflicting rules on a shared asset]
  * {name}`Assembly.contentConflicts`, {name}`Assembly.contentRules`
*
  * {ref "assets-repair-a-payload-shared-by-several-paths"}[Repair a shared payload across all required paths]
  * {name}`Assembly.repairContent`, {name Gamelib.Assembly.repairContent_iff}`repairContent_iff`
*
  * {ref "assets-revise-a-shared-asset-and-check-every-required-path"}[Obtain the full assembly from a preview]
  * {name}`Assembly.AuditPlan.materialize`, {name}`Assembly.materialize_reviseMany`
*
  * {ref "assets-revise-a-shared-asset-and-check-every-required-path"}[Preview several batches against one catalog]
  * {name}`Assembly.AuditPlan.reviseMany`, {name}`Assembly.prepareAudit_reviseMany`
*
  * {ref "assets-revise-a-shared-asset-and-check-every-required-path"}[Copy a deep placement and undo the copy]
  * {name}`Assembly.AuditPlan.forkAt`, {name}`Assembly.prepareAudit_forkAt`, {name}`Assembly.AuditPlan.forkAt_undo`
*
  * {ref "assets-revise-a-shared-asset-and-check-every-required-path"}[Change one placement while retaining the original root]
  * {name}`Assembly.forkAt`, {name}`ForkIssue`, {name}`Assembly.forkAt_preserves`, {name}`Assembly.forkAt_shared`, {name}`Assembly.forkAt_ids`
*
  * {ref "assets-revise-a-shared-asset-and-check-every-required-path"}[Apply several content edits and reject inconsistent replacements]
  * {name}`Assembly.reviseMany`, {name}`ContentEdit`, {name}`RevisionIssue`
*
  * {ref "assets-replace-parts-and-rewire-mounts"}[Chain layout previews and undo a patch]
  * {name}`Assembly.AuditPlan.previewPatch`, {name}`Assembly.AuditPlan.previewPatchFrom`, {name}`Assembly.AuditPlan.previewPatch_undo`
*
  * {ref "assets-replace-parts-and-rewire-mounts"}[Reuse a source index across layout changes]
  * {name}`Assembly.Index.partDiff`, {name}`Assembly.Index.patchConflicts`, {name}`Assembly.AuditPlan.applyPatch`, {name}`Assembly.AuditPlan.applyPatchFrom`
*
  * {ref "assets-replace-parts-and-rewire-mounts"}[Replace parts and rewire mounts]
  * {name}`Assembly.partDiff`, {name}`Assembly.applyPatch`, {name}`PartEdit`, {name}`PatchIssue`
*
  * {ref "assets-merge-fields-inside-an-asset"}[Merge edits to individual asset fields]
  * {name}`Assembly.mergeChangesWith`, {name}`Assembly.mergeField`, {name}`Visual.mergeFields?`
*
  * {ref "audio-merge-clip-and-mix-edits"}[Merge edits to audio fields]
  * {name}`Audio.mergeFields?`
*
  * {ref "assets-merge-independent-assembly-changes"}[Merge independent changes to parts and mount slots]
  * {name}`Assembly.mergeChanges`, {name}`MergeIssue`, {name}`MergeConflict`
*
  * {ref "assets-replace-parts-and-rewire-mounts"}[Check a patch against a changed assembly]
  * {name}`Assembly.patchConflicts`, {name}`Assembly.applyPatchFrom`, {name}`ReplayIssue`
*
  * {ref "assets-revise-a-shared-asset-and-check-every-required-path"}[Compare large catalogs or undo a preview]
  * {name}`Assembly.contentDiffIndexed`, {name}`Assembly.AuditPlan.contentDiff`, {name}`Assembly.AuditPlan.reviseMany_undo`
*
  * {ref "assets-revise-a-shared-asset-and-check-every-required-path"}[Replay or undo changes to shared asset content]
  * {name}`Assembly.contentDiff`, {name Gamelib.Assembly.reviseMany_replay}`reviseMany_replay`, {name Gamelib.Assembly.reviseMany_undo}`reviseMany_undo`
*
  * {ref "assets-revise-a-shared-asset-and-check-every-required-path"}[Verify batch order independence and repeated application]
  * {name}`Assembly.reviseMany_iff`, {name Gamelib.Assembly.reviseMany_congr}`reviseMany_congr`, {name Gamelib.Assembly.reviseMany_idempotent}`reviseMany_idempotent`
*
  * {ref "assets-revise-a-shared-asset-and-check-every-required-path"}[Revise a shared asset and check every required path]
  * {name}`Assembly.reviseAt`, {name}`Assembly.editContent`, {name}`Assembly.mapContent`
*
  * {ref "assets-find-the-minimum-live-budget"}[Find the minimum budget or bound it after a cutoff]
  * {name}`VariantPlan.minimumBudget`, {name}`VariantPlan.minimumBudget_spec`
*
  * {ref "assets-budget-for-every-player-branch"}[Reserve enough for every playable theme change]
  * {name}`VariantPlan.budgetStrategy`, {name}`VariantPlan.budgetDisplay`
*
  * {ref "assets-choose-a-theme-before-the-next-player-input"}[Choose a theme before seeing the player’s next move]
  * {name}`VariantPlan.strategy`, {name}`VariantPlan.display`
*
  * {ref "assets-choose-the-cheapest-theme-sequence"}[Minimize theme changes and visit costs over a recording]
  * {name}`VariantPlan.minimize`, {name}`VariantPlan.Pricing`
*
  * {ref "assets-keep-a-theme-consistent-across-a-replay"}[Find a replay that requires an unauthorized theme change]
  * {name}`Assembly.viableVariants`, {name}`VariantPlan.findConflict`
*
  * {ref "assets-keep-mounted-assets-in-one-theme"}[Keep mounted assets in one theme]
  * {name}`Assembly.matchVariants`, {name}`VariantMatch`
*
  * {ref "assets-add-delays-along-a-mount-path"}[Check large catalogs for duplicates, missing links and cycles]
  * {name}`Assembly.issuesIndexed`, {name}`Assembly.issuesIndexed_eq`
*
  * {ref "assets-add-delays-along-a-mount-path"}[Audit payload variants with one structural check]
  * {name}`Assembly.prepareAudit`, {name}`Assembly.AuditPlan.mapContent`, {name}`Assembly.AuditPlan.audit`
*
  * {ref "assets-add-delays-along-a-mount-path"}[Reuse part and slot lookups across paths]
  * {name}`Assembly.index`, {name}`Assembly.Index.resolve`, {name}`Assembly.index_foldPath`
*
  * {ref "assets-add-delays-along-a-mount-path"}[Add delays along a mount path]
  * {name}`Assembly.foldPath`, {name}`PathFailure`
*
  * {ref "assets-check-inherited-opacity-along-a-mount-path"}[Check inherited opacity along a mount path]
  * {name}`Assembly.lineage`, {name}`Assembly.opacityAt`, {name}`Assembly.checkOpacity`
*
  * {ref "assets-check-a-character-and-its-mounted-assets"}[Check mounted assets, palettes and allowed slots]
  * {name}`Assembly.audit`, {name}`VisualRule`
*
  * {ref "assets-check-a-carried-item-across-game-states"}[Check attachment and appearance changes across game states]
  * {name}`MountPlan.findIssue`, {name}`MountPlan.fullAudit`, {name}`Assembly.auditChange`
*
  * {ref "assets-detect-duplicated-or-lost-attachments"}[Detect lost or duplicated attachments]
  * {name}`MountPlan.attachmentLedger`, {name}`MountPlan.ledger`
*
  * {ref "assets-check-inventory-across-several-characters"}[Verify handoffs and required owners]
  * {name}`MountPlan.attachmentAudit`, {name}`MountPlan.ownerAudit`
*
  * {ref "assets-check-the-destination-slot-of-a-move"}[Verify recorded moves between slots]
  * {name}`MountPlan.placementAudit`, {name}`MountPlan.placementLedger`
*
  * {ref "assets-move-a-container-with-its-contents"}[Move a container with all nested items]
  * {name}`MountPlan.relocationAudit`, {name}`Relocation.check`
*
  * {ref "assets-mix-moves-with-grants-and-consumption"}[Mix container moves, grants and consumption]
  * {name}`MountPlan.editAudit`, {name}`PlacementEdit.check`
*
  * {ref "assets-check-joins-and-departures-during-a-handoff"}[Check party changes and equipment together]
  * {name}`MountPlan.rosterAudit`, {name}`RosterEdit.check`
*
  * {ref "assets-bring-equipment-into-and-out-of-the-party"}[Declare equipment on arrival or departure]
  * {name}`Loadout`, {name}`RosterEdit.joinWith`, {name}`RosterEdit.leaveWith`
:::

## Catalog selection and budgets
%%%
tag := "tasks-catalog-selection-and-budgets"
%%%

:::table +header
*
  * Task
  * API
*
  * {ref "assets-require-a-matching-asset-in-either-hand"}[Count matching slots or distinct asset IDs across alternatives]
  * {name}`MountQuota`, {name}`Assembly.auditQuotas`, {name}`Assembly.explainQuota`
*
  * {ref "assets-check-details-under-every-matching-mount"}[Check details under every matching mount]
  * {name}`MountGroup`, {name}`Assembly.auditGroups`
*
  * {ref "assets-break-preference-ties-across-layouts"}[Break preference ties across layouts]
  * {name}`AssetPlan.repairLayouts`, {name}`AssetPlan.repairRebuild`
*
  * {ref "assets-minimize-penalties-for-unmet-assembly-rules"}[Minimize penalties for unmet assembly rules]
  * {name}`AssetPlan.repairTree`, {name Gamelib.AssetPlan.TreeRules.accepts}`TreeRules.accepts`, {name Gamelib.AssetPlan.Hierarchy.bindings}`Hierarchy.bindings`
*
  * {ref "assets-audit-tree-rule"}[Check a nested rule across alternative layouts]
  * {name}`AssetPlan.auditTreeRule`, {name}`AssetPlan.TreeAudit`, {name}`AssetPlan.AdmittedTree`
*
  * {ref "assets-explain-tree-rule"}[Find which constraints force a nested rule to pass or fail]
  * {name}`AssetPlan.explainTreeRule`, {name}`AssetPlan.explainTreeRule_spec`
*
  * {ref "assets-minimum-tree-explanation"}[Choose a shortest or lowest-cost explanation]
  * {name}`AssetPlan.minimumTreeExplanation`, {name}`AssetPlan.minimumTreeExplanation_spec`
*
  * {ref "assets-enforce-tree-rule"}[Enforce a rule while preserving selected loadouts]
  * {name}`AssetPlan.enforceTreeRule`, {name}`AssetPlan.EnforcesTreeRule`, {name}`AssetPlan.enforceTreeRule_spec`
*
  * {ref "assets-compare-tree-rules"}[Compare all permitted assemblies before and after a change]
  * {name}`AssetPlan.compareTreeRules`, {name}`AssetPlan.TreeRuleChange`, {name}`AssetPlan.compareTreeRules_spec`
*
  * {ref "assets-tree-case-examples"}[Preview each loadout after a rule change]
  * {name}`AssetPlan.treeCaseExamples`, {name}`AssetPlan.treeCaseExamples_spec`
*
  * {ref "assets-diagnose-enforcement"}[Diagnose a failed rule change and isolate conflicting loadouts]
  * {name}`AssetPlan.diagnoseEnforcement`, {name}`AssetPlan.EnforcementDiagnosis`, {name}`AssetPlan.CanEnforce`
*
  * {ref "assets-isolate-conflicting-assembly-rules"}[Isolate conflicting assembly rules]
  * {name}`AssetPlan.TreeRules`, {name}`AssetPlan.diagnoseTree`
*
  * {ref "assets-select-catalog-parts-with-relative-mount-rules"}[Select catalog parts with relative mount rules]
  * {name}`AssetPlan.minimizeGroupedTree`, {name}`AssetPlan.screenLayout`, {name}`AssetPlan.groupLimits`, {name Gamelib.AssetPlan.Hierarchy.acceptsGroups}`Hierarchy.acceptsGroups`, {name Gamelib.AssetPlan.Hierarchy.auditSourceGroups}`Hierarchy.auditSourceGroups`
*
  * {ref "assets-compare-mounted-assets"}[Compare IDs and visual properties across mounted parts]
  * {name}`Assembly.auditPairs`, {name}`MountPair.allPairs`
*
  * {ref "assets-skip-layouts-the-catalog-cannot-fill"}[Skip layouts the catalog cannot fill]
  * {name}`AssetPlan.canAssign`, {name}`AssetPlan.feasibleLayouts`
*
  * {ref "assets-limit-paths-during-generation"}[Limit paths during generation]
  * {name}`AssetPlan.pathLayoutsWithin`, {name}`AssetPlan.pathLayoutsWhere`
*
  * {ref "assets-choose-optional-branches"}[Choose optional branches]
  * {name}`AssetPlan.completePaths`, {name}`AssetPlan.pathLayouts`
*
  * {ref "assets-optimize-nested-assets-under-a-budget"}[Optimize nested assets under a budget]
  * {name}`AssetPlan.minimizeTree`, {name}`AssetPlan.minimizeTrees`
*
  * {ref "assets-assemble-nested-assets"}[Mount nested assets with independent children]
  * {name}`AssetPlan.assembleTree`
*
  * {ref "assets-check-a-supplied-assembly-against-the-plan"}[Check supplied paths, links and source data against a catalog]
  * {name}`AssetPlan.auditTree`
*
  * {ref "assets-audit-loadouts"}[Check a visual rule across all allowed loadouts]
  * {name}`AssetPlan.auditRule`, {name}`AssetPlan.RuleAudit`, {name}`AssetPlan.Admitted`
*
  * {ref "assets-select-compatible-assets-from-a-catalog"}[Select compatible assets and isolate conflicting slots]
  * {name}`AssetPlan.select`, {name}`AssetPlan.viableIds`, {name}`AssetPlan.assemble`
*
  * {ref "assets-count-audit"}[Check a quota against several other quotas]
  * {name}`Assignment.CountRule.auditCounts`, {name}`Assignment.CountAudit`, {name}`Assignment.countProfiles`
*
  * {ref "assets-compatible-count-audit"}[Check a quota with incompatible items]
  * {name}`Assignment.CountRule.auditCompatibleCounts`, {name}`Assignment.compatibleCountProfiles`
*
  * {ref "assets-count-where"}[Audit a quota after checking the full selection]
  * {name}`Assignment.CountRule.auditCountsWhere`, {name}`Assignment.solveCountedExcept`
*
  * {ref "assets-select-assets-under-a-shared-quota"}[Select assets and diagnose conflicting quotas]
  * {name}`AssetPlan.diagnoseCounts`, {name}`AssetPlan.assembleCounted`, {name}`AssetPlan.assembleWhere`, {name}`Assignment.solveCounted`, {name}`Assignment.solveWhere`, {name}`Assignment.CountRule.impliedBy`
*
  * {ref "assets-identify-conflicting-asset-rules"}[Isolate conflicting asset requirements]
  * {name}`AssetPlan.diagnose`, {name}`AssetPlan.constrain`
*
  * {ref "assets-charge-for-blocks-and-tiers"}[Charge for blocks and tiers]
  * {name}`Charge`, {name}`Assignment.repairLimitsWith`, {name}`AssetPlan.repairLimitsWith`
*
  * {ref "assets-price-the-smallest-budget-increases"}[Price the smallest budget increases]
  * {name}`Assignment.repairLimits`, {name}`AssetPlan.repairLimits`, {name}`Assignment.Objective.overages`
*
  * {ref "assets-isolate-conflicting-budgets"}[Isolate conflicting budgets]
  * {name}`Assignment.diagnoseLimits`, {name}`AssetPlan.diagnoseLimits`
*
  * {ref "assets-compare-the-cost-of-slot-alternatives"}[Inspect complete selections for each alternative]
  * {name}`AssetPlan.assembliesById`, {name}`AssetPlan.classifyMinimum`, {name}`Assignment.solutionsByKey`
*
  * {ref "assets-compare-the-cost-of-slot-alternatives"}[Compare the cost of slot alternatives]
  * {name}`AssetPlan.minimumById`, {name}`AssetPlan.optimalIds`, {name}`Assignment.minimumByKey`, {name}`Assignment.cheapestKeys`
*
  * {ref "assets-keep-several-budgets-while-minimizing-delay"}[Keep several budgets while minimizing delay]
  * {name}`Assignment.Limit`, {name}`Assignment.minimizeWithin`, {name}`AssetPlan.minimizeWithin`
*
  * {ref "assets-charge-once-for-shared-resources"}[Limit or price distinct resources]
  * {name}`Assignment.Limit.distinct`, {name}`Assignment.Objective.shared`, {name}`Assignment.sharedKeys`, {name}`Assignment.forcedKeys`
*
  * {ref "assets-combine-mounting-costs-and-quotas"}[Combine mounting costs and quotas]
  * {name}`AssetPlan.minimizeWith`, {name}`Assignment.minimizeWith`, {name}`Assignment.Objective`
*
  * {ref "assets-select-assets-under-a-shared-quota"}[Price each missing or extra unit]
  * {name}`AssetPlan.balanceCounts`, {name}`Assignment.CountCost`, {name}`Assignment.balanceCounts`
*
  * {ref "assets-select-assets-under-a-shared-quota"}[Minimize the cost of missed quotas]
  * {name}`AssetPlan.repairCounts`, {name}`Assignment.repairCounts`
*
  * {ref "assets-identify-conflicting-asset-rules"}[Minimize the cost of unmet asset rules]
  * {name}`AssetPlan.repair`, {name}`Preference.minimize`
*
  * {ref "assets-compare-replacement-and-removal-costs"}[Compare replacement and removal costs]
  * {name}`AssetPlan.rebuildLayouts`, {name Gamelib.AssetPlan.Hierarchy.editCost}`Hierarchy.editCost`
*
  * {ref "assets-rebuild-under-a-budget"}[Rebuild under a budget]
  * {name}`AssetPlan.rebuildWithin`, {name Gamelib.AssetPlan.Hierarchy.changeCost}`Hierarchy.changeCost`
*
  * {ref "assets-rebuild-a-costume-after-a-rule-change"}[Minimize asset replacements after a rule change]
  * {name}`AssetPlan.prefer`, {name}`AssetPlan.rebuild`
*
  * {ref "modeling-check-whether-a-design-choice-is-forced"}[Check for forced choices or find two distinct solutions]
  * {name}`Assignment.support`, {name}`Assignment.classifyBy`, {name}`Assignment.classifyMinimumBy`, {name}`Assignment.optimalSupport`
*
  * {ref "modeling-explain-the-cost-of-combined-requests"}[Explain the cost of combined requests]
  * {name}`Assignment.requestCost`, {name}`Assignment.compareCosts`, {name}`Assignment.compareWithin`, {name}`AssetPlan.requestCost`
*
  * {ref "modeling-isolate-conflicting-design-requests"}[Diagnose a combination of design requests]
  * {name}`Assignment.diagnose`, {name}`Booking.routePinned`
*
  * {ref "modeling-minimize-the-cost-of-unmet-preferences"}[Find the least costly preferences to relax]
  * {name}`Assignment.repair`, {name}`Assignment.repairWithin`
:::

# Loading and scene transitions
%%%
tag := "tasks-loading-and-scene-transitions"
%%%

:::table +header
*
  * Task
  * API
*
  * {ref "transitions-schedule-a-cut-under-audio-and-memory-limits"}[Schedule a cut under audio and memory limits]
  * {name}`LoadBudget.transitionRule`, {name}`TransitionRule.Resources.plan?`
*
  * {ref "transitions-minimize-peak-memory-across-loading-windows"}[Minimize peak memory across loading windows]
  * {name}`Assignment.Objective.peakShared`, {name}`Capacity.peakBy`, {name}`Capacity.peakTimeBy`, {name}`Capacity.sharedOverloadWindows`
*
  * {ref "transitions-minimize-cumulative-memory-under-a-peak-limit"}[Minimize cumulative memory under a peak limit]
  * {name}`Assignment.Objective.totalShared`, {name}`Capacity.integralBy`
*
  * {ref "transitions-choose-between-keeping-and-reloading-an-asset"}[Choose between keeping and reloading an asset]
  * {name}`Assignment.Objective.acquisitions`, {name}`Capacity.acquisitionCost`
*
  * {ref "transitions-carry-assets-across-a-scene-transition"}[Carry assets across a scene transition]
  * {name}`Capacity.acquisitionsFrom`, {name}`Capacity.releasesFrom`, {name}`Assignment.Objective.acquisitionsFrom`
*
  * {ref "transitions-limit-loading-costs-across-consecutive-ticks"}[Limit loading costs across consecutive ticks]
  * {name}`Capacity.acquisitionWindows`, {name}`Assignment.Objective.peakAcquisitions`
*
  * {ref "transitions-keep-a-rolling-budget-across-scene-transitions"}[Keep a rolling budget across scene transitions]
  * {name}`LoadBudget.advance`, {name}`Assignment.Objective.peakAcquisitionsWithHistory`
*
  * {ref "transitions-resume-a-schedule-and-find-its-remaining-peak"}[Resume a schedule and find its remaining peak]
  * {name}`Booking.suffixAt`, {name}`Capacity.peakAfter`, {name}`Capacity.peakTimeAfter`
*
  * {ref "transitions-find-the-earliest-affordable-transition"}[Find the earliest affordable transition]
  * {name}`LoadBudget.earliestTransition`, {name}`Threshold.firstBetween?`
*
  * {ref "transitions-carry-loops-across-a-scene-change"}[Carry sound, visual effects and haptics across a cut]
  * {name}`LoopScene.handoff`, {name}`LoopScene.handoff_minimal`, {name}`System.withLoopScenes`
*
  * {ref "transitions-find-a-cut-that-fits-graphics-audio-and-cue-timing"}[Find a cut that fits graphics, audio and cue timing]
  * {name}`LoadBudget.transitionRule`, {name}`TransitionRule.all`, {name}`TransitionRule.resolve`
*
  * {ref "transitions-allow-for-a-delayed-scene-change"}[Allow for a delayed scene change]
  * {name}`TransitionRule.firstFailure?`, {name}`TransitionRule.tolerate`, {name}`TransitionRule.longestWindow?`
*
  * {ref "transitions-minimize-the-cost-of-missed-transition-cues"}[Minimize the cost of missed transition cues]
  * {name}`TransitionRule.prefer`, {name}`TransitionRule.tradeoffs`, {name}`TransitionRule.withinPenalty`
*
  * {ref "transitions-reserve-memory-while-waiting-for-a-beat"}[Reserve memory while waiting for a beat]
  * {name}`Capacity.roomFor`, {name}`TransitionRule.storedPlan?`, {name}`TransitionRule.Plan.reserve`
*
  * {ref "transitions-query-one-calendar-at-many-ticks"}[Query active tasks at many ticks]
  * {name}`Capacity.index`, {name}`BookingIndex.lookup`
*
  * {ref "transitions-keep-a-musical-cut-within-the-resource-budget"}[Keep a musical cut within the resource budget]
  * {name Gamelib.TransitionRule.Resources.cutRule}`Resources.cutRule`, {name Gamelib.TransitionRule.Resources.planOnGrid?}`Resources.planOnGrid?`, {name Gamelib.TransitionRule.Resources.minimumHoldOnGrid?}`Resources.minimumHoldOnGrid?`, {name Gamelib.TransitionRule.Resources.minimumLimitOnGrid?}`Resources.minimumLimitOnGrid?`, {name Gamelib.TransitionRule.Resources.frontierOnGrid}`Resources.frontierOnGrid`
*
  * {ref "transitions-budget-all-three-transition-phases"}[Budget all three transition phases]
  * {name}`TransitionRule.Resources.plan?`, {name Gamelib.TransitionRule.Resources.bookings}`Resources.bookings`, {name Gamelib.TransitionRule.Resources.requiredLimit}`Resources.requiredLimit`, {name Gamelib.TransitionRule.Resources.peakReport}`Resources.peakReport`, {name Gamelib.TransitionRule.Resources.minimumLimit?}`Resources.minimumLimit?`
:::

# Controls and focus
%%%
tag := "tasks-controls-and-focus"
%%%

:::table +header
*
  * Task
  * API
*
  * {ref "controls-turn-analog-readings-into-button-presses"}[Turn analog readings into button presses]
  * {name}`Analog.Axis.read`, {name}`Analog.Gate.active`, {name}`Analog.system`
*
  * {ref "controls-read-a-stick-with-a-circular-dead-zone"}[Read a stick with a circular dead zone]
  * {name}`Analog.Stick.read`, {name Gamelib.Analog.Stick.heading}`Stick.heading`, {name Gamelib.Analog.Stick.level}`Stick.level`
*
  * {ref "controls-keep-a-menu-direction-near-a-sector-boundary"}[Keep a menu direction near a sector boundary]
  * {name}`Analog.Stick.system`, {name Gamelib.Analog.Stick.next}`Stick.next`, {name Gamelib.Analog.Stick.next_zero}`Stick.next_zero`
*
  * {ref "controls-fit-a-direction-margin-to-recorded-inputs"}[Fit a direction margin to recorded inputs]
  * {name Gamelib.Analog.Stick.limits}`Stick.limits`, {name Gamelib.Analog.Stick.tune}`Stick.tune`, {name Gamelib.Analog.Stick.closest}`Stick.closest`
*
  * {ref "controls-distinguish-a-tap-from-a-held-button"}[Distinguish a tap from a held button]
  * {name}`Hold.system`, {name}`Hold.between`, {name}`System.pipe`
*
  * {ref "controls-hold-to-confirm-a-menu-action"}[Hold to confirm a menu action]
  * {name}`HoldConfirm.system`, {name}`HoldConfirm.panelFrame`, {name}`Panel.hit`
*
  * {ref "controls-schedule-a-segmented-hold-indicator"}[Schedule a segmented hold indicator]
  * {name}`HoldConfirm.indicator`, {name}`Hold.filled`, {name}`Hold.nextSample`
*
  * {ref "controls-route-a-hold-to-sound-animation-and-vibration"}[Route a hold to sound, animation and vibration]
  * {name}`System.withLoops`, {name}`LoopCommand.select`, {name}`System.withLoops_play`
*
  * {ref "controls-stop-the-charging-sound-before-confirmation"}[Order loop commands around game signals]
  * {name}`System.withLoop`, {name}`System.withLoop_events`, {name}`System.withLoop_commands`, {name}`System.runFrom_filterMap`
*
  * {ref "controls-stop-a-loop-when-a-hold-ends"}[Stop a loop on release, cancellation or handoff]
  * {name}`System.trackLoop`, {name}`System.auditLoop`, {name}`LoopCommand.step`
*
  * {ref "controls-handle-a-rejected-confirmation"}[Handle a rejected confirmation]
  * {name}`System.pipe_withFeedback_endpoint`, {name}`HoldConfirm.no_retry`
*
  * {ref "controls-isolate-one-key-in-a-recording"}[Isolate one key in a recording]
  * {name}`Hold.isolateInput`, {name}`Hold.isolate_run`, {name}`System.runFrom_project`
*
  * {ref "controls-fit-hold-delays-and-repeat-periods"}[Fit hold delays and repeat periods]
  * {name}`Hold.Trial.limit`, {name}`Hold.tune`, {name}`Hold.observed`
*
  * {ref "controls-fit-a-shared-delay-and-period-together"}[Fit a shared delay and period together]
  * {name}`Hold.tuneRepeating`, {name}`Hold.schedule`
*
  * {ref "controls-constrain-a-repeating-event-by-its-deadlines"}[Constrain a repeating event by its deadlines]
  * {name}`Cadence.Schedule.fit`, {name Gamelib.Cadence.Schedule.periods}`Schedule.periods`, {name Gamelib.Cadence.Schedule.delays}`Schedule.delays`
*
  * {ref "controls-wait-for-a-second-tap"}[Wait for a second tap]
  * {name}`DoubleTap.system`, {name}`DoubleTap.replay_count`
*
  * {ref "controls-inspect-pending-taps-for-one-key"}[Inspect pending taps for one key]
  * {name}`DoubleTap.isolate_replay`, {name}`DoubleTap.isolate_run`
*
  * {ref "controls-remove-intermediate-ticks-from-a-replay"}[Remove intermediate ticks from a replay]
  * {name}`DoubleTap.compact`, {name Gamelib.DoubleTap.compactFrom_eq}`compactFrom_eq`, {name Gamelib.DoubleTap.replay_compact}`replay_compact`
*
  * {ref "controls-fit-a-double-tap-gap-and-a-single-tap-deadline"}[Fit double-tap gaps and single-tap deadlines]
  * {name}`DoubleTap.tune`, {name}`DoubleTap.tune_spec`
*
  * {ref "controls-choose-which-taps-form-a-double"}[Choose which taps form a double]
  * {name}`DoubleTap.Group.trialsFor`, {name Gamelib.DoubleTap.Group.forecast}`Group.forecast`, {name Gamelib.DoubleTap.Group.tune_forecast}`Group.tune_forecast`
*
  * {ref "controls-check-press-durations-against-a-tap-sequence"}[Check press durations against a tap sequence]
  * {name}`DoubleTap.Group.recording`, {name Gamelib.DoubleTap.Group.recording_iff}`Group.recording_iff`
*
  * {ref "controls-replay-overlapping-keys"}[Replay overlapping keys and check event order]
  * {name}`DoubleTap.KeyTrack.audit`, {name Gamelib.DoubleTap.KeyTrack.compare}`KeyTrack.compare`, {name}`TraceDiff.find`
*
  * {ref "controls-fit-and-verify-overlapping-keys"}[Fit and verify overlapping keys]
  * {name}`DoubleTap.KeyTrack.fit`, {name Gamelib.DoubleTap.KeyTrack.fit_exists_iff}`fit_exists_iff`, {name Gamelib.DoubleTap.KeyTrack.fit_iff}`fit_iff`, {name Gamelib.DoubleTap.KeyTrack.play_track}`play_track`
*
  * {ref "controls-buffer-an-action-until-it-becomes-available"}[Buffer an action until it becomes available]
  * {name}`InputBuffer.system`, {name}`InputBuffer.replay_correct`
*
  * {ref "controls-tune-a-buffer-without-changing-a-replay"}[Tune a buffer without changing a replay]
  * {name}`InputBuffer.profile`, {name}`InputBuffer.Bounds.combine`
*
  * {ref "controls-resolve-conflicts-between-buffer-recordings"}[Resolve conflicts between buffer recordings]
  * {name}`InputBuffer.Bounds.tune`, {name}`Band.fit`
*
  * {ref "controls-rebind-controls-across-contexts"}[Rebind keys across contexts with minimum changes]
  * {name}`Keymap.rebind`, {name}`Keymap.missing`
*
  * {ref "controls-reduce-the-number-of-physical-controls"}[Minimize distinct physical controls]
  * {name}`Keymap.compact`, {name}`Keymap.compact_covers`
*
  * {ref "controls-replay-the-same-actions-after-rebinding"}[Migrate a recorded replay between input layouts]
  * {name}`Binding.remap`, {name}`Binding.controller`
*
  * {ref "controls-minimize-effort-across-a-replay"}[Minimize replay effort and forbid key transitions]
  * {name}`Binding.remapCheapest`, {name}`Assignment.cheapestPath`
*
  * {ref "controls-find-actions-blocked-by-input-restrictions"}[Find actions blocked by input restrictions]
  * {name}`Binding.findPolicyGap`, {name}`Binding.effortPolicy`
*
  * {ref "controls-choose-controls-during-live-play"}[Choose controls without future inputs]
  * {name}`Binding.live`, {name}`ResponseGame.synthesize`, {name}`ResponseGame.reply`
*
  * {ref "controls-explain-why-live-controls-fail"}[Explain a failed live controller]
  * {name}`ResponseGame.challenges`, {name}`ResponseGame.impossible_iff`
*
  * {ref "controls-find-an-action-lost-after-rebinding"}[Find a shortest replay lost after rebinding]
  * {name}`Binding.findGap`
*
  * {ref "controls-find-unreachable-handler-regions"}[Find unreachable handler regions]
  * {name}`RegionWidget.branchPoints`, {name}`RegionWidget.sourceBranches`, {name}`RegionPanel.prune`
*
  * {ref "controls-find-the-first-screen-with-an-undersized-target"}[Find the first screen with an undersized target]
  * {name}`RegionPanel.findPointerGap`, {name}`Panel.pointerGapTest`
*
  * {ref "controls-reproduce-a-blocked-button-at-a-fixed-position"}[Reproduce the first screen that breaks a fixed target]
  * {name}`RegionPanel.areaIssue`, {name}`RegionPanel.findAreaIssue`, {name}`AreaReport`
*
  * {ref "controls-measure-a-button-across-reachable-screens"}[Measure a fixed target after every pointer replay]
  * {name}`RegionPanel.largestReachableArea`
*
  * {ref "controls-keep-a-button-usable-at-the-same-position"}[Keep one hit area across layouts and states]
  * {name}`PointerTarget.sharedArea`, {name}`PointerTarget.largestSharedArea`
*
  * {ref "controls-measure-the-largest-usable-button"}[Measure the largest usable button]
  * {name}`Panel.largestActionArea`, {name}`RegionPanel.largestActionArea`, {name}`Rect.largestRegionPatch`, {name}`Threshold.greatest?`, {name}`Threshold.greatestAmong?`
*
  * {ref "controls-pointer-availability"}[Find a missing binding or a wrong response at a specific pixel]
  * {name}`Panel.findPointerMismatch`, {name}`Panel.diagnosePointerMismatch`, {name}`Panel.firstPointerMismatch`, {name}`Panel.PointerConsistent`, {name}`Panel.PointerCover.findPointerMismatch_sound`, {name}`Panel.clickOutcome`, {name}`Panel.diagnoseClickMismatch`
*
  * {ref "controls-pointer-availability"}[Find a game action with no clickable point or a click the game rejects]
  * {name}`Panel.pointerFor`, {name}`Panel.pointerMismatch`, {name}`Panel.HasPointer`, {name}`Panel.PointerCover.pointerMismatch_sound`
*
  * {ref "controls-sample-rectangular-controls-at-their-edges"}[Check a hit area across neighboring regions]
  * {name}`RegionPanel.actionArea`, {name}`RegionPanel.actionWorks`, {name}`Rect.findRegionPatch`
*
  * {ref "modeling-find-the-first-failing-pixel"}[Locate the first failure in row order]
  * {name}`Rect.firstRegionIssue`, {name}`Rect.firstRegionIssue_spec`
*
  * {ref "controls-sample-rectangular-controls-at-their-edges"}[Sample rectangular controls at their edges]
  * {name}`RegionPanel.pointerInputs`, {name}`RegionPanel.findPointerIssue`, {name}`Rect.samplePoints`, {name}`Rect.sampleCount`, {name}`Rect.sampleAxes`
*
  * {ref "layout-place-widgets-inside-a-safe-area"}[Place widgets and check screen margins]
  * {name}`Rect.inset`, {name}`FrameSpec.place`, {name}`FrameSpec.minimum`, {name}`Panel.outsideSafe`
*
  * {ref "layout-choose-paths-for-moving-notices"}[Choose paths that keep moving notices apart]
  * {name}`MovingLayout.place`, {name}`MovingLayout.collisionRuns`, {name}`MovingLayout.unsafeRuns`
*
  * {ref "layout-place-timed-notices-without-overlap"}[Place timed notices without shared pixels]
  * {name}`TimedLayout.place`, {name}`TimedLayout.check`, {name}`TimedLayout.collision?`
*
  * {ref "layout-stack-notices-or-menu-buttons"}[Stack notices or buttons and fit the largest permitted gap]
  * {name}`StackLayout.place`, {name}`StackLayout.required`, {name}`StackLayout.fitGap`
*
  * {ref "layout-page-through-a-list-and-keep-the-preferred-slot"}[Turn pages and preserve selection after resizing]
  * {name}`Pager.rows`, {name}`Pager.select`, {name}`Pager.address`, {name}`StackLayout.pager`
*
  * {ref "layout-restore-selection-after-sorting-or-filtering"}[Restore a saved selection or report duplicate IDs]
  * {name}`Pager.locate`, {name}`Pager.Location`
*
  * {ref "layout-scroll-to-a-focused-control"}[Scroll to a focused control and translate pointer input]
  * {name}`ScrollView.reveal`, {name}`Panel.revealFocus`, {name}`Panel.scrolled`
*
  * {ref "layout-keep-a-focused-row-clear-of-fixed-overlays"}[Keep a focused row and its hint clear of overlays]
  * {name}`Panel.focusFrame`, {name}`Panel.revealFocusClear`, {name}`ScrollView.revealClear`
*
  * {ref "layout-find-the-shortest-focus-replay-that-leaves-a-control-obscured"}[Reproduce an obscured focus target after controller input]
  * {name}`FocusScroll.findIssue`, {name}`FocusScroll.diagnose`, {name}`FocusScroll.resolve`
*
  * {ref "layout-set-a-scroll-speed-for-a-focus-deadline"}[Set a scroll speed for a focus deadline]
  * {name}`FocusScroll.motion`, {name}`FocusScroll.arrival`, {name}`FocusScroll.minimumSpeed`, {name}`ScrollMotion.atTick`
*
  * {ref "layout-replay-interrupted-scrolling"}[Replay rapid focus changes and locate missed deadlines]
  * {name}`FocusScroll.playback`, {name}`FocusScroll.firstFault`, {name}`FocusScroll.findMiss`
*
  * {ref "layout-fit-one-scroll-speed-to-several-recordings"}[Fit one scroll speed to several recordings]
  * {name}`FocusScroll.fitSpeed`, {name}`FocusScroll.PassesAll`
*
  * {ref "controls-find-the-shortest-drag-sequence-that-blocks-a-target"}[Reproduce a blocked drag after a sequence of placements]
  * {name}`DragDrop.findIssue`, {name}`DragDrop.gestures_replay`
*
  * {ref "controls-check-the-usable-area-of-a-drag"}[Verify minimum press and release areas for a drag]
  * {name}`DragDrop.findAreas`, {name}`DragDrop.findAreas_actions`
*
  * {ref "controls-drag-an-item-onto-a-slot"}[Capture one pointer and replay accepted drops]
  * {name}`DragDrop.step`, {name}`DragDrop.actions_spec`
*
  * {ref "controls-search-every-pointer-position"}[Search every pointer position across changing screens]
  * {name}`Panel.pointerInputs`, {name}`Panel.findPointerIssue`
*
  * {ref "controls-find-a-button-that-stops-working"}[Find a button that the game rejects or handles incorrectly]
  * {name}`Panel.checkAction`, {name}`Panel.firstActionIssue`, {name}`Panel.findActionIssue`
*
  * {ref "modeling-find-a-region-that-triggers-one-action"}[Find a hit area that triggers one action]
  * {name}`Panel.actionArea`, {name}`Rect.findPatch`
*
  * {ref "controls-restore-a-setting-after-changing-slider-steps"}[Restore a setting after changing slider steps]
  * {name}`Slider.nearest`, {name}`Slider.within`
*
  * {ref "controls-recover-a-previous-slider-position"}[Recover a previous slider position]
  * {name}`Slider.sources`, {name}`Slider.recover?`, {name}`Threshold.equalRange?`
*
  * {ref "controls-preview-settings-with-a-confirmation-deadline"}[Preview settings and restore the saved display on timeout]
  * {name}`EditSession.Preview.system`, {name Gamelib.EditSession.Preview.displayed}`Preview.displayed`
*
  * {ref "controls-ignore-replies-from-an-earlier-preview"}[Ignore delayed confirmations from previous dialogs]
  * {name Gamelib.EditSession.Preview.Queued.system}`Preview.Queued.system`, {name Gamelib.EditSession.Preview.Queued.request_iff}`Queued.request_iff`, {name}`System.audit_runFrom`
*
  * {ref "controls-diagnose-a-rejected-save-event"}[Locate the first rejected save event across log chunks]
  * {name}`EditSession.inspect`, {name}`EditSession.inspectFrom`
*
  * {ref "controls-apply-or-discard-edits-across-tabs"}[Apply or discard a draft across tabs and audit save events]
  * {name}`EditSession.system`, {name}`EditSession.canApply`, {name}`EditSession.audit`
*
  * {ref "modeling-find-an-exposed-input-area"}[Find focus candidates with insufficient pointer area]
  * {name}`Panel.pointerGaps`, {name}`Panel.exposed_iff`
*
  * {ref "controls-reserve-navigation"}[Keep direction keys from activating a button]
  * {name}`Panel.reserveNavigation`, {name}`Panel.reserveNavigation_step`, {name}`Panel.reserveNavigation_run`
*
  * {ref "controls-strip-boundary"}[Replay a recording without boundary presses]
  * {name}`Panel.stripBoundary`, {name}`Panel.stripBoundary_replay`, {name}`Panel.stripBoundary_idempotent`
*
  * {ref "controls-wrap-focus"}[Wrap focus at the end of a row]
  * {name}`Panel.wrappedPlan`, {name}`Panel.wrappedTarget_reverse`, {name}`Panel.wrappedPlan_roundTrip`
*
  * {ref "controls-derive-focus-moves-from-button-positions"}[Derive direction keys from button positions]
  * {name}`Panel.spatialPlan`, {name}`Panel.spatialMoves`, {name}`Panel.spatialTarget`
*
  * {ref "controls-check-opposite-direction-keys"}[Find a screen where the opposite key fails to return focus]
  * {name}`Panel.focusReturnIssue`, {name}`Panel.findFocusReturnIssue`, {name}`Panel.focusReturn_replay`
*
  * {ref "controls-find-focus-traps-on-one-screen"}[Find unreachable widgets and focus traps by device]
  * {name}`Panel.focusPaths`
*
  * {ref "controls-check-whether-a-device-can-perform-every-action"}[Verify access to each required action from every reachable focus position]
  * {name}`Panel.activationPath`, {name}`Panel.auditActions`
*
  * {ref "controls-minimize-presses-for-a-sequence-of-actions"}[Minimize presses across several actions]
  * {name}`Panel.actionSequence`
*
  * {ref "controls-keep-focus-after-deleting-a-row"}[Keep a list position when a focused row disappears]
  * {name}`Panel.keepFocusIndex`, {name}`Panel.keepFocusIndex_replay`, {name}`System.runFrom_of_step`
*
  * {ref "controls-follow-controller-focus-across-screens"}[Find the shortest setup for a broken controller key and inspect its cause]
  * {name}`Panel.diagnoseRequiredKeys`, {name}`Panel.firstKeyIssue`, {name}`Panel.diagnoseRequiredKeys_found`, {name}`Panel.diagnoseRequiredKeys_clear`
*
  * {ref "controls-exposed-pixels"}[Find unbound pixels and wrong actions on a focused button]
  * {name}`Panel.HitParity`, {name}`Panel.firstHitIssue`, {name}`Panel.HitCover.firstHitIssue_sound`, {name}`Panel.HitCover.findHitIssue_sound`
*
  * {ref "controls-mixed-dialog"}[Search key sequences and clicks across the viewport]
  * {name}`PanelInput`, {name}`Panel.mixedController`, {name}`Panel.mixedStep_click_iff`, {name}`Panel.InputParity.replaceKey`, {name}`Panel.diagnoseMixedMismatch`, {name}`Panel.HitCover.mixed`
*
  * {ref "controls-input-parity"}[Compare confirm and click on the focused widget]
  * {name}`Panel.InputParity`, {name}`Panel.InputParity.sameChange`, {name}`Panel.firstInputMismatch`, {name}`Panel.diagnoseInputMismatch`
*
  * {ref "controls-key-outcomes"}[Check a key’s action, focus destination, emitted cues or rejection]
  * {name}`KeyOutcome`, {name}`Panel.keyOutcome`, {name}`Panel.firstKeyMismatch`, {name}`Panel.diagnoseKeyMismatch`, {name}`Panel.diagnoseKeyMismatchBy`, {name}`Panel.diagnoseKeyMismatch_clear`
*
  * {ref "controls-follow-controller-focus-across-screens"}[Check controller input across screens]
  * {name}`Panel.controller`, {name}`Panel.requiredKeys`
*
  * {ref "controls-restore-focus-through-nested-dialogs"}[Restore the opening widget after nested dialogs]
  * {name}`Panel.modalController`, {name}`Panel.modalStep`
*
  * {ref "controls-detect-unbounded-dialog-nesting"}[Check maximum nesting and repeatable dialog loops]
  * {name}`Panel.nesting`, {name}`System.focusOverflow`, {name}`Panel.findFocusGrowth`
:::

# Text and accessibility
%%%
tag := "tasks-text-and-accessibility"
%%%

:::table +header
*
  * Task
  * API
*
  * {ref "systems-find-the-first-unreadable-tick-on-a-panel"}[Find the first unreadable tick per visible widget]
  * {name}`TextFade.firstMiss`, {name}`Panel.fadeIssues`, {name}`Panel.readableFades`
*
  * {ref "systems-check-text-opacity-during-a-fade"}[Find the minimum text opacity and check a fade]
  * {name}`Contrast.minimumInkOpacity`, {name Gamelib.Contrast.inkPasses}`inkPasses`, {name Gamelib.Contrast.fadePasses}`fadePasses`
*
  * {ref "systems-fade-a-label-and-its-background-together"}[Check fading text over fading backgrounds]
  * {name}`LightLayer.fadingGaps`
*
  * {ref "systems-locate-unreadable-ticks-over-layered-backgrounds"}[Locate and count unreadable ticks over fading layers]
  * {name}`LightLayer.lowContrast`
*
  * {ref "systems-check-a-background-transition-behind-a-label"}[Check a label throughout a background transition]
  * {name}`SRGB.rampContrast`
*
  * {ref "systems-check-opaque-srgb-colors"}[Check opaque sRGB colors]
  * {name}`SRGB.contrast`
*
  * {ref "systems-check-hud-contrast-over-a-changing-scene"}[Check text over changing backgrounds]
  * {name}`Contrast.passes`, {name}`Panel.readable`
*
  * {ref "systems-repair-a-shared-ui-palette"}[Repair shared theme colors with the fewest edits]
  * {name}`Palette.repair`
*
  * {ref "systems-price-individual-colors"}[Price individual colors]
  * {name}`Palette.choose`
*
  * {ref "systems-budget-for-shared-colors"}[Budget for changes to shared colors]
  * {name}`Palette.repairWith`, {name}`Palette.changeCost`
*
  * {ref "systems-isolate-conflicting-palette-requirements"}[Separate palette conflicts from uncertain comparisons]
  * {name}`Palette.diagnose`
*
  * {ref "text-check-branching-dialogue"}[Write conditional dialogue and find a shortest path to a broken menu]
  * {name}`Dialogue.Script.choices`, {name}`Dialogue.Script.audit`
*
  * {ref "text-check-whether-every-conversation-ends"}[Find a dialogue trap, replay a loop or bound every conversation]
  * {name}`Dialogue.Script.completion`
*
  * {ref "text-find-the-choice-that-closes-a-route"}[Identify a choice that blocks a specific ending and find a shortest alternative]
  * {name}`Dialogue.Script.endingAccess`
*
  * {ref "text-find-a-missing-translation-during-play"}[Reproduce a translation or layout error on a playable path]
  * {name}`Dialogue.Script.auditText`
*
  * {ref "text-check-for-indistinguishable-replies"}[Find two visible replies that display the same label]
  * {name}`Dialogue.Script.auditLabels`
*
  * {ref "text-handle-pauses-during-live-play"}[Pause, resume and restore a live countdown]
  * {name}`TimerFormat.beginLive`, {name}`TimerFormat.liveAt`
*
  * {ref "text-trigger-countdown-warnings-across-skipped-frames"}[Deliver warnings when a countdown skips thresholds]
  * {name}`TimerFormat.scheduleCues`, {name}`Timed.drain`
*
  * {ref "text-display-a-countdown-across-pauses"}[Format elapsed time and schedule countdown changes around pauses]
  * {name}`TimerFormat.render`, {name}`TimerFormat.nextChange`
*
  * {ref "text-size-a-translated-probability-label"}[Size a translated probability label]
  * {name}`ProbabilityText.budget`, {name}`ProbabilityText.extent_iff`, {name}`ProbabilityText.distribution_length_le`
*
  * {ref "text-format-a-balance-and-size-its-text-slot"}[Format a large wallet balance and bound its character count]
  * {name}`CounterFormat.render`, {name}`CounterFormat.budget`
*
  * {ref "text-check-translations-and-display-budgets"}[Check translations and substituted UI text]
  * {name}`Localization.audit`
*
  * {ref "text-find-ambiguous-controls-after-translation"}[Find focus labels that collide after substitution]
  * {name}`LabelPlan.audit`, {name}`LabelPlan.findFailure`
*
  * {ref "text-fit-translated-dialogue-into-a-text-box"}[Fit dialogue into a fixed number of lines]
  * {name}`LineWrap.fit`, {name}`Localizer.substitute`
*
  * {ref "text-size-one-dialogue-box-for-several-translations"}[Size one box for several translations]
  * {name}`LineWrap.sharedWidth`
*
  * {ref "text-adjust-caption-times-to-fit-a-shared-panel"}[Adjust caption times to fit a shared panel]
  * {name}`Caption.Panel.retime`
*
  * {ref "text-schedule-captions-with-clipped-fades"}[Schedule clipped fades and custom per-row timing rules]
  * {name}`Caption.FadePanel.retimeTogether`, {name}`Caption.FadePanel.minimumTogether`, {name}`Caption.Panel.retimeWhere`, {name}`Caption.Panel.minimumWhere`
*
  * {ref "text-import-an-8-bit-caption-mask"}[Import renderer alpha rows into a caption mask]
  * {name}`Caption.GlyphMask.fromAlpha`
*
  * {ref "text-check-a-rendered-glyph-mask"}[Check rendered glyph coverage and skip spaces]
  * {name}`Caption.GlyphMask.accepts`, {name Gamelib.Caption.GlyphMask.failures}`GlyphMask.failures`
*
  * {ref "text-draw-several-moving-effects-behind-a-caption"}[Draw several moving effects in order]
  * {name}`PixelPath.synchronize`, {name}`Caption.Motion.movingEffects`
*
  * {ref "text-move-the-caption-and-effect-independently"}[Move the caption and effect independently]
  * {name}`Caption.Motion.followPair`
*
  * {ref "text-turn-and-pause-along-a-pixel-path"}[Follow turns and pauses across pixel keys]
  * {name}`PixelPath.prepare`, {name}`PixelPath.changes`, {name}`Caption.Motion.follow`
*
  * {ref "text-slide-an-effect-across-a-caption"}[Interpolate pixel positions and emit only changes]
  * {name}`PixelSlide.changes`, {name}`Caption.Motion.slide`
*
  * {ref "text-track-contrast-as-an-effect-moves"}[Track moving masks and background effects]
  * {name}`Caption.Motion.runs`, {name Gamelib.Caption.Motion.firstMiss}`Motion.firstMiss`, {name}`Timed.selectRuns`
*
  * {ref "text-check-every-pixel-behind-a-caption"}[Check every caption pixel and locate a contrast failure]
  * {name}`Caption.LayerArea.accepts`, {name Gamelib.Caption.LayerArea.firstFailure}`LayerArea.firstFailure`
*
  * {ref "text-check-simultaneous-contrast-across-a-caption"}[Count simultaneous reading time at several points]
  * {name}`Window.commonRuns`, {name}`Caption.LayerStyle.acceptsAll`
*
  * {ref "text-keep-captions-readable-through-background-effects"}[Require uninterrupted reading during background effects]
  * {name}`Caption.LayerStyle`, {name Gamelib.Caption.Panel.checkLayers}`Panel.checkLayers`, {name Gamelib.Caption.Panel.layerRule}`Panel.layerRule`
*
  * {ref "text-budget-reading-time-during-caption-fades"}[Budget readable ticks across fading captions]
  * {name}`Caption.readableTicks`, {name}`Caption.Panel.checkFades`, {name Gamelib.Caption.Panel.withTextFade}`withTextFade`
*
  * {ref "text-generate-caption-times-from-playback"}[Generate caption times from playback]
  * {name}`Caption.timeRows`, {name}`Caption.readingShortfalls`
*
  * {ref "text-end-captions-when-a-voice-is-replaced"}[End captions when a protected sound takes over]
  * {name Gamelib.VoicePool.Stealing.duration_iff}`Stealing.duration_iff`, {name}`Caption.auditTrace`, {name}`Caption.gapTrace_spec`
*
  * {ref "text-check-captions-across-ducking-intervals"}[Check captions across ducking intervals]
  * {name}`Caption.duckGaps`, {name}`Duck.firstUncovered`, {name}`VoicePool.traceDucks`
*
  * {ref "text-check-captions-after-volume-and-fades"}[Check captions after volume and fades]
  * {name}`Caption.auditMix`, {name}`Fade.levelFor`, {name}`Caption.mixGap_spec`
*
  * {ref "text-choose-a-voice-limit-across-languages"}[Choose a voice limit across languages and scenes]
  * {name}`Caption.mixLimits`, {name}`VoicePool.Limits.shared`, {name Gamelib.VoicePool.Limits.minimum}`Limits.minimum`, {name Gamelib.VoicePool.Limits.safeFrom}`Limits.safeFrom`
*
  * {ref "text-require-both-playback-and-captions"}[Require both playback and captions]
  * {name}`Caption.auditPlayback`, {name}`Caption.minimumVoices`
*
  * {ref "text-align-captions-with-a-gain-threshold"}[Align captions with a gain threshold]
  * {name}`Caption.auditGain`, {name}`Caption.gainGap_spec`
*
  * {ref "text-count-caption-gaps-across-a-scene"}[Count overlapping caption gaps once across a scene]
  * {name}`Caption.timingByBooking`, {name}`Caption.TimingRuns.merge`
*
  * {ref "text-measure-missing-and-extra-caption-time"}[Measure missing and extra caption time per booking]
  * {name}`Caption.timingRuns`, {name}`Caption.missing_playing_iff`
*
  * {ref "text-choose-caption-bundles-across-languages"}[Choose caption bundles across languages]
  * {name}`Caption.completeLocales?`, {name}`Caption.completeLocalesCached?`, {name}`Caption.completeWith?`
*
  * {ref "text-choose-caption-bundles-across-screens"}[Choose caption bundles across screens]
  * {name}`Caption.completePanels?`, {name Gamelib.Caption.Panel.Fits.sublist}`Panel.Fits.sublist`
*
  * {ref "text-fill-caption-gaps-within-budget"}[Fill caption gaps within budget]
  * {name}`Caption.completePlayback?`, {name}`Caption.completeDurations?`
*
  * {ref "text-check-captions-against-audible-playback"}[Find missing or lingering captions after voice stealing]
  * {name}`Caption.audit`, {name}`Window.coveredUntil`
*
  * {ref "text-size-a-panel-for-overlapping-captions"}[Fit overlapping captions within a shared line limit]
  * {name}`Caption.Panel.minimumWidth`, {name}`Caption.Panel.crowded`
*
  * {ref "text-synchronize-caption-times-across-languages"}[Synchronize caption times across languages]
  * {name}`Caption.Panel.retimeTogether`, {name}`Caption.Panel.minimumTogether`
*
  * {ref "text-check-substitutions-and-synchronize-translated-tracks"}[Check substitutions and synchronize translated tracks]
  * {name}`Caption.synchronize`, {name}`Caption.synchronizeFades`
*
  * {ref "text-adjust-timing-independently-for-each-locale"}[Adjust timing independently for each locale]
  * {name}`Caption.Panel.sharedRetime`, {name}`Caption.Panel.minimumRetimedWidth`
*
  * {ref "text-share-a-caption-panel-across-locales"}[Size a caption panel across locales and identify failures]
  * {name}`Caption.translate`, {name}`Caption.Panel.sharedWidth`
:::

# Audio and feedback
%%%
tag := "tasks-audio-and-feedback"
%%%

## Audio channels and mixing
%%%
tag := "tasks-audio-channels-and-mixing"
%%%

:::table +header
*
  * Task
  * API
*
  * {ref "audio-give-sound-and-effects-a-shared-period"}[Give sound and effects a shared period]
  * {name}`Cadence.Tracks.fit`, {name Gamelib.Cadence.Tracks.conflict}`Tracks.conflict`, {name Gamelib.Cadence.Timing.events}`Timing.events`
*
  * {ref "audio-count-channels-for-repeating-clips-across-a-window"}[Count channels for repeating clips across a window]
  * {name}`Cadence.Timing.bookings`, {name Gamelib.Cadence.Timing.demand}`Timing.demand`, {name Gamelib.Cadence.Timing.channels_iff}`Timing.channels_iff`
*
  * {ref "audio-size-a-bus-for-indefinite-playback"}[Size a bus for indefinite playback]
  * {name}`Cadence.Timing.peakDemand`, {name Gamelib.Cadence.Timing.firstDemand}`Timing.firstDemand`, {name Gamelib.Cadence.Timing.peakDemand_le_iff}`Timing.peakDemand_le_iff`
*
  * {ref "audio-combine-tracks-with-different-periods"}[Combine tracks with different periods]
  * {name}`Cadence.Mix.onBus`, {name Gamelib.Cadence.Mix.startCount}`Mix.startCount`, {name Gamelib.Cadence.Mix.firstDemand}`Mix.firstDemand`
*
  * {ref "audio-find-the-first-simultaneous-start"}[Find the first simultaneous start]
  * {name}`Cycle.intersect`, {name}`Cycle.common`, {name}`Cadence.Mix.alignedStarts`
*
  * {ref "modeling-schedule-bars-and-subdivisions-across-tempo-changes"}[Schedule bars and subdivisions across tempo changes]
  * {name}`BeatGrid.nextTick`, {name}`BeatGrid.events`
*
  * {ref "modeling-change-tempo-inside-a-judgment-window"}[Change tempo inside a judgment window]
  * {name}`TempoMap.change`, {name}`TempoMap.schedule`
*
  * {ref "modeling-check-many-rests-on-one-key"}[Check many rests on one key]
  * {name}`KeyChange.index`, {name}`KeyChange.Index.quiet`
*
  * {ref "modeling-plan-hold-and-release-times"}[Plan hold and release times]
  * {name}`InputCue.planHeld`, {name}`InputCue.heldTrace`, {name}`InputCue.greatestHold`
*
  * {ref "modeling-require-a-gap-between-taps"}[Require a gap between taps]
  * {name}`InputCue.planSpaced`, {name}`InputCue.greatestGap`
*
  * {ref "modeling-find-a-playable-tap-schedule"}[Find a playable tap schedule]
  * {name}`InputCue.plan`, {name}`InputCue.tapTrace`
*
  * {ref "modeling-prove-a-tap-replay-hits-every-row"}[Prove a tap replay hits every row]
  * {name}`InputCue.replayEnd`, {name}`InputCue.Fits.replay`
*
  * {ref "modeling-prove-a-held-replay-hits-every-row"}[Prove a held replay hits every row]
  * {name}`InputCue.HeldFits.replay`, {name}`InputCue.heldTrace_edges`
*
  * {ref "modeling-check-a-complete-input-recording"}[Check holds, recovery, chart hits and extra presses in a recording]
  * {name}`InputCue.review`, {name Gamelib.InputCue.Timing.audit}`Timing.audit`
*
  * {ref "modeling-isolate-conflicting-beat-rows"}[Isolate conflicting beat rows]
  * {name}`BeatCue.heldConflict`, {name}`InputCue.heldConflict?`
*
  * {ref "modeling-find-every-single-row-repair"}[Find every single-row repair]
  * {name}`BeatCue.heldRepairs`, {name}`InputCue.heldRepairs?`
*
  * {ref "modeling-repair-a-beat-chart-within-budget"}[Repair a beat chart within budget]
  * {name}`BeatCue.repairHeld`, {name}`BeatCue.removeRows`
*
  * {ref "modeling-select-a-minimum-cost-subsequence"}[Select a minimum-cost subsequence]
  * {name}`SublistCost.cheapest?`, {name}`SublistCost.cheapestUpward?`, {name}`SublistCost.cheapestBetween?`
*
  * {ref "modeling-find-the-first-unplayable-beat-row"}[Find the first unplayable beat row]
  * {name}`BeatCue.planHeld`, {name}`InputCue.planHeldChecked`
*
  * {ref "modeling-diagnose-invalid-beat-rows"}[Diagnose invalid beat rows]
  * {name}`BeatCue.diagnostics`, {name}`BeatCue.issues`
*
  * {ref "modeling-judge-presses-and-rests-in-one-chart"}[Judge presses and rests in one chart]
  * {name}`BeatCue.compile`, {name}`InputCue.judge`
*
  * {ref "modeling-judge-inputs-in-beats"}[Judge inputs and rests in beats]
  * {name}`Tempo.due`, {name}`Tempo.window?`, {name}`Tempo.prompt?`
*
  * {ref "audio-align-a-scene-change-with-musical-beats"}[Align a scene change with musical beats]
  * {name}`TransitionRule.earliestOn?`, {name}`TransitionRule.earliestAligned?`, {name}`TransitionRule.onCycle`
*
  * {ref "audio-prepare-a-scene-across-tempo-changes"}[Prepare a scene across tempo changes]
  * {name}`TransitionRule.earliestOnGrid?`, {name}`TransitionRule.bufferedOnGrid?`, {name}`TransitionRule.minimumHoldOnGrid?`
*
  * {ref "audio-start-preparation-before-a-beat"}[Start preparation before a beat]
  * {name}`TransitionRule.plan?`, {name}`TransitionRule.requestFor?`, {name}`TransitionRule.withLead`
*
  * {ref "audio-hold-a-prepared-scene-until-the-beat"}[Hold a prepared scene until the beat]
  * {name}`TransitionRule.bufferedPlan?`, {name}`TransitionRule.minimumHold?`, {name}`TransitionRule.Plan.waitAfter`
*
  * {ref "audio-find-the-first-overlap-of-recurring-windows"}[Find the first overlap of recurring windows]
  * {name}`Cycle.Pulse.firstCommon`, {name}`Cycle.peakPulse`, {name}`Cadence.Mix.peakPulses`
*
  * {ref "audio-size-a-bus-when-only-some-tracks-can-peak-together"}[Size a bus when only some tracks can peak together]
  * {name}`Cadence.Mix.overlapCount`, {name}`Cycle.Pulse.overlaps`
*
  * {ref "audio-limit-overlapping-sounds-and-effects"}[Size an audio bus and identify overlapping clips]
  * {name}`Capacity.peak`, {name}`Capacity.peakDuring`, {name}`Capacity.overloadWindows`
*
  * {ref "audio-compare-extra-reservations-on-one-timeline"}[Compare extra reservations on one timeline]
  * {name}`LoadIndex.build`, {name}`LoadIndex.add`, {name}`LoadIndex.peakDuring`, {name}`LoadIndex.firstExcess`
*
  * {ref "audio-duck-music-during-playback"}[Check music ducking during interrupted playback]
  * {name}`VoicePool.ducks`, {name}`Duck.Request.fixedAttack`, {name}`Duck.attenuation`, {name}`Duck.firstGap`, {name}`Duck.firstExcess`
*
  * {ref "audio-size-a-pool-with-protected-voices"}[Size a pool with protected voices and playback minimums]
  * {name Gamelib.VoicePool.Stealing.minimumFor}`Stealing.minimumFor`, {name Gamelib.VoicePool.Stealing.shortfalls}`Stealing.shortfalls`, {name Gamelib.VoicePool.Stealing.leastForDurations}`Stealing.leastForDurations`
*
  * {ref "audio-protect-dialogue-and-replace-the-oldest-ambience"}[Protect dialogue and replace the oldest ambience]
  * {name}`VoicePool.Stealing.frames`, {name Gamelib.VoicePool.Stealing.victim_spec}`Stealing.victim_spec`
*
  * {ref "audio-simulate-voice-stealing-on-an-audio-bus"}[Size a voice pool and identify the first dropped clip]
  * {name}`VoicePool.required`, {name}`VoicePool.firstLoss`, {name}`VoicePool.prepare`, {name}`VoicePool.frames`
*
  * {ref "audio-barriers"}[Muffle a sound behind a door and inspect path crossings]
  * {name}`AudioBarrier`, {name}`AudioBarrier.crossings`, {name}`SpatialAudio.through`, {name}`Box3.clipSegment`
*
  * {ref "audio-stereo-pan"}[Pan a sound as the listener turns]
  * {name}`StereoPan`, {name}`StereoGain`, {name}`SpatialAudio.stereo`, {name}`SpatialAudio.stereo_total`
*
  * {ref "audio-ear-arrivals"}[Schedule the first arrival at each ear]
  * {name}`SoundTravel.delay`, {name}`SoundTravel.arrivals`, {name}`SpatialAudio.arrivals`
*
  * {ref "audio-moving-listener"}[Catch a moving listener between ticks]
  * {name}`Quadratic.firstNonpositive`, {name}`SoundTravel.movingDelay`, {name}`SpatialAudio.movingArrivals`
*
  * {ref "audio-distance-window"}[Schedule a cue while a moving sound exceeds a level]
  * {name}`SpatialAudio.gainWindow`, {name}`SpatialAudio.gainWindow_iff`, {name}`Assembly.slideDistanceTicks`
*
  * {ref "audio-distance-gain"}[Set distance gain and find the loudest point on a slide]
  * {name}`DistanceGain`, {name}`Audio.spatial`, {name}`SpatialAudio.sample`, {name}`SpatialAudio.peak`
*
  * {ref "audio-require-playback-above-a-gain-threshold"}[Require playback above a gain threshold]
  * {name}`VoicePool.gainMinimum`, {name}`VoicePool.gainDurations`
*
  * {ref "audio-find-the-range-that-preserves-required-sounds"}[Keep required sounds above a threshold within a mix budget]
  * {name}`GainMix.sliderRange`, {name}`GainMix.sliderRange_spec`
*
  * {ref "audio-keep-dialogue-fixed-while-reducing-music"}[Adjust music while keeping dialogue fixed]
  * {name}`GainMix.fitSlider`, {name}`GainMix.sliderVolume`
*
  * {ref "audio-fit-a-mix-to-a-gain-limit"}[Find the first gain excess and reduce the master volume]
  * {name}`GainMix.firstExcess`, {name}`GainMix.fit`
*
  * {ref "audio-find-the-peak-combined-gain"}[Find the peak combined gain across overlapping fades]
  * {name}`GainMix.peakTick`, {name}`GainMix.peak_le_iff`
*
  * {ref "audio-change-volume-during-a-fade"}[Change volume during a fade]
  * {name}`GainMix.liveTotal`, {name Gamelib.GainMix.livePeak}`livePeak`, {name Gamelib.GainMix.liveFirstExcess}`liveFirstExcess`, {name}`Timed.firstFailure?`
*
  * {ref "audio-require-uninterrupted-playback-across-volume-changes"}[Require uninterrupted playback across volume changes]
  * {name}`GainMix.liveRuns`, {name}`Window.totalTicks`, {name}`Window.continuous`
*
  * {ref "audio-keep-dialogue-above-background-music"}[Keep dialogue above background music]
  * {name}`GainMix.firstDeficit`, {name Gamelib.GainMix.Balance}`Balance`, {name}`Fade.knots`
*
  * {ref "audio-find-the-loudest-safe-background-mix"}[Find the loudest safe background mix]
  * {name}`GainMix.backgroundRange`, {name}`LinearLimit.solve`
*
  * {ref "audio-map-a-safe-range-to-slider-positions"}[Map a safe range to slider positions]
  * {name}`GainMix.backgroundSlider`, {name}`Slider.positions`, {name}`Slider.closest`
*
  * {ref "audio-branch-a-replay-at-a-command-tick"}[Branch a replay at a command tick]
  * {name}`SnapshotLog.fork?`, {name}`LoopHistory.Index.fork?`
*
  * {ref "audio-extend-an-index-during-play"}[Extend an index during play]
  * {name}`SnapshotLog.Index.extend?`, {name}`LoopHistory.Index.retarget`
*
  * {ref "audio-index-a-fixed-history"}[Seek repeatedly through a fixed history]
  * {name}`SnapshotLog.withIndex`, {name}`LoopHistory.index`
*
  * {ref "audio-query-a-history-of-music-commands"}[Query a sequence of music commands]
  * {name}`LoopPlayback.history`, {name}`LoopHistory.events`
*
  * {ref "audio-read-music-markers-during-a-transition"}[Read markers across fades and pauses]
  * {name}`LoopPlayback.events`, {name}`LoopPlayback.activeUntil`
*
  * {ref "audio-pause-one-voice-during-a-fade"}[Pause selected voices while gains change]
  * {name}`LoopPlayback.setPaused`, {name}`LoopPlayback.since`
*
  * {ref "audio-play-an-intro-once"}[Play an intro once and repeat a clip region]
  * {name}`Audio.loopWindow?`, {name}`Window.loopTick`
*
  * {ref "audio-resume-a-track-during-a-reversal"}[Resume a track or restart a released voice]
  * {name}`LoopMix.playback`, {name}`LoopPlayback.cursor?`, {name}`LoopPlayback.retarget`
*
  * {ref "audio-interrupt-a-crossfade"}[Interrupt or reverse a scene crossfade]
  * {name}`LoopMix.retarget`, {name}`LoopBlend.retarget`, {name}`LoopBlend.fits_iff`
*
  * {ref "audio-crossfade-looping-scenes"}[Budget an overlap between two looping scenes]
  * {name}`LoopScene.crossfade`, {name}`LoopMix.sample`, {name}`LoopMix.fits_iff`
*
  * {ref "audio-crossfade-two-clips"}[Crossfade two clips]
  * {name}`Fade.crossfade`, {name}`Fade.above`, {name}`VoicePool.gains`
*
  * {ref "audio-carry-playback-across-scene-transitions"}[Carry playback across scene transitions]
  * {name}`Booking.Segment.compile`
*
  * {ref "audio-share-one-priority-policy-across-scenes"}[Share one priority policy across scenes]
  * {name}`VoicePool.Scenario`, {name}`VoicePool.bestAcross`
*
  * {ref "audio-choose-priorities-for-a-fixed-voice-limit"}[Compare sound priorities at a fixed voice limit]
  * {name}`VoicePool.bestPriority`, {name}`VoicePool.shortfallCost`
*
  * {ref "audio-guarantee-a-minimum-playback-time"}[Guarantee minimum playback for selected sounds]
  * {name}`VoicePool.minimumFor`, {name}`VoicePool.shortfalls`
*
  * {ref "audio-choose-effects-under-a-shared-budget"}[Maximize total value under a shared budget]
  * {name}`Capacity.allocate`, {name}`Capacity.frontier`
*
  * {ref "audio-maximize-playback-value-across-a-fixed-channel-pool"}[Maximize clip value across a fixed channel pool]
  * {name}`Booking.scheduleWithin`, {name}`Booking.scheduleWithin_channels`
*
  * {ref "audio-schedule-uninterrupted-clips-on-one-channel"}[Schedule whole clips on one channel]
  * {name}`Booking.schedule`
*
  * {ref "audio-play-every-clip-with-the-fewest-channels"}[Pack every clip into the fewest channels]
  * {name}`Booking.channels`
*
  * {ref "audio-route-clips-to-eligible-channels"}[Assign eligible channels or isolate a conflict]
  * {name}`Booking.routeChannels`, {name}`Booking.channelConflict`
*
  * {ref "audio-keep-channel-changes-within-budget"}[Keep fixed channels and limit the cost of reassignments]
  * {name}`Booking.routePreferred`, {name}`Booking.routeWithin`
:::

## Feedback timing and playback
%%%
tag := "tasks-feedback-timing-and-playback"
%%%

:::table +header
*
  * Task
  * API
*
  * {ref "audio-sample-a-timeline-by-subdividing-windows"}[Skip uniform intervals while sampling a timeline]
  * {name}`Window.sampleRuns`
*
  * {ref "audio-count-pulses-after-alpha-blending"}[Count pulses after alpha blending]
  * {name}`LightLayer.composite`, {name}`LightLayer.bounds`, {name}`LightLayer.above`
*
  * {ref "audio-count-distinct-pulses-across-layers"}[Count distinct pulses and limit starts in a rolling window]
  * {name}`Window.runs`, {name}`Window.onsets`, {name}`Window.onsetOverloads`
*
  * {ref "audio-presentation-controls"}[Change visual effects without changing gameplay or sound]
  * {name}`System.withPresentation`, {name}`System.withPresentation_replay`, {name}`System.withPresentation_reachable`
*
  * {ref "audio-suppress-repeated-warnings-after-a-rejection"}[Track feedback across repeated rejections]
  * {name}`System.withFeedback`, {name}`System.acceptedInputs`
*
  * {ref "audio-check-feedback-on-accepted-and-rejected-inputs"}[Inspect the state and response at the first faulty input]
  * {name}`System.diagnoseInputIssue`, {name}`InputReport.route`, {name}`System.InputEvidence`, {name}`System.diagnoseInputIssue_sound`
*
  * {ref "audio-check-feedback-on-accepted-and-rejected-inputs"}[Find missing feedback on accepted or rejected inputs]
  * {name}`System.findInputIssue`, {name}`System.firstInputIssue`
*
  * {ref "systems-find-the-earliest-failure-in-game-time"}[Find a selected first feedback failure by time and input count]
  * {name}`CueProgram.earliestIssue`, {name Gamelib.CueProgram.earliestIssueWithin}`earliestIssueWithin`, {name Gamelib.CueProgram.issueTradeoffs}`issueTradeoffs`, {name Gamelib.CueProgram.failureTime}`failureTime`
*
  * {ref "systems-find-the-earliest-failure-in-game-time"}[Bound consecutive pauses with pending feedback]
  * {name}`CueProgram.findStall`, {name Gamelib.CueProgram.longestStall}`longestStall`, {name Gamelib.CueProgram.findStallOver}`findStallOver`
*
  * {ref "systems-advance-several-feedback-ticks-per-input"}[Inspect simultaneous feedback failures]
  * {name}`CueTick.issues`, {name}`CueProgram.firstIssues`
*
  * {ref "systems-advance-several-feedback-ticks-per-input"}[Check pauses and multi-tick inputs]
  * {name}`CueProgram.watchBatches`, {name Gamelib.CueProgram.runTicks}`runTicks`, {name}`ReplayAudit.firstSignal`
*
  * {ref "systems-check-feedback-in-a-repeating-game"}[Search repeating games with bounded feedback windows]
  * {name}`CueProgram.watch`, {name Gamelib.CueProgram.findTickIssue}`findTickIssue`
*
  * {ref "systems-generate-feedback-rules-from-actual-triggers"}[Generate response windows from gameplay events]
  * {name}`CueProgram.replayAudit`, {name}`CueSession`
*
  * {ref "systems-check-feedback-while-a-game-runs"}[Catch late or duplicated feedback during gameplay]
  * {name}`CuePlan.liveIssues`, {name}`CuePlan.replayAudit`
*
  * {ref "systems-estimate-the-number-of-missing-outputs"}[Estimate missing feedback before completing a recording]
  * {name}`CueRule.sharesAfter`, {name}`CuePlan.completionLowerBound`
*
  * {ref "systems-find-a-shortest-feedback-recording"}[Check whether feedback rules can hold together]
  * {name}`CuePlan.synthesize?`, {name}`CuePlan.completion?`
*
  * {ref "systems-find-a-shortest-feedback-recording"}[Find the latest possible first output]
  * {name}`CuePlan.latestCompletion`
*
  * {ref "systems-limit-the-number-of-new-sounds"}[Compare playback budgets and start times]
  * {name}`CuePlan.canCompleteWithin`, {name Gamelib.CuePlan.latestCompletionWithin}`latestCompletionWithin`, {name Gamelib.CuePlan.completionCurve}`completionCurve`
*
  * {ref "systems-choose-sounds-under-a-simultaneous-voice-limit"}[Check fixed cues for violations that additions cannot repair]
  * {name}`CuePlan.allowed`, {name Gamelib.CuePlan.allowed_of_accepts}`allowed_of_accepts`
*
  * {ref "systems-choose-sounds-under-a-simultaneous-voice-limit"}[Choose cues under concurrent resource limits]
  * {name}`CuePool.firstOverload?`, {name}`CuePlan.chooseCues?`
*
  * {ref "systems-identify-conflicting-pool-limits"}[Isolate conflicting pool limits and replay each overload]
  * {name}`CuePlan.diagnosePools`, {name Gamelib.CuePlan.poolWitness?}`poolWitness?`
*
  * {ref "systems-size-one-pool-while-keeping-the-other-limits"}[Size a cue pool or minimize the increase above its limit]
  * {name}`CuePlan.minimumPool?`, {name Gamelib.CuePlan.poolIncrease?}`poolIncrease?`, {name}`CuePool.peak`
*
  * {ref "systems-compare-two-pool-upgrades"}[Compare two pool upgrades and recover a shortest schedule]
  * {name}`CuePlan.poolFrontier`, {name Gamelib.CuePlan.poolChoice?}`poolChoice?`
*
  * {ref "systems-price-pool-upgrades"}[Price upgrades or set a shared budget]
  * {name}`CuePlan.cheapestUpgrades?`, {name Gamelib.CuePlan.chooseCuesWhere?}`chooseCuesWhere?`, {name}`CueConstraint.priced`
*
  * {ref "systems-compare-budgets-and-playback-counts"}[Compare playback counts across budgets]
  * {name}`CuePlan.cheapestUpgradesWithin?`, {name Gamelib.CuePlan.upgradeCurve}`upgradeCurve`, {name Gamelib.CuePlan.upgradeIndex}`upgradeIndex`
*
  * {ref "systems-compare-budgets-and-playback-counts"}[Generate a design table from budget thresholds]
  * {name}`CuePlan.upgradeBands`, {name}`Band.fromThresholds`
*
  * {ref "systems-catch-a-conflict-that-every-pair-misses"}[Locate conflicting feedback rules given a fixed recording]
  * {name}`CuePlan.diagnoseCompletion`, {name}`CuePlan.completionWitness?`
*
  * {ref "systems-find-missing-feedback-channel"}[Find missing HUD, sound or effect cues on a playable transition]
  * {name}`Presentation.plannedGaps`, {name}`Presentation.playbackGaps`, {name}`Catalog.missingChannels`
*
  * {ref "systems-prepare-presentation"}[Reuse a catalog across many transition checks]
  * {name}`Presentation.prepare`, {name}`Presentation.Checks`, {name}`Presentation.prepare_eq`
*
  * {ref "systems-playback-command-difference"}[Locate the first incorrect playback command]
  * {name}`Presentation.issues`, {name}`Presentation.command_spec`, {name}`Presentation.issues_eq_nil_iff`
*
  * {ref "systems-find-missing-feedback-channel"}[List missing cues in a recording up to the first rejected action]
  * {name}`System.stepReports`, {name}`System.mem_stepReports`, {name}`System.stepReports_rejected_iff`, {name}`System.findStepIssues_reports`, {name}`System.findStepIssues_clear_after`
*
  * {ref "systems-find-missing-feedback-channel"}[Find the shortest trace ending in a nonempty issue report]
  * {name}`System.findStepIssues`, {name}`System.findStepIssues_sound`, {name}`System.findStepIssues_clear`
*
  * {ref "systems-check-response-delays-and-repeated-flashes"}[Check timing and repetition of feedback]
  * {name}`CueRule.satisfied`, {name}`Quota.violations`
*
  * {ref "systems-assign-each-cue-to-one-trigger"}[Assign one recorded output to one trigger]
  * {name}`CuePlan.assign`
*
  * {ref "systems-recover-missing-cause-ids"}[List possible causes per output and fill only forced IDs]
  * {name}`CuePlan.causeSupport`, {name}`CuePlan.fillCauses`
*
  * {ref "systems-use-channel-timing-to-recover-cause-ids"}[Use channel timing to recover cause IDs]
  * {name}`CuePlan.explainWith?`, {name Gamelib.CuePlan.classifyCausesWith}`classifyCausesWith`, {name Gamelib.CuePlan.causeSupportWith}`causeSupportWith`, {name Gamelib.CuePlan.fillCausesWith}`fillCausesWith`
*
  * {ref "systems-price-timing-changes-when-cause-ids-are-missing"}[Price timing changes with missing IDs]
  * {name}`CuePlan.repairCausesAtMinimum?`, {name Gamelib.CuePlan.repairCausesWithin?}`repairCausesWithin?`, {name Gamelib.CuePlan.cheapestExplanation?}`cheapestExplanation?`
*
  * {ref "systems-find-the-least-timing-change-with-missing-ids"}[Find the least timing change with missing IDs]
  * {name}`CuePlan.minimumCauseSlack`, {name Gamelib.CuePlan.minimumCauseSlackWithin}`minimumCauseSlackWithin`, {name Gamelib.CuePlan.causeAdjustments}`causeAdjustments`
*
  * {ref "systems-isolate-incompatible-timing-constraints-with-missing-ids"}[Isolate conflicting offsets when cause IDs are missing]
  * {name}`CuePlan.diagnoseCausesWith`, {name}`CuePlan.causeWitness?`
*
  * {ref "systems-diagnose-missing-or-excess-outputs"}[Explain missing or excess outputs for overlapping rules]
  * {name}`CuePlan.diagnoseCauses`, {name}`CuePlan.causeIssues`
*
  * {ref "systems-recover-missing-cause-ids"}[Check fully labeled recordings with both APIs]
  * {name}`CuePlan.knownCause`, {name}`CuePlan.explainWith_known_iff`, {name}`CuePlan.synchronize_iff`
*
  * {ref "systems-recover-missing-cause-ids"}[Recover missing cause IDs or show two possible explanations]
  * {name}`CuePlan.explain?`, {name}`CuePlan.classifyCauses`, {name}`CuePlan.causeChoices`
*
  * {ref "systems-trace-feedback-errors-to-replay-signals"}[Trace feedback errors to replay signals]
  * {name}`CueProgram.occurrences`, {name}`CueProgram.planSignals`, {name}`CuePlan.locate`
*
  * {ref "systems-check-a-large-feedback-recording-by-occurrence-id"}[Check a large feedback recording by occurrence ID]
  * {name}`CuePlan.indexedIssues`, {name}`CuePlan.prepare`, {name}`Catalog.prepare`
*
  * {ref "systems-synchronize-each-trigger-occurrence-separately"}[Synchronize each trigger occurrence separately]
  * {name}`CueProgram.plan`, {name}`CuePlan.groupOffsets`
*
  * {ref "systems-synchronize-each-trigger-occurrence-separately"}[Set different lead and delay limits for each channel pair]
  * {name}`CuePlan.triggerOffsets`, {name}`CuePlan.offsetsBy`
*
  * {ref "systems-synchronize-each-trigger-occurrence-separately"}[Identify the trigger, channels and required change for a conflict]
  * {name}`CuePlan.explainSync`, {name}`CuePlan.conflictWitness?`, {name Gamelib.CuePlan.ConflictWitness.repaired}`ConflictWitness.repaired`
*
  * {ref "systems-synchronize-ui-sound-and-effects"}[Synchronize UI, sound and effects]
  * {name}`CuePlan.synchronize`, {name}`CuePlan.minimumSlack`, {name}`CuePlan.assignAtMinimumSlack`, {name}`CuePlan.explainSync`, {name}`Matching.solvePairs`
*
  * {ref "systems-price-early-and-late-responses-separately"}[Price early and late responses separately]
  * {name}`CuePlan.SlackPrice`, {name}`CuePlan.minimumSlackCost`, {name}`CuePlan.minimumSlackCostWithin`
*
  * {ref "systems-price-early-and-late-responses-separately"}[Minimize the largest change before comparing prices]
  * {name}`CuePlan.repairAtMinimumSlack?`, {name}`CuePlan.repairAtMinimumSlackWithin?`
*
  * {ref "systems-price-early-and-late-responses-separately"}[Inspect a least-cost timing repair and its individual charges]
  * {name}`CuePlan.repairSlack?`, {name}`CuePlan.repairSlackWithin?`, {name Gamelib.CuePlan.SlackRepair.repaired}`SlackRepair.repaired`
*
  * {ref "systems-minimize-the-sum-of-timing-changes"}[Minimize total timing changes]
  * {name}`CuePlan.minimumTotalSlack`, {name}`CuePlan.minimumTotalSlackWithin`, {name}`Matching.minimizePairs`, {name}`Matching.minimizePairsWith`
*
  * {ref "systems-synchronize-ui-sound-and-effects"}[Bound the time between every pair of feedback channels]
  * {name}`CuePlan.Offset.group`, {name}`CuePlan.minimumSlack`
*
  * {ref "systems-synchronize-ui-sound-and-effects"}[Preserve cue order while adjusting timing]
  * {name}`CuePlan.OffsetBudget`, {name}`CuePlan.minimumSlackWithin`, {name}`CuePlan.assignAtMinimumSlackWithin`, {name}`CuePlan.Offset.required`
*
  * {ref "systems-measure-peak-load-during-playback"}[Measure transient load in a playback log]
  * {name}`Playback.peak`
*
  * {ref "systems-find-the-heaviest-reachable-transition"}[Find the highest transition cost and a shortest input sequence]
  * {name}`System.stepPeak`, {name}`Presentation.explainLoad`
:::
