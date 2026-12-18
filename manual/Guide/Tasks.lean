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

*Rule checks and counterexamples*

:::table +header
*
  * Task
  * API
*
  * {ref "verification-check-table"}[Locate failing rows and rules even when their labels repeat]
  * {name}`Check.tableFailures`, {name}`Check.firstTableFailure?`, {name}`Check.mem_tableFailures_iff`
*
  * {ref "modeling-audit-loadout"}[Report every rejected asset binding with its original request position]
  * {name}`Catalog.slotErrors`, {name}`Catalog.Prepared.slotErrors`, {name}`Catalog.mem_slotErrors`, {name}`Catalog.bindSlots_error_iff_head`, {name}`Catalog.slotErrors_eq_nil_iff`
*
  * {ref "modeling-bind-runtime-slots"}[Bind runtime asset IDs to their channels and locate the first rejected request]
  * {name}`Catalog.bindSlot`, {name}`Catalog.bindSlots`, {name}`Catalog.bindSlots_ok_iff`, {name}`Catalog.bindSlots_error_iff`, {name}`Catalog.bindSlots_error_at`
*
  * {ref "verification-rule-suite"}[Check a shared model with reusable rules and named failures]
  * {name Gamelib.RuleSuite.on}`RuleSuite.on`, {name Gamelib.RuleSuite.combine}`RuleSuite.combine`, {name Gamelib.RuleSuite.audit}`RuleSuite.audit`, {name Gamelib.RuleSuite.guardCases}`RuleSuite.guardCases`, {name Gamelib.RuleSuite.repairs}`RuleSuite.repairs`
*
  * {ref "verification-trace-design"}[Find rules affected by changes to Lean declarations]
  * {name Gamelib.DesignDoc.capture}`DesignDoc.capture`, {name Gamelib.DesignDoc.attach}`DesignDoc.attach`, {name Gamelib.RuleSuite.affected}`RuleSuite.affected`
*
  * {ref "modeling-design-review"}[Check a balance change and its dependent rules]
  * {name Gamelib.DesignDoc.requirement}`DesignDoc.requirement`, {name Gamelib.DesignDoc.checked}`DesignDoc.checked`, {name Gamelib.DesignDoc.coverage}`DesignDoc.coverage`, {name Gamelib.DesignDoc.issues}`DesignDoc.issues`, {name Gamelib.DesignDoc.repairs}`DesignDoc.repairs`, {name Gamelib.DesignDoc.impact}`DesignDoc.impact`, {name Gamelib.DesignDoc.diff}`DesignDoc.diff`
*
  * {ref "modeling-give-content-a-checked-type"}[Derive a reward template with typed asset references]
  * {name}`Catalog`, {name}`Template.derive`, {name}`Template.sample`
*
  * {ref "modeling-simplify-a-proof"}[Simplify validation and coordinate round trips]
  * {name}`Check.validate`, {name}`Motion.Frame.world`, {name}`Motion.Frame.localPoint`
*
  * {ref "finite-correct-prediction"}[Correct a predicted input after the confirmed checkpoint]
  * {name}`System.predict`, {name}`System.Prediction.correct`, {name}`System.Prediction.correct_replay`, {name}`System.Prediction.correctMany`, {name}`System.Prediction.correctMany_replay`
*
  * {ref "finite-confirm-prediction"}[Append predicted inputs and release only newly confirmed events]
  * {name}`System.Prediction.extend`, {name}`System.Prediction.confirmBefore`, {name}`System.Prediction.confirmBefore_trans`, {name}`System.Prediction.extend_confirmBefore`
*
  * {ref "finite-pending-prediction"}[Resume at an absolute tick, buffer new inputs or keep a replay]
  * {name}`System.Prediction.compact`, {name}`System.Prediction.Live.start`, {name}`System.Prediction.Live.correctMany`, {name}`System.Prediction.Live.extend`, {name}`System.Prediction.Live.confirmBefore`, {name}`System.Prediction.journal`, {name}`System.Prediction.Journal.confirmBefore`, {name}`System.Prediction.Journal.toPrediction`, {name}`System.Prediction.Live.buffer`, {name}`System.Prediction.Buffer.extend`, {name}`System.Prediction.Journal.withBuffer`
*
  * {ref "finite-prove-a-bound-for-unbounded-play"}[Prove a state bound for paths of any length]
  * {name}`System.certified`, {name}`System.Reachable`
*
  * {ref "systems-combat-hits"}[Resolve attack windows and keep the first hit on each target]
  * {name}`Combat.Action.phase`, {name}`Combat.Action.canCancel`, {name}`Combat.Action.hits`, {name}`Combat.Action.hits_nodup`, {name}`Combat.Action.hits_of_valid_cancel`
*
  * {ref "systems-combat-feedback"}[Update the HUD and schedule animation, effects and sound for each hit]
  * {name}`Combat.HitFeedback`, {name}`Combat.Response.on`, {name}`Combat.Action.feedback`, {name}`Combat.Action.feedback_bound`, {name}`Combat.HitReport.atStart`, {name}`Combat.HitReport.atStart_bound`, {name}`Combat.Activation`, {name}`Combat.Activation.feedback`
*
  * {ref "systems-replay-a-failing-input"}[Replay an input sequence that violates a state check]
  * {name}`System.violation`, {name}`System.replay`, {name}`Check.failures`
*
  * {ref "verification-button-availability"}[Check accepted and rejected inputs with different choices on each screen]
  * {name}`System.findInputIssueBy`, {name}`System.findInputIssueBy_sound`, {name}`System.diagnoseInputIssueBy`, {name}`System.diagnoseInputIssueBy_sound`, {name}`InputReport.map`, {name}`InputReport.diagnostic`
*
  * {ref "verification-button-availability"}[Check that enabled buttons match the actions the game accepts]
  * {name}`System.availabilityIssue`, {name}`System.availability_eq`, {name}`System.findInputIssue_clear_after`, {name}`System.findInputIssue_clear`
*
  * {ref "verification-inspect-the-first-stop-in-a-recording"}[Locate the first rejected input or failed transition]
  * {name}`ReplayAudit.inspect`, {name}`ReplayAudit.inspectFrom`, {name}`ReplayAudit.map`, {name}`ReplayReport.map`, {name}`ReplayReport`
*
  * {ref "verification-find-a-specific-first-error-or-rejection"}[Reproduce a specific error or rejected input]
  * {name}`ReplayAudit.findStop`, {name}`StopFilter`
*
  * {ref "verification-index-snapshot-warnings"}[Compare large warning lists by asset ID]
  * {name}`IssueDelta.addedBy`, {name}`IssueDelta.indexedAddedBy`, {name}`IssueDelta.indexedBy`, {name}`ReplayAudit.indexedChangesBy`, {name}`ReplayAudit.indexedRegressionsBy`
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
  * {name}`System.mapSignals`, {name}`System.runFrom_translate`, {name}`Observation.capture`, {name}`Observation.reproduce`
*
  * {ref "verification-check-whether-a-recording-identifies-the-inputs"}[Check whether a recording identifies one input list or find an alternative route]
  * {name}`Observation.classifyRecording`, {name}`System.otherRoute`
*
  * {ref "verification-find-the-shortest-ambiguous-recording"}[Test a recording format for ambiguous input histories]
  * {name}`Observation.findAmbiguity`
*
  * {ref "verification-check-whether-one-guess-becomes-too-likely"}[Detect a guess that becomes too likely after a clue]
  * {name}`Disclosure.posterior`, {name}`Disclosure.posteriorProbability?`, {name}`Disclosure.firstRisk?`, {name}`Disclosure.firstExposure?`
*
  * {ref "verification-rule-out-a-short-question-budget"}[Rule out insufficient question and spending budgets]
  * {name}`Inquiry.depthBound`, {name}`Inquiry.budgetBound`
*
  * {ref "verification-audit-an-inquiry"}[Trace a question tree and locate the first failing scenario]
  * {name}`Inquiry.trace`, {name}`Inquiry.traceWith`, {name}`Inquiry.Trace.spent`, {name}`Inquiry.firstIssue`, {name}`Inquiry.firstIssueWith`, {name}`Inquiry.firstIssueWith_eq_none`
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
  * {ref "verification-first-failure"}[Check an offer and report the first failure]
  * {name}`Check.passes`, {name}`Check.firstFailure?`, {name}`Check.failures`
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
  * {name Gamelib.System.Recording.Forecast}`Recording.Forecast`, {name Gamelib.System.Recording.Reader.sparseSignals}`Reader.sparseSignals`
*
  * {ref "modeling-pause-gameplay-while-a-menu-fade-continues"}[Pause gameplay and audio while a menu fade continues]
  * {name}`Clocks.setPaused`, {name}`Clocks.advance`
*
  * {ref "systems-check-deadlines-and-eventual-progress"}[Check response deadlines and find states where progress can stall]
  * {name}`Response.obligations`, {name}`Progress.stalls`
*
  * {ref "verification-read-clock-and-input-signals-together"}[Read clock and input signals together]
  * {name Gamelib.System.Recording.Reader.signals}`Reader.signals`, {name Gamelib.System.Recording.signalsAt}`Recording.signalsAt`
*
  * {ref "verification-advance-time-between-recorded-inputs"}[Advance time between inputs]
  * {name}`System.clockedRecording`, {name}`System.Clock.byTick`, {name}`System.Clock.pair`, {name Gamelib.System.Recording.prepare}`Recording.prepare`
*
  * {ref "verification-seek-and-branch-a-gameplay-recording"}[Seek and branch a gameplay recording]
  * {name}`System.recording`, {name Gamelib.System.Recording.resume}`Recording.resume`, {name Gamelib.System.Recording.resume_error_input}`Recording.resume_error_input`, {name Gamelib.System.Recording.Reader.resume}`Reader.resume`, {name Gamelib.System.Recording.Reader.forkIndexed?}`Reader.forkIndexed?`
*
  * {ref "verification-summarize-a-long-replay"}[Summarize a replay in chunks]
  * {name}`System.foldSignals`, {name}`System.endpoint`
*
  * {ref "verification-keep-the-total-before-a-failed-input"}[Keep the event summary before a rejected input or rule violation]
  * {name}`System.monitorFold`, {name}`System.monitorFoldFrom`
*
  * {ref "verification-replay-projection"}[Prove that the pickup log matches every successful replay]
  * {name}`System.replay_projection`, {name}`System.runFrom_induct`, {name}`System.runFrom_cons_iff`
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
:::

*Reachability and escape routes*

:::table +header
*
  * Task
  * API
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
  * {name}`Transitions.reachableStates`, {name}`Transitions.buttonChanges`, {name}`Transitions.applyButtonChanges`, {name}`Transitions.buttonChangesAt_minimal`, {name}`Transitions.repeatableButtonChanges`, {name}`Transitions.repeatableButtonChanges_eq_apply`, {name}`Transitions.apply_repeatableButtonChanges_idem`, {name}`Transitions.index_buttonChangesAt`, {name}`Transitions.buttonChangesIndexed`, {name}`Transitions.prepareButtonChanges`, {name}`Transitions.ButtonLayout`, {name}`Transitions.prepareButtonChanges_eq`, {name}`Transitions.apply_buttonChangesIndexed`, {name}`Transitions.prepareButtonBatches`, {name}`Transitions.prepareButtonBatches_eq`
*
  * {ref "planning-table-buttons"}[Compare enabled buttons with every action available in a transition table]
  * {name}`Transitions.diagnoseAvailability`, {name}`Transitions.diagnoseAvailabilityIndexed`, {name}`Transitions.diagnoseAvailabilityIndexed_eq`, {name}`Transitions.availabilityAttempts`, {name}`Transitions.availability_iff`
*
  * {ref "planning-detect-a-loop-before-state-discovery-finishes"}[Detect a repeatable loop before exploring all states]
  * {name}`System.longestRun`, {name}`System.findRunOver`
*
  * {ref "planning-shortest-trap"}[Reproduce a trap with the fewest inputs]
  * {name}`Transitions.findStranded`, {name}`Transitions.Strands`, {name}`Transitions.findStranded_sound`, {name}`Transitions.diagnoseStranded`
*
  * {ref "planning-index-transitions"}[Reuse a transition table for replay and route searches]
  * {name}`Transitions.index`, {name}`Transitions.index_step`, {name}`Transitions.index_actionsAt`, {name}`Transitions.index_effective`, {name}`Transitions.index_system`, {name}`Transitions.index_follow`, {name}`Transitions.index_findRoute`
*
  * {ref "planning-indexed-audit"}[Separate reachable traps from rooms the player cannot enter]
  * {name}`Transitions.auditIndexed`, {name}`Transitions.auditIndexed_eq`, {name}`Network.cannotReach`, {name}`Network.mem_cannotReach`, {name}`Transitions.findStrandedIndexed`, {name}`Transitions.diagnoseStrandedIndexed`, {name}`Transitions.reachableStatesIndexed`
*
  * {ref "planning-repair-escapes"}[Add escape routes at minimum cost]
  * {name}`Transitions.repairEscapes?`, {name}`Transitions.repairEscapesIndexed?`, {name}`Transitions.repairEscapesIndexed_eq`, {name}`Transitions.blockedEscapes`, {name}`Transitions.blockedEscapes_sound`, {name}`Transitions.repairEscapes_spec`, {name}`Transitions.follow_append_rows`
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
  * {name}`Model.softlock`, {name}`System.softlockInputs`, {name}`System.inputsForPath`, {name}`System.softlockInputsBy`, {name}`Model.avoiding`
:::

# Routes and AI
%%%
tag := "tasks-routes-and-ai"
%%%

*Movement, route search and AI*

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
  * {ref "modeling-resolve-contact-and-bound-damping"}[Separate overlapping bodies, sweep a capsule and bound damping error]
  * {name}`Motion.Body.separate`, {name}`Motion.Capsule.sweep`, {name}`Motion.damp`, {name}`Motion.dampAuto`, {name}`Motion.damp_error_bound`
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
  * {name}`System.checkedDepths`, {name}`System.checkDepths`, {name}`System.depthIssues`, {name}`System.DepthSpec.minimal`, {name}`System.checkedDepthsBy`, {name}`System.checkDepthsBy`, {name}`System.depthIssuesBy`
*
  * {ref "planning-list-reachable-states"}[List states reachable within a limit or at any depth]
  * {name}`System.checkedStates`, {name}`System.checkedStatesBy`, {name}`StateReport`
*
  * {ref "planning-check-button-availability"}[Find a rejected button or a hidden input that works]
  * {name}`System.diagnoseAvailability`, {name}`System.diagnoseAvailabilityBy`, {name}`System.diagnoseAvailabilityBy_iff`, {name}`System.diagnoseAvailabilityByIndexed`, {name}`System.diagnoseAvailabilityByIndexed_eq`
*
  * {ref "planning-find-a-missing-menu-input"}[Find the shortest route to a menu that omits an accepted input]
  * {name}`System.findMissingInput`, {name}`System.findMissingInputBy`, {name}`System.findMissingInput_covers`
*
  * {ref "planning-choose-actions-at-each-state"}[Return the shortest route, destination and state diagnostic together]
  * {name}`System.findStateIssueBy`, {name}`System.findStateIssue`, {name}`RouteReport.route`, {name}`RouteReport.map`, {name}`RouteReport.diagnostic`
*
  * {ref "planning-choose-actions-at-each-state"}[Choose actions at each state]
  * {name}`System.findRouteBy`, {name}`System.endpointBy`, {name}`System.routeToBy`, {name}`System.exploreBy`, {name}`System.exploreDepthsBy`, {name}`System.excludesBy_depth`, {name}`System.findRouteBy_unreachable`, {name}`System.findRouteBy_sound_of_coverage`
*
  * {ref "planning-rank-target"}[Choose a single target by distance and health]
  * {name}`bestBy?`, {name}`bestBy?_eq_head?_mergeSort`, {name}`bestBy?_spec`, {name}`preferBy`, {name}`ascending`
*
  * {ref "planning-hear-signal"}[Choose a sound for a guard to investigate before it expires]
  * {name}`Stimulus`, {name}`perceive`, {name}`perceive_eq_none_iff`, {name}`perceive_spec`, {name}`perceiveIndexed`, {name}`perceiveIndexed_eq`, {name}`Network.distance_restrict`, {name}`Memory.recall`, {name}`Memory.recall_eq_none_iff`, {name}`Gate.opened`, {name}`Gate.opened_iff`
*
  * {ref "planning-patrol-radius"}[Check which rooms are beyond a patrol radius]
  * {name}`Network.Walk`, {name}`Network.distance_eq_some_iff`, {name}`Network.distance_eq_none_iff`, {name}`Network.distanceIndexed`, {name}`Network.distanceIndexed_eq`, {name}`Network.unreachableIndexed`, {name}`Network.unreachableIndexed_eq`, {name}`Network.unreachable_eq_filter`
*
  * {ref "planning-nearest-exit"}[Find the nearest exit and replay the route]
  * {name}`Network.route`, {name}`Network.follow`, {name}`Network.route_sound`, {name}`Network.route_le`, {name}`Network.route_length_eq_distance`, {name}`Network.route_minimal`, {name}`Network.route_none_iff`, {name}`Network.follow_walk`
*
  * {ref "verification-ballistic-landing"}[Find the first moving platform under a jump]
  * {name Gamelib.Motion.Flight.first?}`Motion.Flight.first?`, {name Gamelib.Motion.Flight.crossing?}`Motion.Flight.crossing?`, {name Gamelib.Motion.LandingTime.before}`Motion.LandingTime.before`, {name Gamelib.Motion.LandingTime.bounds?}`Motion.LandingTime.bounds?`
*
  * {ref "verification-itinerary"}[Check every route through shared exits]
  * {name Gamelib.Network.itinerary?}`Network.itinerary?`, {name Gamelib.Network.itinerary?_spec}`Network.itinerary?_spec`
*
  * {ref "planning-blocked-route"}[Reroute after a door closes]
  * {name}`Network.BlockedEdge`, {name}`Network.followChecked`, {name}`Network.followChecked_ok_iff`, {name}`Network.followChecked_error_iff`, {name}`Network.follow_append`, {name}`Network.follow_replace`, {name}`Network.route`
*
  * {ref "planning-find-a-reachable-goal"}[Separate a search cutoff from an unreachable goal]
  * {name}`System.findRoute`, {name}`System.checkRoute`, {name}`System.checkRouteBy`
*
  * {ref "systems-all-allocations"}[Check every opening strategy allocation]
  * {name Gamelib.Population.allSettleBy}`Population.allSettleBy`, {name Gamelib.Population.allSettleBy_spec}`Population.allSettleBy_spec`
*
  * {ref "systems-nonlinear-market"}[Distinguish nonlinear decay, cycles and rising prices]
  * {name Gamelib.MarketDynamics.converge}`MarketDynamics.converge`, {name Gamelib.MarketDynamics.diverge}`MarketDynamics.diverge`, {name Gamelib.MarketDynamics.classify}`MarketDynamics.classify`, {name Gamelib.MarketDynamics.oscillates}`MarketDynamics.oscillates`
*
  * {ref "systems-market-convergence"}[Bound the time for prices and balances to settle]
  * {name Gamelib.LinearMarket.contracts}`LinearMarket.contracts`, {name Gamelib.LinearMarket.decay}`LinearMarket.decay`, {name Gamelib.LinearMarket.horizon}`LinearMarket.horizon`, {name Gamelib.LinearMarket.converge}`LinearMarket.converge`
*
  * {ref "systems-strategy-population"}[Forecast multiple strategies and certify a fixed point]
  * {name Gamelib.Population.counts}`Population.counts`, {name Gamelib.Population.updateCounts}`Population.updateCounts`, {name Gamelib.Population.forecastCounts}`Population.forecastCounts`, {name Gamelib.Population.forecast_equilibrium}`Population.forecast_equilibrium`
*
  * {ref "systems-population"}[Forecast adoption with a finite population]
  * {name Gamelib.Population.step}`Population.step`, {name Gamelib.Population.forecast}`Population.forecast`, {name Gamelib.Population.step_error}`Population.step_error`
*
  * {ref "systems-currency-network"}[Bound an entire currency network]
  * {name Gamelib.CurrencyNetwork.stable}`CurrencyNetwork.stable`, {name Gamelib.CurrencyNetwork.advance_within}`CurrencyNetwork.advance_within`
*
  * {ref "systems-coupled-economy"}[Check a shared cap across two currencies]
  * {name Gamelib.EconomyStability.stable}`EconomyStability.stable`, {name Gamelib.EconomyStability.advance_within}`EconomyStability.advance_within`
*
  * {ref "systems-meta-patches"}[Track strategy adoption across patches]
  * {name Gamelib.MetaDynamics.copyBetter}`MetaDynamics.copyBetter`, {name Gamelib.MetaDynamics.advance}`MetaDynamics.advance`, {name Gamelib.MetaDynamics.schedule}`MetaDynamics.schedule`, {name Gamelib.MetaDynamics.copyBetter_improves}`MetaDynamics.copyBetter_improves`
*
  * {ref "modeling-choose-an-action-for-a-finite-horizon"}[Choose an action for a fixed number of turns]
  * {name}`Process.optimize`
*
  * {ref "planning-find-the-cheapest-action-sequence"}[Minimize action costs that depend on state and emitted events]
  * {name}`System.cheapest`, {name}`System.checkCost`
*
  * {ref "planning-price-actions-available-at-each-state"}[Price actions available at each state]
  * {name}`System.cheapestBy`, {name}`System.cheapestWithinBy`, {name}`System.checkCostWithinBy`, {name}`System.pricedFromBy_append`
*
  * {ref "planning-minimize-energy-under-a-deadline"}[Minimize one cost while limiting another]
  * {name}`System.cheapestWithin`, {name}`System.checkCostWithin`, {name}`System.capped`
*
  * {ref "economy-minimize-two-costs"}[Minimize two natural or rational costs]
  * {name}`Pareto.frontier₂`, {name}`Pareto.frontierRat`
*
  * {ref "planning-reuse-local-choices-across-budgets"}[Compare paths with state-dependent choices across budgets]
  * {name}`System.tradeoffsBy`, {name}`System.certifyTradeoffsBy`, {name Gamelib.System.FrontierBySpec.bestWithin}`FrontierBySpec.bestWithin`
*
  * {ref "planning-query-many-budgets"}[Query many budgets]
  * {name}`BudgetIndex.build`, {name}`Tradeoff.index`
*
  * {ref "planning-compare-time-and-energy-across-deadlines"}[Reuse time and energy alternatives across budgets]
  * {name}`System.tradeoffs`, {name}`System.certifyTradeoffs`, {name}`Tradeoff.bestWithin`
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
  * {ref "planning-check-recorded-loop"}[Check whether a recorded run can repeat after setup]
  * {name}`System.checkRun`, {name}`System.checkLoop`, {name}`System.Loops.exactRun`, {name}`System.Loops.exceedsRun`
*
  * {ref "planning-find-a-repeatable-input-sequence"}[Find a repeatable loop or bound consecutive qualifying inputs]
  * {name}`System.findLoop`, {name}`System.longestRun`, {name}`System.Loops.repeatable`
*
  * {ref "planning-detect-a-routine-that-keeps-running"}[Distinguish a running cycle from a search cutoff]
  * {name}`Routine.inspect`, {name}`Orbit.scan`
*
  * {ref "planning-contact-window"}[Bracket a collision between ticks]
  * {name Gamelib.Quadratic.contactWindow}`Quadratic.contactWindow`, {name Gamelib.Quadratic.contactWindow_spec}`Quadratic.contactWindow_spec`, {name Gamelib.Quadratic.contactWindow_none_iff}`Quadratic.contactWindow_none_iff`
*
  * {ref "systems-team-learning"}[Update a noisy observation and optimize team decisions]
  * {name Gamelib.TeamLearning.posterior}`TeamLearning.posterior`, {name Gamelib.TeamLearning.bestPlan?}`TeamLearning.bestPlan?`, {name Gamelib.TeamLearning.Bandit.choose?}`TeamLearning.Bandit.choose?`
*
  * {ref "systems-team-belief"}[Choose a team plan under partial observation]
  * {name Gamelib.Belief.observe}`Belief.observe`, {name Gamelib.Belief.share}`Belief.share`, {name Gamelib.Belief.predict}`Belief.predict`, {name Gamelib.Belief.secure?}`Belief.secure?`
*
  * {ref "planning-resume-exploration"}[Resume a breadth-first search under a state budget]
  * {name Gamelib.System.beginExploreBy}`System.beginExploreBy`, {name Gamelib.System.Exploration.resume}`System.Exploration.resume`, {name Gamelib.System.Exploration.route_sound}`System.Exploration.route_sound`
*
  * {ref "planning-unit-dynamics"}[Advance typed bodies and animation clocks]
  * {name Gamelib.Motion.UnitBody.advanceSamples}`Motion.UnitBody.advanceSamples`, {name Gamelib.UnitClock.convertSpan?}`UnitClock.convertSpan?`, {name Gamelib.Animation.BlendMachine.Cursor.advanceFrames?}`Animation.BlendMachine.Cursor.advanceFrames?`
*
  * {ref "planning-patrol"}[Share a sighting and regroup a patrol]
  * {name Gamelib.Sight.sees}`Sight.sees`, {name Gamelib.Sight.shared}`Sight.shared`, {name Gamelib.Flock.step}`Flock.step`
*
  * {ref "planning-counterattack"}[Plan around a counterattack]
  * {name Gamelib.Process.minimax}`Process.minimax`
*
  * {ref "planning-query-a-distant-tick"}[Query distant ticks on a repeating route]
  * {name}`Orbit.prepare`, {name}`Orbit.Table.get?`, {name}`Routine.timeline`
*
  * {ref "planning-find-the-maximum-reachable-value"}[Find a maximum reachable value and a shortest witness]
  * {name}`System.peak`, {name}`System.peakBy`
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
  * {name}`System.worstRecoveryWhen`, {name}`System.worstRecoveryWhen_sound`, {name}`System.worstRecoveryWhen_replay`, {name}`System.recoveryWhen_optimal`
*
  * {ref "planning-find-the-shortest-setup-that-misses-an-input-budget"}[Find the shortest setup that misses a state-dependent budget]
  * {name}`System.recoveryMiss`, {name}`System.canEscape`, {name}`System.recoveryMiss_pass`
*
  * {ref "planning-find-the-longest-return-to-a-goal"}[Reproduce the longest minimum escape]
  * {name}`System.worstRecovery`, {name}`System.recoveryPath`
:::

*Camera motion and visibility*

:::table +header
*
  * Task
  * API
*
  * {ref "modeling-follow-a-subject-inside-map-bounds"}[Follow a subject inside map bounds]
  * {name}`CameraRig.follow`, {name}`CameraRig.camera`
*
  * {ref "modeling-check-overlapping-camera-shake"}[Check overlapping camera shake]
  * {name}`CameraShake.project`, {name}`CameraShake.firstExcess?`, {name}`Capacity.firstFailure?`, {name}`Capacity.firstFailureDuring?`, {name}`Capacity.firstFailureAfter?`
*
  * {ref "modeling-keep-subjects-visible-during-shake"}[Find the first tick when a shake setting can hide a subject]
  * {name}`CameraShake.firstIssue?`, {name}`CameraShake.firstIssue_first`, {name}`CameraShake.firstSettingIssue?`, {name}`CameraShake.firstSettingIssue_first`, {name}`CameraShake.isClear`, {name}`CameraShake.issues`
*
  * {ref "modeling-keep-several-subjects-inside-screen-windows"}[Keep several subjects inside screen windows]
  * {name}`CameraRig.frame`, {name}`CameraRig.frame_spec`
*
  * {ref "modeling-repair-camera-overlays"}[Hide the fewest panels to keep camera targets visible]
  * {name}`CameraRig.frameRepair`, {name}`CameraRig.blockedOverlays`, {name}`CameraRig.frameRepair_spec`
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
  * {ref "modeling-tick-grid"}[Align a flash and a chime with a video frame]
  * {name}`TickGrid.timeAt`, {name}`TickGrid.tick?`, {name}`TickGrid.ticks?`, {name}`TickGrid.frame?`,
    {name}`TickGrid.ticks?_eq_some_iff`, {name}`TickGrid.frame?_isSome_iff`
*
  * {ref "modeling-common-clock"}[Choose the smallest integer tick rate for video and audio]
  * {name}`TickGrid.minimumRate?`, {name}`TickGrid.minimumRateWithin?`, {name}`TickGrid.minimumRate?_dvd_iff`,
    {name}`TickGrid.fit?`, {name}`TickGrid.frame?`, {name}`TickGrid.frame?_of_fit?_iff`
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
  * {name}`CameraShake.checkMove`, {name}`CameraShake.review`, {name Gamelib.CameraShake.SafeMove}`SafeMove`, {name Gamelib.CameraShake.review_iff}`review_iff`
*
  * {ref "modeling-change-settings-during-a-camera-move"}[Check a camera move under every sequence of shake settings]
  * {name}`CameraShake.withSettings`, {name}`CameraShake.checkAllSettings`, {name}`CameraShake.checkAllSettings_iff`, {name Gamelib.CameraShake.review_withSettings}`review_withSettings`, {name}`Booking.selectBy`, {name}`Timed.SettingIndex.selectBy`
*
  * {ref "modeling-combine-a-list-of-setting-timelines"}[Combine any number of setting timelines]
  * {name}`Timed.combineMany`
:::

*Resource assignments and display schedules*

:::table +header
*
  * Task
  * API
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
  * {ref "modeling-audit-indexed-channels"}[Audit channel changes on long schedules]
  * {name}`Booking.checkStableIndexed`, {name}`consistentBy`, {name}`Booking.auditStableIndexed`, {name}`Booking.auditStableIndexed_eq`, {name}`conflictingPairsBy`
*
  * {ref "modeling-check-a-proposed-slot-assignment"}[Check a proposed slot assignment]
  * {name}`Booking.checkRouting`, {name}`Booking.checkStable`, {name}`Booking.auditRouting`, {name}`Booking.auditStable`
*
  * {ref "modeling-keep-returning-prompts-in-the-same-slot"}[Keep a returning prompt in the same slot]
  * {name}`Booking.routingPeak`, {name}`Booking.routeStable`, {name}`Booking.routeStableOrConflict`, {name}`Booking.minimumStable`, {name}`Booking.stableConflict`
*
  * {ref "modeling-count-distinct-items-on-screen"}[Count distinct items across overlapping UI layers]
  * {name}`Window.bookingsBy`, {name}`Window.activeAt_bookingsBy`
*
  * {ref "modeling-seek-display-runs"}[Seek through a display schedule and inspect multiple review windows]
  * {name}`Window.prepareRuns`, {name}`Window.RunIndex.runAt?`, {name}`Window.RunIndex.coveredUntil`, {name}`Window.RunIndex.overlapping`, {name}`Window.RunIndex.clipRuns`, {name}`Window.RunIndex.gaps`, {name}`Window.RunIndex.subtractRuns`
*
  * {ref "modeling-subtract-blocked-time"}[Clip a display schedule and subtract blocked time]
  * {name}`Window.intersect?`, {name}`Window.clipRuns`, {name}`Window.subtractRuns`, {name}`Window.subtractRuns_spec`
*
  * {ref "modeling-compare-display-coverage"}[Find the first tick when two display schedules differ]
  * {name}`Window.firstDifference?`, {name}`Window.firstDifference?_spec`, {name}`Window.runs_eq_iff`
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
  * {name}`TimeOrder.checkFrom`, {name}`TimeOrder.firstViolation?`, {name}`TimeOrder.sort`, {name}`Timed.compact`, {name}`Timed.compact_sublist`, {name}`Timed.compact_eq_iff`
*
  * {ref "modeling-combine-two-setting-timelines"}[Combine independent assignments at the same tick]
  * {name}`Timed.combine`, {name}`Timed.combine_replay`
*
  * {ref "modeling-seek-through-setting-changes"}[Seek through setting changes]
  * {name}`Timed.latest?`, {name}`Timed.valueAt`, {name}`Timed.sampleValues`, {name}`Timed.prepare`, {name}`Timed.prepare_eq`, {name}`TimeOrder.prepare`, {name}`TimeOrder.Index.range`, {name}`TimeOrder.Index.atTick`, {name}`TimeOrder.Cursor.start`, {name}`TimeOrder.Cursor.advance`, {name}`Timed.Cursor.start`, {name}`Timed.Cursor.advance`, {name}`Timed.Cursor.through`
:::

*Camera routes, placement and checkpoints*

:::table +header
*
  * Task
  * API
*
  * {ref "modeling-search-every-valid-camera-origin"}[Search every valid camera origin]
  * {name}`CameraRig.gridRoute`, {name Gamelib.CameraRig.gridShots}`gridShots`, {name Gamelib.CameraRig.clearRegions}`clearRegions`
*
  * {ref "modeling-route-a-camera-around-a-panel"}[Route a camera around a panel]
  * {name}`CameraRig.checkPath`, {name}`CameraRig.cameraRoute`, {name Gamelib.CameraRig.detours}`detours`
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
  * {ref "modeling-cover-a-board-with-multi-cell-pieces"}[Generate rotated footprints and enumerate exact covers]
  * {name}`Cover.placements`, {name}`Cover.exactFit`, {name}`Cover.solve`, {name}`Cover.mem_solve_iff_validate`
*
  * {ref "modeling-check-a-saved-inventory-layout"}[Check a saved layout and recover unused cells]
  * {name}`Cover.validate?`, {name}`Cover.Fits`, {name}`Cover.validate_iff`, {name}`Cover.pack_iff_validate`
*
  * {ref "modeling-pack-an-inventory-with-spare-cells"}[Pack multi-cell items with optional rotation and required cells]
  * {name}`Cover.pack?`, {name}`Cover.pack_iff`
*
  * {ref "planning-grid-dash"}[Stop a grid dash before a wall or map edge]
  * {name}`FloorPlan.dash`, {name}`FloorPlan.dash_spec`, {name}`FloorPlan.dash_full_iff`
*
  * {ref "modeling-test-a-doorway-with-different-footprints"}[Check whether an actor fits through a doorway]
  * {name}`FloorPlan.route`, {name}`FloorPlan.follow`
*
  * {ref "modeling-checkpoint-crossings"}[Score race checkpoints strictly before a collision]
  * {name}`Crossing.Trigger`, {name}`Crossing.fraction?`, {name}`Crossing.sweep`,
    {name}`Crossing.ranked_ties`, {name}`Crossing.sweep_cutoff`, {name}`Crossing.fraction?_split`
*
  * {ref "modeling-finite-gates"}[Count a checkpoint only in the lane the car crosses]
  * {name}`Crossing.Gate`, {name}`Crossing.Gate.trigger?`, {name}`Crossing.sweepGates`
*
  * {ref "modeling-checkpoint-path"}[Find checkpoint times between uneven position samples]
  * {name}`Crossing.Sample`, {name}`Crossing.sweepPath`, {name}`Crossing.sweepPath_isSome_iff`,
    {name}`Crossing.sweepPath_append`, {name}`Crossing.sweepPath_cutoff`, {name}`Crossing.sweepPath_ordered`, {name}`Crossing.sweepPath_bounds`
*
  * {ref "modeling-time-trial-step"}[Stop a time trial at the finish tick within a frame]
  * {name}`TimeTrial.State.sweep`, {name}`TimeTrial.State.advance`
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

*Modifiers, balances and spending policies*

:::table +header
*
  * Task
  * API
*
  * {ref "modeling-combine-stat-modifiers"}[Combine stat modifiers and find the choices that reach each extreme]
  * {name}`Modifier.bounds`, {name}`Tuning.validWith`
*
  * {ref "modeling-keep-a-resource-within-its-limits"}[Find the first recovery or depletion threshold by a deadline]
  * {name}`Tuning.Level.waitFor`, {name}`TimedEffect.timeToLevel?`, {name}`Capacity.FirstAt.by_deadline`
*
  * {ref "modeling-keep-a-resource-within-its-limits"}[Cap resource recovery and depletion each tick]
  * {name}`TimedEffect.balance`, {name}`Tuning.Level.evolve`, {name}`Capacity.foldSpans`
*
  * {ref "modeling-find-the-first-time-a-total-reaches-a-target"}[Find the earliest cumulative target crossing]
  * {name}`TimedEffect.timeTo?`, {name}`Capacity.firstTotal?`, {name}`Capacity.FirstTotal.by_deadline`
*
  * {ref "modeling-spawn-tick"}[Choose a low-cost spawn tick and identify overlapping events]
  * {name}`NatRange.minCost?`, {name}`NatRange.minCost_spec`, {name}`indicesWhere`, {name}`indicesWhere_eq`, {name}`Window.active`
*
  * {ref "modeling-schedule-temporary-stat-changes"}[Sum a signed rate or count ticks above a threshold]
  * {name}`TimedEffect.total`, {name}`TimedEffect.uptime`, {name}`Capacity.integralRatOn`
*
  * {ref "modeling-fit-the-most-requests-into-a-fixed-number-of-slots"}[Maximize complete requests under a slot limit]
  * {name}`Window.select`, {name}`TimedEffect.selectKey`, {name}`TimedEffect.selectSources`, {name}`TimedEffect.selectKey_finished`
*
  * {ref "modeling-size-a-stack-limit"}[Size stack limits and identify peak requests]
  * {name}`TimedEffect.requiredLimit`, {name Gamelib.TimedEffect.peakSources}`peakSources`, {name Gamelib.TimedEffect.noBlocks_iff}`noBlocks_iff`, {name}`TimedEffect.count_eq_demand_iff`
*
  * {ref "modeling-explain-a-blocked-or-replaced-effect"}[Identify blocked requests and trace replacements]
  * {name}`TimedEffect.audit`, {name}`TimedEffect.Audit.decision?`, {name}`TimedEffect.Audit.firstBlocked?`, {name}`TimedEffect.audit_entry`, {name}`TimedEffect.audit_map`
*
  * {ref "modeling-schedule-temporary-stat-changes"}[Schedule temporary stat changes and find the first violation]
  * {name}`TimedEffect.compile`, {name}`TimedEffect.valueInRange`, {name}`TimedEffect.firstFailure?`, {name}`TimedEffect.firstRangeFailure?`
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
  * {name}`Ledger.findIssue`, {name}`Exchange.discrepancy?`, {name}`Ledger.auditIndexed`, {name}`Exchange.discrepancyIndexed?`, {name}`Exchange.inventoryCounts`
*
  * {ref "economy-track-balances-when-payouts-vary-by-outcome"}[Track balances when payouts vary by outcome]
  * {name}`FirstHit.stockOutcomes`, {name}`FirstHit.PayoutAttempt`
*
  * {ref "economy-fund-repeated-attempts-with-several-resources"}[Fund repeated attempts with several resources and refunds]
  * {name}`FirstHit.minimumStock`, {name}`FirstHit.minimumGrant`, {name}`FirstHit.stockDraw`, {name}`Exchange.affordablePrefix`
*
  * {ref "finite-find-the-fewest-attempts-at-a-fixed-budget"}[Find the fewest attempts at a fixed budget]
  * {name}`AttemptMenu.reaches`, {name}`AttemptMenu.reachesCached`, {name}`AttemptMenu.minimumAttempts`, {name}`Threshold.findGrowing?`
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
  * {name}`AttemptMenu.solve`, {name}`AttemptMenu.solveMany`, {name}`AttemptMenu.solveEfficient`, {name}`AttemptMenu.solveEfficientMany`, {name}`AttemptMenu.minimumBudgetCached`, {name}`AttemptMenu.Recurrence.prepareOnDemand`, {name}`AttemptMenu.Recurrence.prepareManyOnDemand`
*
  * {ref "finite-choose-the-best-draw-after-each-result"}[Maximize success within a budget and an attempt limit]
  * {name}`AttemptMenu.best`, {name}`AttemptMenu.best_choice_eq_find`, {name}`AttemptMenu.policy`, {name}`AttemptMenu.minimumBudget`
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
  * {name}`AttemptPolicy.firstChange`, {name}`AttemptPolicy.followTickets`, {name}`AttemptPolicy.followTickets_snoc`, {name}`AttemptPolicy.changeAt`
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
:::

*Reward odds and draws*

:::table +header
*
  * Task
  * API
*
  * {ref "modeling-measure-success-over-repeated-attempts"}[Compute success probability and variance after repeated attempts]
  * {name}`Distribution.evolve`, {name}`Distribution.variance`, {name}`Distribution.given`
*
  * {ref "finite-weighted-reward"}[Compute a reward table’s mean and chance of loss]
  * {name}`Distribution.expectation`, {name}`Distribution.probability`, {name}`Distribution.matchingTickets`
*
  * {ref "finite-compare-rewards-after-a-win"}[Compare rewards after a win]
  * {name}`Distribution.given`, {name}`Distribution.probabilityGiven?`, {name}`Distribution.expectationGiven?`, {name}`Distribution.expectation_given`, {name}`Distribution.bayes`
*
  * {ref "finite-combine-weighted-draws"}[Combine conditional and independent draws]
  * {name}`Distribution.bind`, {name}`Distribution.productWith`
*
  * {ref "finite-prove-a-mean-stays-constant-over-time"}[Prove a mean stays constant over time]
  * {name}`Distribution.expectation_evolve_of_step`, {name}`Distribution.evolve_add`, {name}`Distribution.evolve_add_of_stable`, {name}`Distribution.evolve_add_of_periodic`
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
  * {name}`Distribution.ticketFor`, {name}`Distribution.draw?`, {name}`Distribution.countTickets`, {name}`Distribution.drawFrom?`
*
  * {ref "finite-compare-two-versions-of-a-reward-table"}[Find the largest change in the probability of any group of rewards]
  * {name}`Distribution.totalVariation`, {name}`Distribution.increases`, {name}`Distribution.totalVariation_bind_le`
*
  * {ref "finite-check-displayed-reward-probabilities"}[Check displayed reward probabilities against the draw table]
  * {name Gamelib.Distribution.rates}`Distribution.rates`, {name Gamelib.Distribution.sum_filter_rates}`Distribution.sum_filter_rates`, {name Gamelib.ProbabilityText.labels}`ProbabilityText.labels`, {name Gamelib.ProbabilityText.labelsIndexed}`ProbabilityText.labelsIndexed`, {name Gamelib.ProbabilityText.labelsIndexed_eq}`ProbabilityText.labelsIndexed_eq`, {name Gamelib.ProbabilityText.audit}`ProbabilityText.audit`, {name Gamelib.ProbabilityText.auditOrdered}`ProbabilityText.auditOrdered`, {name Gamelib.ProbabilityText.auditOrdered_perm}`ProbabilityText.auditOrdered_perm`, {name Gamelib.TableAudit.diagnoseOrdered}`TableAudit.diagnoseOrdered`
*
  * {ref "finite-merge-repeated-outcomes"}[Merge repeated outcomes and preserve probabilities]
  * {name}`Distribution.ofEntries?`, {name}`Distribution.totalWeight`, {name}`Distribution.compact`, {name}`Distribution.compactIndexed`, {name}`Distribution.ratesIndexed`, {name}`Distribution.ratesIndexed_eq`, {name}`Distribution.probability_compact`
*
  * {ref "finite-first-key"}[Measure the wait for a key that the player can spend]
  * {name}`FirstHit.reached_project`, {name}`FirstHit.atStep_project`, {name}`FirstHit.expectedSteps_project`, {name}`FirstHit.minimumDeadline_project`, {name}`FirstHit.runUntil_probability_project`, {name}`FirstHit.runUntil_expectation_project`
*
  * {ref "finite-stop-collection"}[Distinguish a first success on a particular step from success by that step]
  * {name}`FirstHit.atStep`, {name}`FirstHit.atStep_succ`, {name}`FirstHit.sum_atStep`
*
  * {ref "finite-stop-collection"}[Estimate the mean attempt count and the cost of one more attempt]
  * {name}`FirstHit.expectedSteps`, {name}`FirstHit.expectedSteps_succ`, {name}`FirstHit.expectedSteps_bounds`, {name}`FirstHit.expectedSteps_of_reached`
*
  * {ref "finite-stop-collection"}[Find the time and state at first success or timeout]
  * {name}`FirstHit.runUntil`, {name}`FirstHit.reached`, {name}`FirstHit.minimumDeadline`
*
  * {ref "finite-project-ownership"}[Prove that an ownership flag preserves the chance of finding an item]
  * {name}`FirstHit.Streak.rewards_probability_project`, {name}`FirstHit.Streak.rewards_expectation_project`, {name}`FirstHit.Streak.RewardPolicy.outcomes_probability_project`, {name}`FirstHit.Streak.RewardPolicy.outcomes_expectation_project`
*
  * {ref "finite-inventory-odds"}[Change drop rates after collecting an item]
  * {name}`FirstHit.Streak.RewardPolicy`, {name}`FirstHit.Streak.RewardPolicy.outcomes`, {name}`FirstHit.Streak.RewardPolicy.chance_one`
*
  * {ref "finite-record-guaranteed-drops"}[Track individual items and inventory after guaranteed draws]
  * {name}`FirstHit.Streak.Guaranteed.check`, {name}`FirstHit.Streak.Guaranteed.check_iff_probability`, {name}`FirstHit.Streak.rewards`, {name}`FirstHit.Streak.advanceRewards`
*
  * {ref "finite-forced-draw-cost"}[Check when reaching a target agrees with meeting it at the deadline]
  * {name}`FirstHit.reached_eq_evolve`, {name}`FirstHit.Streak.chance_eq_reached`, {name}`FirstHit.Streak.chance_first`
*
  * {ref "finite-forced-draw-cost"}[Compare a fixed draw limit with a guaranteed next reward]
  * {name}`FirstHit.Streak.reached_eq_probabilityBy`, {name}`FirstHit.Streak.reached_after_schedule`, {name}`FirstHit.Streak.expectedSteps_eq_expectedAttempts`, {name}`FirstHit.Streak.expectedSteps_after_schedule`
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
  * {name}`Lineup.jointProbability`, {name}`Lineup.conditionalProbability`, {name}`Lineup.pairCount`
*
  * {ref "finite-calculate-event-odds-for-one-week"}[Calculate event odds in a shuffled schedule]
  * {name}`Lineup.slotProbability`, {name}`Lineup.slotCount`
*
  * {ref "finite-pick-one-event-per-group-and-shuffle-the-schedule"}[Assign shuffled events to distinct slots and replay them]
  * {name}`Lineup.schedule`, {name}`Lineup.scheduleIssue`, {name}`Lineup.ticketForSchedule`
*
  * {ref "finite-pick-one-event-per-group-and-shuffle-the-schedule"}[Pick one card per group and shuffle the schedule]
  * {name}`Lineup.pickAt?`, {name}`Lineup.matchesSlot`, {name}`Lineup.draw`, {name}`Lineup.count`, {name}`Lineup.ticketFor`
*
  * {ref "finite-encode-by-value"}[Encode long draw requests by card value]
  * {name}`Deck.ticketsForIndexed`, {name}`Deck.ticketsForIndexed_eq`
*
  * {ref "finite-indexed-deck"}[Draw by remaining position and branch from a previous turn]
  * {name}`Deck.prepare`, {name}`Deck.Index.draw?`, {name}`Deck.Index.size`, {name}`Deck.Index.toList`
*
  * {ref "finite-replay-an-ordered-draw"}[Replay card draws and recover tickets from original positions]
  * {name}`Deck.deal`, {name}`Deck.recover_tickets`
*
  * {ref "finite-replay-an-ordered-draw"}[Report the first invalid ticket while replaying a draw log]
  * {name}`Deck.dealChecked`, {name}`Deck.firstInvalid`, {name}`Deck.dealChecked_error_iff`
*
  * {ref "finite-replay-an-ordered-draw"}[Check whether a deck can supply a requested sequence]
  * {name}`Deck.ticketsFor`, {name}`Deck.ticketsFor_iff`, {name}`Deck.ticketsFor_exists_iff`
:::

*Production, crafting and strategy*

:::table +header
*
  * Task
  * API
*
  * {ref "economy-find-repeatable-gains"}[Find a repeatable profit within a starting budget]
  * {name}`System.profitable`, {name}`System.opportunity`, {name}`System.findTraceResult`, {name}`Trace.actions`
*
  * {ref "economy-reward-increase"}[Find the first reward decrease or increase above a cap]
  * {name}`Growth.value`, {name}`Growth.firstJump`, {name}`Growth.firstJump_eq_some_iff`
*
  * {ref "economy-fund-a-sequence-of-payments"}[Compute the starting reserve for a plan]
  * {name}`Budget.required`, {name}`Budget.required_append`, {name}`Budget.closing?`, {name}`Budget.closing_append`, {name}`Budget.solvent_iff`
*
  * {ref "economy-sum-production-and-consumption-over-many-cycles"}[Sum resource changes over repeated cycles]
  * {name}`Orbit.Table.totals`, {name}`Orbit.Totals.get?`
*
  * {ref "economy-size-a-reserve-for-repeated-production"}[Size a sustainable reserve or quantify recurring losses]
  * {name}`Orbit.Totals.reserve`, {name}`Orbit.Reserve.canFund?`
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
  * {ref "economy-check-crafting-and-exchanges-across-several-resources"}[Find a production cycle or bound each resource]
  * {name}`Exchange.canPay`, {name}`Exchange.runChecked`, {name}`Exchange.audit`, {name}`Exchange.required`, {name}`Exchange.plan`
*
  * {ref "economy-indexed-settlement"}[Settle many resource kinds and locate the first unpaid exchange]
  * {name}`Exchange.settleIndexed`, {name}`Exchange.runIndexed`, {name}`Exchange.runIndexed_eq`, {name}`Exchange.runIndexed_append`
*
  * {ref "economy-move-items-between-fixed-slots"}[Split, merge or swap stacks in fixed slots]
  * {name}`SlotBag.applyEdit`, {name}`SlotBag.replay`
*
  * {ref "economy-partial-pickup"}[Split a pickup between a partial stack and the ground]
  * {name}`StackBag.roomFor`, {name}`StackBag.pickup`, {name}`StackBag.applyPickup`, {name}`StackBag.pickup_spec`,
    {name}`StackBag.roomForIndexed`, {name}`StackBag.pickupIndexed`, {name}`StackBag.applyPickupIndexed`,
    {name}`StackBag.applyPickups`, {name}`StackBag.applyPickupsIndexed`
*
  * {ref "economy-check-stack-limits-after-crafting"}[Check whether a recipe fits after merging item stacks]
  * {name}`StackBag.occupancy`, {name}`StackBag.settle`,
    {name}`StackBag.packIndexed`, {name}`StackBag.occupancyIndexed`, {name}`StackBag.settleIndexed`
*
  * {ref "economy-check-production"}[Check a fixed recipe sequence against a final inventory goal]
  * {name}`Exchange.checkProduction`, {name}`Exchange.requiredFor`, {name}`Exchange.checkProduction_iff`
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
  * {ref "finite-generator-screen"}[Audit generated maps and compare layout diversity]
  * {name}`Distribution.screen`, {name}`GeneratorScreen.audit`, {name}`Distribution.audit_diversity`
*
  * {ref "finite-compare-possible-and-inevitable-progress"}[Check whether every reachable state has a route to the goal]
  * {name}`Model.playable`, {name}`Model.playable?`, {name}`Model.trapRegion?`, {name}`Model.holds`
*
  * {ref "finite-estimate-progression-and-audit-generated-content"}[Solve for a stationary distribution or check a proposed one]
  * {name}`Chain.stationary`, {name}`Chain.invariantLaw`, {name}`Chain.stationary_sound`
*
  * {ref "verification-markov-power"}[Compute an exact probability at a distant tick]
  * {name Gamelib.Chain.power}`Chain.power`, {name Gamelib.Chain.power_expectation}`Chain.power_expectation`, {name Gamelib.Chain.withinFast}`Chain.withinFast`, {name Gamelib.Chain.withinFast_eq}`Chain.withinFast_eq`
*
  * {ref "finite-separate-successful-runs-from-abandoned-attempts"}[Find why a deadline table rejects the state list]
  * {name}`Chain.support_valid_iff`, {name}`Chain.byStep_eq_none_iff`
*
  * {ref "finite-which-outcome-comes-first"}[Find the first outcome when restarts are possible]
  * {name}`Chain.firstOutcome`, {name}`Chain.absorb`
*
  * {ref "finite-separate-successful-runs-from-abandoned-attempts"}[Prove probability bounds and read the increase between two deadlines]
  * {name}`Chain.byStep_bounds`, {name}`Chain.byStep_mono`, {name}`Chain.byStep_increment`
*
  * {ref "finite-separate-successful-runs-from-abandoned-attempts"}[Calculate mean play time from a cumulative probability table]
  * {name}`Chain.byStep_expectedSteps`, {name}`FirstHit.expectedSteps_eq_sum`
*
  * {ref "finite-separate-successful-runs-from-abandoned-attempts"}[Compare successful runs with all attempts]
  * {name}`Chain.passage`, {name}`Chain.hitting`, {name}`Chain.byStep`
*
  * {ref "finite-check-a-strategy-profile"}[Test a proposed strategy against unilateral changes]
  * {name}`Contest.pureEquilibria`, {name}`Contest.nash`, {name}`Contest.balanced`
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
  * {ref "finite-commit-an-event-cascade"}[Commit a chain of reactions only if it finishes within budget]
  * {name}`Reaction`, {name}`System.react`
*
  * {ref "systems-settle-relationship-changes-at-scene-boundaries"}[Combine relationship changes and suppress duplicate rewards]
  * {name}`Standing.settle`, {name}`Standing.system`, {name}`Standing.signal_keys`
*
  * {ref "systems-diagnose-circular-prerequisites"}[Identify unlocks blocked by circular prerequisites]
  * {name}`Unlock.blocked`, {name}`Unlock.unreachable`
*
  * {ref "systems-grant-a-reward-once-and-track-re-entry"}[Distinguish first rewards, lost access and re-entry]
  * {name}`Milestone.system`, {name}`Milestone.activeKeys`, {name}`Milestone.replay_rewards`
*
  * {ref "systems-batch-purchase"}[Cancel payment and receipts if delivery fails]
  * {name}`Effect.batch`, {name}`Effect.batch_append`, {name}`Effect.batch_flatten`
*
  * {ref "systems-quest-parcel"}[Deliver a quest reward and play its cues only on success]
  * {name}`Effect.focus`, {name}`Effect.focus_batch`, {name}`StackBag.applyPickup`
*
  * {ref "systems-quest-parcel-proof"}[Prove delivery and cue behavior for every starting quantity]
  * {name}`StackBag.occupancy_ok_iff`, {name}`StackBag.stacks_le_iff`, {name}`Animation.Layer.eventSlice_eq`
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
  * {ref "systems-retry-a-timed-out-submission"}[Verify the queued keys and payloads after replaying a batch without dispatching it]
  * {name}`Outbox.enqueueMany_keys`, {name}`Outbox.enqueueMany_lookup`, {name}`Outbox.runFrom_enqueueMany`, {name}`Outbox.replay_enqueueMany`
*
  * {ref "systems-retry-a-timed-out-submission"}[Queue a batch of submissions and keep the first payload for each key]
  * {name}`Outbox.enqueueMany`, {name}`Outbox.enqueueMany_eq`, {name}`Outbox.enqueueMany_append`, {name}`Outbox.enqueueMany_valid`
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
  * {name Gamelib.Leaderboard.Index.ranks}`Index.ranks`, {name Gamelib.Leaderboard.Index.rankCount}`Index.rankCount`, {name Gamelib.Leaderboard.Index.rankOffset}`Index.rankOffset`
*
  * {ref "systems-reuse-a-leaderboard-across-player-queries"}[Page through standings and center the display on a player]
  * {name Gamelib.Leaderboard.Direction.higher}`Leaderboard.higher`, {name}`Leaderboard.index`, {name Gamelib.Leaderboard.Index.page}`Index.page`, {name Gamelib.Leaderboard.Index.around}`Index.around`
*
  * {ref "systems-rank-lower-times-first"}[Rank lower times or penalties in their original units]
  * {name Gamelib.Leaderboard.Direction.lower}`Leaderboard.lower`, {name}`Leaderboard.rows`, {name}`Leaderboard.view`
*
  * {ref "systems-rank-personal-bests-and-display-ties"}[Rank personal bests and show a player outside the top rows]
  * {name}`Leaderboard.rows`, {name}`Leaderboard.rankSorted`, {name}`Leaderboard.view`
*
  * {ref "systems-save-a-time-trial-after-the-final-lap"}[Check lap order, resume a time trial and update personal records]
  * {name}`TimeTrial.run`, {name}`TimeTrial.finish`, {name Gamelib.TimeTrial.Result.updated}`Result.updated`
*
  * {ref "systems-save-and-resume-relationship-history"}[Save relationship history and replay long campaigns]
  * {name Gamelib.Standing.Index.system}`Standing.Index.system`, {name Gamelib.Standing.Index.load?}`Index.load?`, {name Gamelib.Standing.Index.loadIndexed?}`Index.loadIndexed?`, {name Gamelib.Standing.Index.loadIndexed?_eq}`Index.loadIndexed?_eq`, {name Gamelib.nodupIndexed}`nodupIndexed`, {name Gamelib.Standing.Index.loadChecked}`Index.loadChecked`, {name Gamelib.Standing.Index.LoadIssue}`Index.LoadIssue`, {name Gamelib.Standing.Index.loadChecked_toOption}`Index.loadChecked_toOption`, {name Gamelib.Standing.Index.resume_eq}`Index.resume_eq`
*
  * {ref "systems-compare-saved-rows-with-a-trusted-checkpoint"}[Locate missing, duplicate or changed save rows]
  * {name Gamelib.TableAudit.diagnose}`TableAudit.diagnose`, {name Gamelib.TableAudit.diagnoseOrdered}`TableAudit.diagnoseOrdered`, {name Gamelib.Standing.Index.rebuild}`Standing.Index.rebuild`, {name Gamelib.Standing.Index.saveSorted}`Standing.Index.saveSorted`, {name Gamelib.Standing.Index.saveSorted_perm}`Standing.Index.saveSorted_perm`, {name Gamelib.Standing.Index.load_saveSorted}`Standing.Index.load_saveSorted`, {name Gamelib.Standing.Index.resume_sorted_eq}`Standing.Index.resume_sorted_eq`
*
  * {ref "systems-save-slot-restart"}[Check which save survives a failed write and a restart]
  * {name}`SaveSlot.write`, {name}`SaveSlot.Outcome`, {name}`SaveSlot.read`, {name}`SaveSlot.restart`, {name}`respond`
*
  * {ref "systems-recover-prebattle-save"}[Recover a damaged prebattle save without changing the regular save]
  * {name}`SaveSlots.write`, {name}`SaveSlots.index`, {name}`SaveSlots.get`, {name}`SaveSlots.restart`, {name}`SaveSlot.recover`, {name}`SaveSlot.Recovery`, {name}`SaveCodec.readChecked`
*
  * {ref "systems-save-envelope"}[Check the version and checksum before decoding a save]
  * {name}`SaveCodec.enveloped`, {name}`SaveCodec.readEnvelope`, {name}`SaveCodec.enveloped_restores_iff`, {name}`SaveCodec.checkExact`
*
  * {ref "assets-restore-equipped-icon"}[Check the equipped item and its rebuilt icon at each save point]
  * {name}`SaveCodec.checkRestore`, {name}`SaveCodec.firstRestoreIssue?`, {name}`SaveCodec.Restores`, {name}`SaveCodec.restores_iff_firstRestoreIssue`
*
  * {ref "systems-check-a-save-format-for-lost-progress"}[Identify changed saves and pairs of states with identical data]
  * {name}`SaveCodec.findLoss`, {name}`SaveCodec.diagnoseLoss`, {name}`SaveCodec.diagnoseLossBy`, {name}`SaveCodec.findCollisionIndexed`
*
  * {ref "systems-check-gameplay-after-a-partial-save"}[Detect changed gameplay after a partial save]
  * {name}`SaveCodec.inspectReloads`, {name}`SaveCodec.firstLoss`, {name}`SaveCodec.findDrift`, {name}`Observation.findDifference`, {name}`Observation.diagnose`
*
  * {ref "systems-check-gameplay-after-a-partial-save"}[Find reloads that fix an observed difference]
  * {name}`SaveCodec.singleRepairs`, {name}`SaveCodec.repairRecord`
*
  * {ref "systems-check-converted-save"}[Detect lost progress or equipment before writing an upgraded save]
  * {name}`Migration.checkedConvert`, {name}`Migration.checkedWrite`, {name}`Migration.checkpointIssue?`, {name}`Migration.resume_checked`
*
  * {ref "systems-batch-save-upgrades"}[Convert existing saves and locate failed records]
  * {name}`Migration.checkedBatch`, {name}`Migration.conversionIssues`, {name}`Migration.checkedBatch_error_iff_head`
*
  * {ref "systems-search-save-upgrades"}[Find the shortest route to a broken checkpoint upgrade]
  * {name}`Migration.findCheckpointIssue`, {name}`Migration.findCheckpointIssueBy`, {name}`Migration.checkpoints_of_unreachable`
*
  * {ref "finite-compare-save-upgrade-paths"}[Compare a direct upgrade with one that writes an intermediate save]
  * {name}`Migration.thenUpgrade`, {name}`Migration.convertSave_chain`, {name}`Migration.resume_converted_chain`
*
  * {ref "systems-check-saves-across-game-versions"}[Check save compatibility across releases]
  * {name}`Migration.findFailure`, {name}`Migration.resume`
*
  * {ref "modeling-rematch"}[Wait for distinct rematch votes and connected players]
  * {name}`ReadyCheck.submit`, {name}`ReadyCheck.missing`, {name}`ReadyCheck.advance`
*
  * {ref "modeling-rematch-serials"}[Reject a late rematch vote after a withdrawal]
  * {name}`ReadyCheck.Sequenced.submit`, {name}`ReadyCheck.Sequenced.advance`, {name}`ReadyCheck.Sequenced.deliver`, {name}`ReadyCheck.Sequenced.deliver_preserves`, {name}`ReadyCheck.Sequenced.deliver_winner`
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
  * {name}`Assembly.placeAt`, {name}`Assembly.preparePlacements`, {name}`Assembly.placeAt_error_iff`, {name}`Rigid3.attach`, {name}`Rigid3.relativeTo`
*
  * {ref "assets-rotate-a-model-and-its-attachment-points"}[Sample a 3D orientation and rotate attachment offsets]
  * {name}`Rotation3.mix`, {name}`Rotation3.rotate`, {name}`Rotation3.compose`
*
  * {ref "assets-rotate-across-zero-or-keep-full-turns"}[Interpolate a heading across zero or preserve whole turns]
  * {name}`Circular.wrap`, {name}`Circular.delta`, {name}`Animation.Layer.circular`
*
  * {ref "assets-seek-emission"}[Seek one event or a slice across many clip loops]
  * {name}`Animation.Layer.eventAt?`, {name}`Animation.Layer.eventAt?_eq`, {name}`Animation.Layer.eventSlice`, {name}`Animation.Layer.eventSlice_eq`
*
  * {ref "assets-repeat-markers-after-an-intro"}[Repeat clip markers after an intro]
  * {name}`Window.loopEvents`, {name}`Window.loopEventCount`, {name}`Window.loopEvents_append`
*
  * {ref "assets-choose-one-footstep-track-during-a-crossfade"}[Choose one marker source during a crossfade]
  * {name}`Animation.MarkerTrack.leader`, {name}`Animation.MarkerTrack.events`
*
  * {ref "assets-emit-footsteps-across-playback-updates"}[Emit clip markers across loops, cuts and skipped ticks]
  * {name}`Animation.Clip.markers`, {name}`Animation.Layer.events`, {name}`Animation.Layer.eventCount`, {name}`Animation.Layer.markerCount`
*
  * {ref "assets-find-the-next-marker-after-a-pause"}[Find the next marker after a pause]
  * {name}`PlaybackClock.toEventGrid`, {name}`EventGrid.through`, {name}`EventGrid.nextIndex?`, {name}`EventGrid.clipIndices`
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
  * {ref "assets-trigger-particles-from-animation-markers"}[Trigger particles at each occurrence of a looping marker]
  * {name}`Particle.trigger`, {name}`Particle.stopAt`, {name}`Particle.loadAt`
*
  * {ref "assets-window-peak"}[Find the earliest maximum and the first tick over budget]
  * {name}`Window.peakBy`, {name}`Window.firstAbove`, {name}`Window.peakBy_eq`, {name}`Window.firstAbove_eq`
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
  * {name}`Particle.loopOverloadReport`, {name}`Particle.loopOverloadReportIn`, {name}`Particle.loopContributions`, {name}`Particle.loopContributionsUntil`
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
  * {name}`Assembly.contentAlternatives`, {name}`Assembly.ContentAlternative.coveredBy`, {name Gamelib.Assembly.contentAlternatives_withWaivers}`contentAlternatives_withWaivers`, {name Gamelib.Assembly.contentAlternatives_waive}`contentAlternatives_waive`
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
  * {name}`Assembly.foldPath`, {name}`Assembly.inspectChain`, {name}`Assembly.Index.inspectChain`, {name}`PathFailure`
*
  * {ref "assets-check-inherited-opacity-along-a-mount-path"}[Check the contrast of a shared asset at each placement]
  * {name}`Assembly.contrastAt`, {name}`Assembly.Index.contrastAt`, {name}`Assembly.contrastAt_iff`, {name}`Assembly.contrastAt_stable`
*
  * {ref "assets-check-inherited-opacity-along-a-mount-path"}[Check inherited opacity along a mount path]
  * {name}`Assembly.lineage`, {name}`Assembly.opacityAt`, {name}`Assembly.checkOpacity`
*
  * {ref "modeling-swatch-budget"}[Limit an RGB edit to the nearest approved swatch within budget]
  * {name}`RGB.distanceSq`, {name}`RGB.nearest?`, {name}`RGB.nearestWithin?`
*
  * {ref "assets-check-a-character-and-its-mounted-assets"}[Check mounted assets, palettes and allowed slots]
  * {name}`Assembly.audit`, {name}`VisualRule`
*
  * {ref "assets-find-appearance-issue"}[Find a shortest route to a broken attachment or a visual mismatch]
  * {name}`Assembly.firstAppearanceIssue?`, {name}`Assembly.findAppearanceIssue`, {name}`Assembly.findAppearanceIssue_found`, {name}`Assembly.appearance_of_unreachable`
*
  * {ref "assets-inspect-mounted-loadout"}[Check mounted revisions and compare the measured colors of a blade and its HUD icon]
  * {name Gamelib.AssetEvidence}`AssetEvidence`, {name Gamelib.Inspection.evidenceIssue?}`Inspection.evidenceIssue?`, {name Gamelib.Assembly.evidenceIssue?}`Assembly.evidenceIssue?`, {name Gamelib.AssetEvidence.index}`AssetEvidence.index`, {name Gamelib.Assembly.Index.evidenceIssue?}`Assembly.Index.evidenceIssue?`, {name Gamelib.Assembly.index_evidenceIssue?}`Assembly.index_evidenceIssue?`, {name Gamelib.Assembly.pairEvidenceIssue?}`Assembly.pairEvidenceIssue?`, {name Gamelib.Assembly.Index.pairEvidenceIssue?}`Assembly.Index.pairEvidenceIssue?`, {name Gamelib.Assembly.index_pairEvidenceIssue?}`Assembly.index_pairEvidenceIssue?`
*
  * {ref "assets-radical-joint"}[Keep an irrational elbow position or bound the error]
  * {name Gamelib.Animation.TwoBone.solveRadical?}`Animation.TwoBone.solveRadical?`, {name Gamelib.Animation.TwoBone.solveApprox?}`Animation.TwoBone.solveApprox?`, {name Gamelib.Radical.sqrtBounds?}`Radical.sqrtBounds?`, {name Gamelib.Animation.TwoBone.Bend.world}`Animation.TwoBone.Bend.world`, {name Gamelib.Animation.TwoBone.Bend.bounds?}`Animation.TwoBone.Bend.bounds?`
*
  * {ref "assets-unit-direction"}[Check a spotlight cone without rounding directions]
  * {name Gamelib.UnitDirection.ofVector}`UnitDirection.ofVector`, {name Gamelib.UnitDirection.cosine}`UnitDirection.cosine`, {name Gamelib.RootRatio.atLeast}`RootRatio.atLeast`, {name Gamelib.RootRatio.bounds?}`RootRatio.bounds?`
*
  * {ref "planning-free-ik"}[Reach a target without intermediate pins]
  * {name Gamelib.Animation.FreeIK.solve?}`Animation.FreeIK.solve?`, {name Gamelib.Animation.FreeIK.Step.bounds?}`Animation.FreeIK.Step.bounds?`
*
  * {ref "planning-guided-ik"}[Pin a five-link arm at three points]
  * {name Gamelib.Animation.GuidedIK.Span}`Animation.GuidedIK.Span`, {name Gamelib.Animation.GuidedIK.solve?}`Animation.GuidedIK.solve?`
*
  * {ref "assets-solve-and-blend"}[Solve a chain and blend animation states]
  * {name Gamelib.Animation.MotionChain.autoSolve?}`Animation.MotionChain.autoSolve?`, {name Gamelib.Animation.BlendMachine.trigger}`Animation.BlendMachine.trigger`, {name Gamelib.Animation.BlendMachine.sample}`Animation.BlendMachine.sample`
*
  * {ref "assets-coupled-hinge"}[Constrain a hinged rotor]
  * {name Gamelib.Motion.TensorBody}`Motion.TensorBody`, {name Gamelib.Motion.InverseTensor}`Motion.InverseTensor`, {name Gamelib.Motion.AxisJoint.solve?}`Motion.AxisJoint.solve?`, {name Gamelib.Motion.AxisJoint.solve?_spec}`Motion.AxisJoint.solve?_spec`
*
  * {ref "planning-orbit-contact"}[Bracket a rotating sphere’s first contact]
  * {name Gamelib.Motion.OrbitContact.first?}`Motion.OrbitContact.first?`, {name Gamelib.Motion.OrbitContact.clearThrough}`Motion.OrbitContact.clearThrough`
*
  * {ref "assets-moving-contact"}[Search for rotating contacts and solve body constraints]
  * {name Gamelib.Motion.RotationSearch.search}`Motion.RotationSearch.search`, {name Gamelib.Motion.DynamicBody.advance}`Motion.DynamicBody.advance`, {name Gamelib.Motion.Pin.solve?}`Motion.Pin.solve?`
*
  * {ref "assets-deform-and-collide"}[Deform a vertex, check joint limits and spawn particles at contact]
  * {name Gamelib.Skinning.deform?}`Skinning.deform?`, {name Gamelib.Surface.Relation.accepts}`Surface.Relation.accepts`, {name Gamelib.Animation.MotionChain.solve?}`Animation.MotionChain.solve?`, {name Gamelib.Animation.MotionChain.rootDelta}`Animation.MotionChain.rootDelta`, {name Gamelib.Motion.contactsAt}`Motion.contactsAt`, {name Gamelib.Motion.Link.accepts}`Motion.Link.accepts`, {name Gamelib.Particle.Body.step}`Particle.Body.step`
*
  * {ref "assets-sword-strike"}[Check a sword material, reach the grip and sample sparks at the blade tip]
  * {name Gamelib.Surface.issues}`Surface.issues`, {name Gamelib.Animation.BlendTree.sample}`Animation.BlendTree.sample`, {name Gamelib.Animation.TwoBone.solve?}`Animation.TwoBone.solve?`, {name Gamelib.Particle.Emitter.sample?}`Particle.Emitter.sample?`
*
  * {ref "assets-check-impact-timing"}[Align impact sound with blade contact and the first spark, then diagnose conflicting windows]
  * {name Gamelib.MarkerFacts}`MarkerFacts`, {name Gamelib.MarkerFacts.time}`MarkerFacts.time`, {name Gamelib.MarkerFacts.lag}`MarkerFacts.lag`, {name Gamelib.MarkerFacts.lagWithin}`MarkerFacts.lagWithin`, {name Gamelib.Assembly.pairEvidenceIssue?}`Assembly.pairEvidenceIssue?`, {name Gamelib.MarkerFacts.targetTicks}`MarkerFacts.targetTicks`, {name Gamelib.MarkerFacts.targetTicks_spec}`MarkerFacts.targetTicks_spec`, {name Gamelib.MarkerFacts.closestTick}`MarkerFacts.closestTick`, {name Gamelib.MarkerFacts.closestTick_spec}`MarkerFacts.closestTick_spec`, {name Gamelib.MarkerFacts.lagWithin_iff_feasible}`MarkerFacts.lagWithin_iff_feasible`, {name Gamelib.MarkerFacts.constraintFor}`MarkerFacts.constraintFor`, {name Gamelib.MarkerFacts.commonTicks}`MarkerFacts.commonTicks`, {name Gamelib.MarkerFacts.commonTicks_spec}`MarkerFacts.commonTicks_spec`, {name Gamelib.MarkerFacts.closestCommonTick}`MarkerFacts.closestCommonTick`, {name Gamelib.MarkerFacts.closestCommonTick_spec}`MarkerFacts.closestCommonTick_spec`, {name Gamelib.MarkerFacts.placementConflict}`MarkerFacts.placementConflict`, {name Gamelib.MarkerFacts.placementConflict_spec}`MarkerFacts.placementConflict_spec`
*
  * {ref "assets-color-issues"}[Locate failed visual rules and inspect the RGB channels to change]
  * {name}`VisualRule.issues`, {name}`VisualRule.mem_issues`, {name}`VisualRule.Issue.channelEdits?`, {name}`VisualRule.channelEdits?_spec`, {name}`RGB.editsTo`
*
  * {ref "assets-sword-color"}[Detect a wrong weapon even when its socket holds the correct gem]
  * {name}`Assembly.firstChainIssue?`, {name}`Assembly.firstChainIssue?_eq_none_iff`
*
  * {ref "assets-sword-color"}[Repair a sword color under multiple palette constraints]
  * {name}`VisualRule.repairColor?`, {name}`VisualRule.repairColor?_spec`, {name}`Asset.recolor`
*
  * {ref "modeling-color-conflict"}[Isolate conflicting palettes and test single rule deletions]
  * {name}`VisualRule.colorConflict?`, {name}`VisualRule.singleColorRepairs?`, {name}`VisualRule.colorConflict_spec`
*
  * {ref "assets-shared-sword"}[Trace conflicting requirements to the mounts that share one asset]
  * {name}`Assembly.contentRules`, {name}`Assembly.sharedRules`, {name}`Assembly.audit_mapContent_shared_iff`
*
  * {ref "assets-shared-sword"}[Find the closest valid color for every shared asset]
  * {name}`Assembly.repairColors`, {name}`Assembly.repairColors_iff`, {name}`Assembly.repairColors_resolve`
*
  * {ref "systems-find-stale-equipment"}[Find a shortest input sequence that leaves an equipment slot out of sync]
  * {name}`Assembly.firstSlotFailure?`, {name}`Assembly.firstSlotFailure?_read`, {name}`Assembly.findSlotIssue`, {name}`Assembly.Index.findSlotIssue`, {name}`Assembly.index_findSlotIssue`, {name}`Assembly.findSlotIssue_found`, {name}`Assembly.slots_of_unreachable`
*
  * {ref "assets-check-equipped-model-and-icon"}[Find the first equipment change that leaves a stale model or HUD icon]
  * {name}`Assembly.readSlot`, {name}`Assembly.firstSlotIssue?`, {name}`Assembly.slotIssues`, {name}`System.firstStateIssue?`, {name}`System.firstStateIssue?_eq_none`
*
  * {ref "assets-check-a-carried-item-across-game-states"}[Check attachment and appearance changes across game states]
  * {name}`MountPlan.findIssue`, {name}`MountPlan.fullAudit`, {name}`Assembly.auditChange`
*
  * {ref "assets-detect-duplicated-or-lost-attachments"}[Detect lost or duplicated attachments]
  * {name}`MountPlan.attachmentLedger`, {name}`MountPlan.ledger`
*
  * {ref "assets-check-inventory-across-several-characters"}[Verify handoffs and required owners]
  * {name}`Assembly.attachmentPathsFor`, {name}`Assembly.attachmentPaths_nodup`, {name}`MountPlan.attachmentAudit`, {name}`MountPlan.attachmentAuditIndexed`, {name}`MountPlan.ownerAudit`, {name}`MountPlan.ownerAuditIndexed`
*
  * {ref "assets-check-the-destination-slot-of-a-move"}[Verify recorded moves between slots]
  * {name}`MountPlan.placementAudit`, {name}`MountPlan.placementAuditIndexed`, {name}`MountPlan.placementLedger`
*
  * {ref "assets-move-a-container-with-its-contents"}[Move a container with all nested items]
  * {name}`MountPlan.relocationAudit`, {name}`Relocation.check`
*
  * {ref "assets-mix-moves-with-grants-and-consumption"}[Mix container moves, grants and consumption]
  * {name}`MountPlan.editAudit`, {name}`PlacementEdit.check`, {name}`RelocationIssue.index?`, {name}`PlacementEdit.run_error`
*
  * {ref "assets-check-joins-and-departures-during-a-handoff"}[Check party changes and equipment together]
  * {name}`MountPlan.rosterAudit`, {name}`RosterEdit.check`, {name}`RosterIssue.index?`, {name}`RosterEdit.check_members`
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
  * {name}`MountQuota`, {name}`Assembly.auditQuotas`, {name}`Assembly.explainQuota`, {name}`Assembly.mountCountBy`, {name}`Assembly.auditQuotasBy`, {name}`Assembly.explainQuotaBy`
*
  * {ref "assets-check-details-under-every-matching-mount"}[Check details under every matching mount]
  * {name}`MountGroup`, {name}`Assembly.auditGroups`
*
  * {ref "assets-break-preference-ties-across-layouts"}[Break preference ties across layouts]
  * {name}`AssetPlan.repairLayouts`, {name}`AssetPlan.repairRebuild`
*
  * {ref "assets-minimize-penalties-for-unmet-assembly-rules"}[Minimize penalties for unmet assembly rules]
  * {name}`AssetPlan.repairTree`, {name}`AssetPlan.TreeRules.missed`, {name Gamelib.AssetPlan.TreeRules.accepts}`TreeRules.accepts`, {name Gamelib.AssetPlan.Hierarchy.bindings}`Hierarchy.bindings`
*
  * {ref "assets-audit-tree-rule"}[Check a nested rule across alternative layouts]
  * {name}`AssetPlan.validLayout`, {name}`AssetPlan.findTree?`, {name}`AssetPlan.auditTreeRule`, {name}`AssetPlan.TreeAudit`, {name}`AssetPlan.AdmittedTree`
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
  * {name}`Assignment.Limit`, {name}`Assignment.Limit.accepts`, {name}`Assignment.Limit.excess`, {name}`Assignment.minimizeWithin`, {name}`AssetPlan.minimizeWithin`
*
  * {ref "assets-charge-once-for-shared-resources"}[Limit or price distinct resources]
  * {name}`Assignment.Limit.distinct`, {name}`Assignment.Objective.shared`, {name}`Assignment.sharedKeys`, {name}`Assignment.forcedKeys`
*
  * {ref "assets-combine-mounting-costs-and-quotas"}[Combine mounting costs and quotas]
  * {name}`AssetPlan.minimizeWith`, {name}`Assignment.minimizeWith`, {name}`Assignment.Objective`
*
  * {ref "assets-select-assets-under-a-shared-quota"}[Price each missing or extra unit]
  * {name}`AssetPlan.balanceCounts`, {name}`Assignment.CountCost`, {name}`Assignment.CountRule.shortage`, {name}`Assignment.CountRule.excess`, {name}`Assignment.balanceCounts`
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
  * {ref "modeling-budget-deletion"}[Minimize the cost of removing rows]
  * {name}`Assignment.removeRows`, {name}`Assignment.repairByDeletion?`, {name}`Assignment.repairByDeletion_spec`, {name}`Assignment.repairByDeletion_none_iff`
*
  * {ref "modeling-prefix-repairs"}[Find single deletions that restore feasibility]
  * {name}`Assignment.prefixConflict?`, {name}`Assignment.singleRepairs?`, {name}`Assignment.singleRepairs_spec`
*
  * {ref "modeling-isolate-conflicting-design-requests"}[Diagnose a combination of design requests]
  * {name}`Assignment.restrictRows`, {name}`Assignment.supportWith`, {name}`Assignment.solveWith`, {name}`Assignment.diagnose`, {name}`Booking.routePinned`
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
  * {name}`Assignment.Objective.peakShared`, {name}`Capacity.peakBy`, {name}`Capacity.peakPointBy`, {name}`Capacity.peakTimeBy`, {name}`Capacity.sharedOverloadWindows`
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
  * {name}`Booking.suffixAt`, {name}`Capacity.peakAfter`, {name}`Capacity.peakPointAfter`, {name}`Capacity.peakTimeAfter`, {name}`Capacity.peakAfter_le_iff`
*
  * {ref "transitions-find-the-earliest-affordable-transition"}[Find the earliest affordable transition]
  * {name}`LoadBudget.earliestTransition?`, {name}`Threshold.firstBetween?`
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
  * {name}`Capacity.index`, {name}`BookingIndex.lookup`, {name}`Capacity.auditIndex`, {name}`Capacity.AuditIndex.firstFailureDuring?`
*
  * {ref "transitions-first-request"}[Keep the first request for each asset]
  * {name}`distinctFirstBy`, {name}`distinctFirstBy_cons`, {name}`distinctFirst`, {name}`find_distinctFirstBy`
*
  * {ref "transitions-keep-a-musical-cut-within-the-resource-budget"}[Keep a musical cut within the resource budget]
  * {name Gamelib.TransitionRule.Resources.cutRule}`Resources.cutRule`, {name Gamelib.TransitionRule.Resources.planOnGrid?}`Resources.planOnGrid?`, {name Gamelib.TransitionRule.Resources.minimumHoldOnGrid?}`Resources.minimumHoldOnGrid?`, {name Gamelib.TransitionRule.Resources.minimumLimitOnGrid?}`Resources.minimumLimitOnGrid?`, {name Gamelib.TransitionRule.Resources.frontierOnGrid}`Resources.frontierOnGrid`
*
  * {ref "transitions-budget-all-three-transition-phases"}[Budget all three transition phases]
  * {name}`TransitionRule.Resources.plan?`, {name Gamelib.TransitionRule.Resources.bookings}`Resources.bookings`, {name Gamelib.TransitionRule.Resources.requiredLimit}`Resources.requiredLimit`, {name Gamelib.TransitionRule.Resources.Fits}`Resources.Fits`, {name Gamelib.TransitionRule.Resources.firstFailure?}`Resources.firstFailure?`, {name Gamelib.TransitionRule.Resources.firstOverload?}`Resources.firstOverload?`, {name}`Capacity.FirstAt.before`, {name Gamelib.TransitionRule.Resources.peakReport}`Resources.peakReport`, {name Gamelib.TransitionRule.Resources.minimumLimit?}`Resources.minimumLimit?`
:::

# Controls and focus
%%%
tag := "tasks-controls-and-focus"
%%%

*Input timing and control mapping*

:::table +header
*
  * Task
  * API
*
  * {ref "modeling-give-each-press-to-one-prompt"}[Assign each press to at most one prompt]
  * {name}`Prompt.judge`
*
  * {ref "controls-turn-analog-readings-into-button-presses"}[Turn analog readings into button presses]
  * {name}`Analog.Axis.read`, {name}`Analog.Gate.active`, {name}`Analog.system`, {name}`Analog.replay_isSome`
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
  * {name}`Hold.system`, {name}`Hold.replay_isSome`, {name}`System.runFrom_isSome_iff_checkFrom`, {name}`Hold.press`, {name}`Hold.tap`, {name}`Hold.between`, {name}`System.pipe`
*
  * {ref "controls-hold-to-confirm-a-menu-action"}[Hold to confirm a menu action]
  * {name}`HoldConfirm.system`, {name}`HoldConfirm.replay_isSome`, {name}`HoldConfirm.panelFrame`, {name}`Panel.hit`
*
  * {ref "controls-schedule-a-segmented-hold-indicator"}[Schedule a segmented hold indicator]
  * {name}`HoldConfirm.progress_pending`, {name}`HoldConfirm.indicator`, {name}`Hold.filled`, {name}`Hold.nextSample`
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
  * {name}`Hold.Trial.limit`, {name}`Hold.tune`, {name}`Hold.tuneIndexed`, {name}`Hold.tuneIndexed_eq`, {name}`Hold.observed`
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
  * {name}`DoubleTap.compact`, {name}`Hold.compact`, {name}`Hold.replay_compact`, {name}`Hold.compact_idem`, {name}`DoubleTap.replay_isSome`, {name Gamelib.DoubleTap.compactFrom_eq}`compactFrom_eq`, {name Gamelib.DoubleTap.replay_compact}`replay_compact`
*
  * {ref "controls-fit-a-double-tap-gap-and-a-single-tap-deadline"}[Fit double-tap gaps and single-tap deadlines]
  * {name}`DoubleTap.firstFailedTrial?`, {name}`DoubleTap.tune`, {name}`DoubleTap.tuneIndexed`, {name}`DoubleTap.tuneIndexed_eq`, {name}`DoubleTap.tune_spec`, {name}`DoubleTap.gapForLatency`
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
  * {name}`DoubleTap.KeyTrack.fit`, {name}`DoubleTap.KeyTrack.fitIndexed`, {name}`DoubleTap.KeyTrack.fitIndexed_eq`, {name Gamelib.DoubleTap.KeyTrack.fit_exists_iff}`fit_exists_iff`, {name Gamelib.DoubleTap.KeyTrack.fit_iff}`fit_iff`, {name Gamelib.DoubleTap.KeyTrack.play_track}`play_track`, {name Gamelib.DoubleTap.KeyTrack.audit_eq_of_fits}`audit_eq_of_fits`
*
  * {ref "controls-buffer-an-action-until-it-becomes-available"}[Buffer an action until it becomes available]
  * {name}`InputBuffer.system`, {name}`InputBuffer.replay_correct`
*
  * {ref "controls-tune-a-buffer-without-changing-a-replay"}[Tune a buffer without changing a replay]
  * {name}`InputBuffer.profile`, {name}`InputBuffer.Bounds.combine`
*
  * {ref "controls-resolve-conflicts-between-buffer-recordings"}[Resolve conflicts between buffer recordings]
  * {name}`InputBuffer.Bounds.tune`, {name}`InputBuffer.Bounds.tuneIndexed`, {name}`Band.fitIndexed`, {name}`Band.firstConflict?`, {name}`Band.singleRemovals`, {name}`Band.bestSettings`, {name}`Band.minimumRemovals`, {name}`Band.maximumFeasible`, {name}`Band.maximumFeasible_eq`, {name}`Band.maximumFeasible_feasible`, {name}`Band.maximumFeasible_longest`, {name}`Band.fitRequired`, {name}`Band.fitWeighted`, {name}`Band.prepareWeighted`, {name}`Band.prepareWeighted_ok`, {name}`Band.satisfiedWeight`, {name}`Band.fitWeighted_spec`, {name}`Band.fitWeighted_le_of_eq`, {name}`Band.fitWeighted_perm`, {name}`Band.fitWeighted_error_iff`
*
  * {ref "controls-show-legal-settings"}[Show legal settings before the player chooses a value]
  * {name}`Band.feasibleRanges`, {name}`Band.feasibleRangesIndexed`, {name}`Band.feasibleRanges_spec`, {name}`Band.feasibleRangesIndexed_eq`, {name}`Band.fit_ranges_eq`
*
  * {ref "controls-chords"}[Detect overlapping key chords and replay held modifiers]
  * {name}`Keymap.Chord.binding`, {name}`Keymap.Chord.overlap?`, {name}`Keymap.Chord.compatible`, {name}`Keymap.Chord.edges`
*
  * {ref "controls-rebind-chords"}[Reassign shortcuts while keeping locked chords and avoiding overlaps]
  * {name}`Keymap.Chord.rebind`, {name}`Keymap.Chord.rebind_sound`, {name}`Keymap.Chord.rebind_resolves`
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
:::

*Pointer targets, layout and dragging*

:::table +header
*
  * Task
  * API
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
  * {name}`Panel.largestActionArea`, {name}`RegionPanel.largestActionArea`, {name}`Rect.largestRegionPatch`, {name}`Threshold.greatest?`, {name}`Threshold.greatestWith?`, {name}`Threshold.greatestAmong?`
*
  * {ref "controls-pointer-availability"}[Find a missing binding or a wrong response at a specific pixel]
  * {name}`Panel.findPointerMismatch`, {name}`Panel.diagnosePointerMismatch`, {name}`Panel.firstPointerMismatch`, {name}`Panel.PointerConsistent`, {name}`Panel.PointerCover.findPointerMismatch_sound`, {name}`Panel.clickOutcome`, {name}`Panel.clickOutcome_activate_iff`, {name}`Panel.diagnoseClickMismatch`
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
  * {ref "layout-scene-lighting"}[Check illumination, shadows, focus and exposure]
  * {name Gamelib.Spotlight.sample}`Spotlight.sample`, {name Gamelib.RenderLens.project?}`RenderLens.project?`, {name Gamelib.RenderLens.blur?}`RenderLens.blur?`, {name Gamelib.RenderLens.expose}`RenderLens.expose`
*
  * {ref "assets-voxel-flow"}[Move dye through a sealed volume]
  * {name Gamelib.FluidVolume.project?}`FluidVolume.project?`, {name Gamelib.FluidVolume.step?}`FluidVolume.step?`, {name Gamelib.FluidVolume.step?_spec}`FluidVolume.step?_spec`, {name Gamelib.FluidVolume.total}`FluidVolume.total`
*
  * {ref "assets-advect-dye"}[Advect dye through a periodic grid]
  * {name Gamelib.FluidGrid.step?}`FluidGrid.step?`, {name Gamelib.FluidGrid.project?}`FluidGrid.project?`, {name Gamelib.FluidGrid.step?_spec}`FluidGrid.step?_spec`, {name Gamelib.FluidGrid.total}`FluidGrid.total`
*
  * {ref "layout-smoke"}[Transport smoke and couple it to particles]
  * {name Gamelib.Smoke.Flux.transfer}`Smoke.Flux.transfer`, {name Gamelib.Smoke.transport}`Smoke.transport`, {name Gamelib.Smoke.step}`Smoke.step`
*
  * {ref "layout-screen-flow"}[Follow compound gestures and resize the active screen]
  * {name Gamelib.CompoundGesture.accepts}`CompoundGesture.accepts`, {name Gamelib.ScreenFlow.system}`ScreenFlow.system`, {name Gamelib.ScreenFlow.firstIssue?}`ScreenFlow.firstIssue?`
*
  * {ref "layout-responsive"}[Move a toolbar at a viewport breakpoint]
  * {name Gamelib.Breakpoint.select?}`Breakpoint.select?`, {name Gamelib.Breakpoint.place}`Breakpoint.place`, {name Gamelib.VisualState.transition}`VisualState.transition`
*
  * {ref "layout-place-widgets-inside-a-safe-area"}[Place widgets and check screen margins]
  * {name}`Rect.inset`, {name}`FrameSpec.place`, {name}`FrameSpec.minimum`, {name}`Panel.outsideSafe`, {name}`Rect.intersection`, {name}`Panel.clip`, {name}`Panel.clip_hit`, {name}`Panel.trimToViewport`, {name}`Panel.trimToViewport_hit`
*
  * {ref "layout-check-proposed-slots"}[Check proposed notice slots and list safe alternatives]
  * {name}`TimedLayout.fits`, {name}`TimedLayout.choices`, {name}`TimedLayout.mem_choices`, {name}`MovingLayout.fits`, {name}`MovingLayout.choices`, {name}`MovingLayout.mem_choices`
*
  * {ref "layout-choose-paths-for-moving-notices"}[Choose paths that keep moving notices apart]
  * {name}`MovingLayout.place`, {name}`MovingLayout.placeOrConflict`, {name}`MovingLayout.issues`, {name}`MovingLayout.firstIssue?`, {name}`MovingLayout.collisionRuns`, {name}`MovingLayout.unsafeRuns`
*
  * {ref "layout-place-timed-notices-without-overlap"}[Place timed notices without shared pixels]
  * {name}`TimedLayout.place`, {name}`Assignment.solve_of_heads`, {name}`TimedLayout.placeOrConflict`, {name}`TimedLayout.issues`, {name}`TimedLayout.firstIssue?`, {name}`TimedLayout.check`, {name}`Assignment.mem_choiceIssues`, {name}`TimedLayout.collision?`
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
  * {name}`ScrollView.reveal`, {name}`Panel.revealFocus`, {name}`Panel.scrolled`, {name}`Panel.scrolled_hit`
*
  * {ref "layout-keep-a-focused-row-clear-of-fixed-overlays"}[Keep a focused row and its hint clear of overlays]
  * {name}`Panel.focusFrame`, {name}`Panel.revealFocusClear`, {name}`ScrollView.revealClear`
*
  * {ref "layout-find-the-shortest-focus-replay-that-leaves-a-control-obscured"}[Reproduce an obscured focus target after controller input]
  * {name}`FocusScroll.findIssue`, {name}`FocusScroll.findIssueReport`, {name}`FocusScroll.diagnose`, {name}`FocusScroll.resolve`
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
  * {name}`Panel.actionArea`, {name}`Panel.largestExposed`, {name}`Panel.largestActionArea_le_largestExposed`, {name}`Rect.findPatch`
:::

*Settings and dialogs*

:::table +header
*
  * Task
  * API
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
:::

*Focus and navigation*

:::table +header
*
  * Task
  * API
*
  * {ref "layout-pointer-aim"}[Measure click tolerance around a fixed point]
  * {name}`RegionPanel.aimRadius?`, {name}`RegionPanel.aimIssue`, {name}`RegionPanel.aimRadius?_spec`
*
  * {ref "modeling-find-an-exposed-input-area"}[Find focus candidates with insufficient pointer area]
  * {name}`Panel.pointerGaps`, {name}`Panel.prepareExposure`, {name}`Panel.prepareExposures`, {name}`Panel.ExposureIndex.exposed`, {name}`Panel.ExposureIndex.largestExposed`, {name}`Panel.exposed_iff`, {name}`Rect.largestSpace`, {name}`Rect.largestSpace_spec`
*
  * {ref "controls-reserve-navigation"}[Keep direction keys from activating a button]
  * {name}`Panel.reserveNavigation`, {name}`Panel.reserveNavigation_step`, {name}`Panel.reserveNavigation_run`, {name}`Transitions.selfLoops`, {name}`Transitions.step_append`
*
  * {ref "controls-strip-boundary"}[Replay a recording without boundary presses]
  * {name}`Panel.stripBoundary`, {name}`Panel.stripBoundary_replay`, {name}`Panel.stripBoundary_idempotent`
*
  * {ref "controls-wrap-focus"}[Wrap focus at the end of a row]
  * {name}`Panel.wrappedPlan`, {name}`Panel.wrappedTarget_reverse`, {name}`Panel.wrappedPlan_roundTrip`
*
  * {ref "controls-derive-focus-moves-from-button-positions"}[Derive direction keys from button positions]
  * {name}`Panel.spatialPlan`, {name}`Panel.spatialMoves`, {name}`Panel.spatialTarget`, {name}`Panel.spatialTarget_first`
*
  * {ref "controls-beam-focus"}[Keep direction keys in the same menu row or column]
  * {name}`Panel.beamTarget`, {name}`Panel.beamTarget_first`, {name}`Panel.beamMoves`, {name}`Panel.beamPlan`, {name}`Panel.beamPlan_step`,
    {name}`Analog.Heading.inBeam`, {name}`Analog.Heading.beamGap`
*
  * {ref "controls-preferred-moves"}[Give a quick slot priority over the nearest item]
  * {name}`Panel.preferFocusMoves`, {name}`Panel.preferredFocusTarget`, {name}`Panel.preferFocusMoves_step`,
    {name}`Panel.replayFocus`, {name}`Panel.replayFocusIndexed`, {name}`FocusFailure`,
    {name}`Panel.prepareFocus`, {name}`Panel.FocusIndex.keyOutcome`, {name}`Panel.FocusIndex.step`,
    {name}`Panel.preferFocusMovesIndexed`, {name}`Transitions.prioritizeIndexed`,
    {name}`Panel.preferFocusMoves_deterministic`, {name}`Panel.preferFocusMoves_append`
*
  * {ref "controls-check-opposite-direction-keys"}[Find a screen where the opposite key fails to return focus]
  * {name}`Panel.focusReturnIssue`, {name}`Panel.findFocusReturnIssue`, {name}`Panel.focusReturn_replay`
*
  * {ref "controls-find-focus-traps-on-one-screen"}[Find unreachable widgets and focus traps by device]
  * {name}`Panel.focusPaths`
*
  * {ref "controls-dialog-focus-audit"}[Check focus inside a dialog for one device]
  * {name}`Panel.focusPlanAudit`, {name}`Panel.focusPlanAudit_spec`, {name}`Panel.CanNavigate`
*
  * {ref "controls-reproduce-focus-trap"}[Reproduce a focus trap with the fewest inputs]
  * {name}`Panel.diagnoseFocusTrap`, {name}`Panel.diagnoseFocusTrap_found`, {name}`Panel.diagnoseFocusTrap_subset`
*
  * {ref "controls-repair-focus"}[Repair a focus trap within a budget]
  * {name}`Panel.repairFocus?`, {name}`Panel.repairFocus_spec`, {name}`Panel.addFocusMoves`, {name}`Panel.addFocusMoves_replay`
*
  * {ref "controls-activation-budget"}[Limit key presses per action from each reachable focus position]
  * {name}`Panel.diagnoseActivationBudget`, {name}`Panel.activationBudgetIssue?`, {name}`Panel.diagnoseActivationBudget_clear`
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
  * {name}`Panel.HitParity`, {name}`Panel.firstHitIssue`, {name}`Panel.firstHitIssue_eq`, {name}`Panel.HitCover.firstHitIssue_sound`, {name}`Panel.HitCover.findHitIssue_sound`
*
  * {ref "controls-mixed-dialog"}[Replay keys and clicks in batches, replace a rejected input and search the viewport]
  * {name}`PanelInput`, {name}`Panel.mixedStepChecked`, {name}`MixedFailure`,
    {name}`Panel.beginMixed`, {name}`Panel.MixedCursor.feed`, {name}`Panel.MixedCursor.finish`,
    {name}`Panel.MixedCursor.feedUntil`, {name}`Panel.MixedCursor.feedUntil_error`,
    {name}`Panel.MixedCursor.feed_append`, {name}`Panel.beginMixed_feed`,
    {name}`Panel.replayMixed`, {name}`Panel.replayMixedIndexed`, {name}`Panel.mixedController`, {name}`Panel.mixedController_reachable`, {name}`Panel.mixedStep_click_iff`, {name}`Panel.InputParity.replaceKey`, {name}`Panel.diagnoseMixedMismatch`, {name}`Panel.HitCover.mixed`
*
  * {ref "controls-input-parity"}[Compare confirm and click on the focused widget]
  * {name}`Panel.InputParity`, {name}`Panel.compareInputs`, {name}`Panel.InputParity.sameChange`, {name}`Panel.firstInputMismatch`, {name}`Panel.diagnoseInputMismatch`
*
  * {ref "controls-key-outcomes"}[Check a key’s action, focus destination, emitted cues or rejection]
  * {name}`KeyOutcome`, {name}`Panel.keyOutcome`, {name}`Panel.keyOutcome_activate_iff`, {name}`Panel.firstKeyMismatch`, {name}`Panel.diagnoseKeyMismatch`, {name}`Panel.diagnoseKeyMismatchBy`, {name}`Panel.diagnoseKeyMismatch_clear`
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
  * {ref "text-shared-ink"}[Choose one caption luminance across background ranges]
  * {name}`Contrast.sharedInk?`, {name}`Contrast.SharedInk`, {name}`Contrast.sharedInk?_spec`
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
  * {ref "systems-translucent-srgb"}[Reuse a definite contrast result at higher precision]
  * {name}`SRGB.channel_refines`, {name}`SRGB.luminance_refines`, {name}`SRGB.contrast_stable`, {name}`SRGB.inkContrast_stable`, {name}`SRGB.rampContrast_stable`
*
  * {ref "systems-translucent-srgb"}[Check a translucent icon against an opaque background]
  * {name}`SRGB.inkContrast`, {name}`SRGB.inkContrast_spec`, {name}`SRGB.inkContrast_opaque`
*
  * {ref "systems-linear-rgb-bytes"}[Decode linear RGB bytes with a custom channel function]
  * {name}`RGB.relativeLuminance`, {name}`RGB.relativeLuminance_bounds`
*
  * {ref "systems-srgb-channel"}[Bound the linear intensity of an sRGB byte]
  * {name}`SRGB.channel`, {name}`SRGB.channel_spec`, {name}`SRGB.channel_refines`
*
  * {ref "systems-check-opaque-srgb-colors"}[Check opaque sRGB colors and choose a precision]
  * {name}`SRGB.contrast`, {name}`SRGB.iterationsFor`, {name}`SRGB.uncertaintyBound`
*
  * {ref "systems-check-hud-contrast-over-a-changing-scene"}[Check text over changing backgrounds]
  * {name}`Contrast.passes`, {name}`Panel.readable`
*
  * {ref "text-reachable-palette-issue"}[Find a shortest route to a contrast problem in a changing UI]
  * {name}`Palette.findIssue`, {name}`Palette.findIssueBy`, {name}`Palette.findIssueBy_found`, {name}`Palette.passes_of_unreachableBy`
*
  * {ref "text-first-palette-issue"}[Locate the first palette pair with insufficient contrast, an invalid threshold or an uncertain verdict]
  * {name}`Palette.firstIssue?`, {name}`Palette.indexedIssues`, {name}`Palette.firstIssue?_stable`
*
  * {ref "systems-repair-a-shared-ui-palette"}[Repair shared theme colors with the fewest edits]
  * {name}`Palette.repair`
*
  * {ref "systems-palette-budget-precision"}[Bound the minimum price at higher precision]
  * {name}`Palette.choosePlausible`, {name}`Palette.totalPrice`, {name}`Palette.choose_bounds`
*
  * {ref "systems-palette-budget-precision"}[Check a palette budget with unresolved comparisons]
  * {name}`Palette.checkBudget`, {name}`Palette.checkBudget_spec`, {name}`Palette.checkBudget_impossible`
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
  * {ref "verification-dialogue-knowledge"}[Find a line that reveals an unknown fact]
  * {name Gamelib.Dialogue.Script.auditKnowledge}`Dialogue.Script.auditKnowledge`, {name Gamelib.Dialogue.Script.auditKnowledgeIndexed}`Dialogue.Script.auditKnowledgeIndexed`, {name Gamelib.Dialogue.Script.conflict?}`Dialogue.Script.conflict?`, {name Gamelib.Dialogue.Script.auditKnowledge_spec}`Dialogue.Script.auditKnowledge_spec`
*
  * {ref "text-check-branching-dialogue"}[Write conditional dialogue and find a shortest path to a broken menu]
  * {name}`Dialogue.Script.choices`, {name}`Dialogue.Script.audit`
*
  * {ref "text-audit-grant"}[Find dialogue paths that skip or repeat a quest reward]
  * {name}`Dialogue.Script.auditReward`, {name}`Dialogue.Script.inspectReward`, {name}`Dialogue.Script.rewardIssue?`, {name}`Dialogue.Script.auditReward_spec`
*
  * {ref "text-check-whether-every-conversation-ends"}[Find a dialogue trap, replay a loop or bound every conversation]
  * {name}`Dialogue.Script.completion`
*
  * {ref "text-find-the-choice-that-closes-a-route"}[Identify a choice that blocks a specific ending and find a shortest alternative]
  * {name}`Dialogue.Script.endingAccess`
*
  * {ref "text-show-an-exact-fraction"}[Display a reduced fraction in localized text]
  * {name}`TextPart.format`
*
  * {ref "text-find-a-missing-translation-during-play"}[Reproduce a translation or layout error on a playable path]
  * {name}`Dialogue.Script.auditText`
*
  * {ref "text-check-for-indistinguishable-replies"}[Find two visible replies that display the same label]
  * {name}`Dialogue.Script.auditLabels`
*
  * {ref "text-first-label-per-key"}[Apply scene labels before menu defaults]
  * {name}`firstByKey`, {name}`firstByKey_eq`, {name}`firstByKey_lookup`
*
  * {ref "text-group-lines-by-speaker"}[Group subtitle lines by speaker in delivery order]
  * {name}`groupValuesByKey`, {name}`groupValuesByKey_lookup`, {name}`groupValuesByKey_eq_groupByKey`
*
  * {ref "text-first-key-conflict"}[Find the first conflicting value for a key]
  * {name}`keyConflictIndexed?`, {name}`keyConflict?`, {name}`keyConflictIndexed?_eq`, {name}`keyConflictIndexed?_eq_none_iff`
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
  * {name}`CounterFormat.render`, {name}`CounterFormat.scientific?`, {name}`CounterFormat.nearest?`, {name}`CounterFormat.budget`
*
  * {ref "text-check-translations-and-display-budgets"}[Check translations and substituted UI text]
  * {name}`Localization.audit`
*
  * {ref "text-find-ambiguous-controls-after-translation"}[Find focus labels that collide after substitution]
  * {name}`LabelPlan.audit`, {name}`LabelPlan.firstIssue?`, {name}`LabelPlan.findFailure`
*
  * {ref "text-fit-translated-dialogue-into-a-text-box"}[Fit dialogue into a fixed number of lines]
  * {name}`LineWrap.fit`, {name}`Localizer.substitute`
*
  * {ref "text-size-one-dialogue-box-for-several-translations"}[Size one box for several translations]
  * {name}`LineWrap.sharedWidth`
*
  * {ref "text-check-an-edited-caption-track"}[Check an edited caption track]
  * {name}`Caption.Panel.auditTiming`, {name}`Caption.Panel.Retimed`, {name}`Caption.Panel.timingIssue?`
*
  * {ref "text-adjust-caption-times-to-fit-a-shared-panel"}[Adjust caption times to fit a shared panel]
  * {name}`Caption.Panel.checkMandatoryWhere`, {name}`Caption.Panel.CanRetime`, {name}`Caption.Panel.retime`, {name}`Caption.Panel.minimumRetimed`, {name}`Caption.Panel.minimumRetimedWidth`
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
  * {ref "text-caption-gain-trace"}[Generate and audit captions on an existing playback trace]
  * {name}`Caption.timeTrace`, {name}`Caption.timeTrace_audit`, {name}`Caption.auditGainTrace`, {name}`Caption.gainGapTrace_spec`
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
  * {name}`Caption.auditPlayback`, {name}`Caption.auditPlaybackDurations`, {name}`Caption.minimumVoices`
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
  * {ref "text-check-one-playback-interval"}[Find a single playback interval that contains a caption]
  * {name}`Window.prepareEnclosures`, {name}`Window.EnclosureIndex.lookup?`, {name}`Window.prepareEnclosures_eq_none`
*
  * {ref "text-measured-caption-durations"}[Check whole caption rows or measure gaps from recorded durations]
  * {name}`Caption.slots`, {name}`Caption.slots_map`, {name}`Caption.auditDurations`, {name}`Caption.timingRuns`
*
  * {ref "text-check-captions-against-audible-playback"}[Find missing or lingering captions after voice stealing]
  * {name}`Caption.audit`, {name}`Window.coveredUntil`
*
  * {ref "text-size-a-panel-for-overlapping-captions"}[Fit overlapping captions within a shared line limit]
  * {name}`Caption.Panel.minimumWidth`, {name}`Caption.Panel.crowded`, {name}`Caption.map`, {name}`Caption.Panel.readingShortfalls_rows`
*
  * {ref "text-synchronize-caption-times-across-languages"}[Synchronize caption times across languages]
  * {name}`Caption.Panel.retimeTogether`, {name}`Caption.Panel.minimumTogether`
*
  * {ref "text-caption-translation-errors"}[Find every failed caption substitution]
  * {name}`Caption.translationErrors`, {name}`Caption.mem_translationErrors`, {name}`Caption.Sync.prepare`, {name}`Caption.Sync.failures_prepare`, {name}`Caption.Sync.failures_empty_iff`
*
  * {ref "text-check-substitutions-and-synchronize-translated-tracks"}[Check substitutions and synchronize translated tracks]
  * {name}`Caption.synchronize`, {name}`Caption.synchronizeFades`
*
  * {ref "text-adjust-timing-independently-for-each-locale"}[Adjust timing independently for each locale]
  * {name}`Caption.Panel.sharedRetime`, {name}`Threshold.leastWith`
*
  * {ref "text-compare-caption-timing"}[Compare source and translated caption schedules]
  * {name}`Caption.firstTimingDifference?`, {name}`Caption.timing`, {name}`Caption.auditDurations_eq_of_timing_eq`, {name}`Caption.timingByBooking_eq_of_timing_eq`, {name}`firstDifferenceBy?`
*
  * {ref "text-share-a-caption-panel-across-locales"}[Size a caption panel across locales and identify failures]
  * {name}`Caption.translate`, {name}`Caption.translate_timing`, {name}`Caption.translate_audit_timing`, {name}`Caption.Panel.sharedWidth`
:::

# Audio and feedback
%%%
tag := "tasks-audio-and-feedback"
%%%

## Audio timing and rhythm
%%%
tag := "tasks-audio-timing-and-rhythm"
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
  * {name}`Cycle.activeCopies`, {name}`Cycle.peakCopies`, {name}`Cadence.Timing.peakDemand`, {name}`Cadence.Timing.firstDemand_eq_none_iff`, {name}`Cadence.Timing.firstOverload?`, {name}`Cadence.Timing.firstPeakTick`, {name Gamelib.Cadence.Timing.firstDemand}`Timing.firstDemand`, {name Gamelib.Cadence.Timing.peakDemand_le_iff}`Timing.peakDemand_le_iff`
*
  * {ref "audio-combine-tracks-with-different-periods"}[Combine tracks with different periods]
  * {name}`Cadence.Mix.onBus`, {name}`Cadence.Mix.firstPeakTick`, {name}`Cadence.Mix.firstDemand_eq_none_iff`, {name}`Cadence.Mix.firstOverload?`, {name Gamelib.Cadence.Mix.startCount}`Mix.startCount`, {name Gamelib.Cadence.Mix.firstDemand}`Mix.firstDemand`
*
  * {ref "audio-find-the-beat-index-at-a-tick"}[Find the beat index at a tick]
  * {name}`Cycle.indexAt?`, {name}`Cycle.indices`, {name}`Cycle.before`, {name}`Cycle.count`, {name}`Cycle.nextTick`, {name}`Cycle.waitTicks`
*
  * {ref "audio-schedule-two-events-on-each-pulse"}[Schedule two events on each pulse]
  * {name}`EventGrid`, {name}`EventGrid.indices`, {name}`EventGrid.waitTicks`, {name}`TransitionRule.earliestOnEvents?`
*
  * {ref "audio-find-the-first-simultaneous-start"}[Find the first simultaneous start]
  * {name}`Cycle.intersect`, {name}`Cycle.common`, {name}`Cadence.Mix.alignedStarts`
*
  * {ref "modeling-schedule-bars-and-subdivisions-across-tempo-changes"}[Schedule bars and subdivisions across tempo changes]
  * {name}`BeatGrid.nextTick`, {name}`BeatGrid.waitTicks`, {name}`BeatGrid.events`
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
  * {ref "modeling-tick-repair"}[Repair a tick chart within budget]
  * {name}`InputCue.repairSpaced`, {name}`InputCue.repairHeld`, {name}`InputCue.repairHeld_gap`, {name}`BeatCue.compile_removeRows`
*
  * {ref "modeling-spaced-repairs"}[Identify a tap conflict and find single-row repairs]
  * {name}`InputCue.spacedConflict?`, {name}`InputCue.spacedRepairs?`, {name}`InputCue.heldConflict_gap`, {name}`InputCue.heldRepairs_gap`
*
  * {ref "modeling-first-spaced-conflict"}[Find the first row that blocks a spaced tap plan]
  * {name}`InputCue.planSpacedChecked`, {name}`InputCue.planSpacedChecked_spec`, {name}`InputCue.planHeldChecked_gap`, {name}`Threshold.checkPrefixes`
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
  * {name}`InputCue.review`, {name Gamelib.InputCue.Timing.audit}`Timing.audit`, {name}`KeyChange.prepareChart`, {name}`KeyChange.ChartIndex.judge`, {name}`KeyChange.prepare`, {name}`KeyChange.RecordingIndex.judge`, {name}`KeyChange.RecordingIndex.review`, {name}`KeyChange.RecordingIndex.audit`, {name}`KeyChange.RecordingIndex.quiet`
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
  * {ref "modeling-cost-then-length"}[Prefer fewer upgrades at equal cost]
  * {name}`SublistCost.costThenLength`, {name}`SublistCost.lengthBudget`, {name}`SublistCost.costThenLength_budget_iff`, {name}`SublistCost.costThenLength_le_iff`
*
  * {ref "modeling-change-selection-budget"}[Filter a catalog without changing the winning selection]
  * {name}`SublistCost.cheapest_filter`
*
  * {ref "modeling-change-selection-budget"}[Reuse a minimum-cost selection after a budget change]
  * {name}`SublistCost.cheapest_change_budget`, {name}`SublistCost.cheapest_skip`, {name}`Assignment.repairByDeletion_change_budget`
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
:::

## Audio channels and mixing
%%%
tag := "tasks-audio-channels-and-mixing"
%%%

:::table +header
*
  * Task
  * API
*
  * {ref "audio-find-the-first-overlap-of-recurring-windows"}[Find the first overlap of recurring windows]
  * {name}`Cycle.Pulse.nextActive`, {name}`Cycle.Pulse.fromTick`, {name}`Cycle.Pulse.hasOverlapBy`,
    {name}`Cycle.Pulse.nextOverlap`, {name}`Cycle.Pulse.firstCommon`,
    {name}`Series.hasResidue`, {name}`Cycle.peakPulse`, {name}`Cadence.Mix.peakPulses`
*
  * {ref "audio-size-a-bus-when-only-some-tracks-can-peak-together"}[Size a bus when only some tracks can peak together]
  * {name}`Cadence.Mix.peakDemand_pair`, {name}`Cadence.Mix.decomposition`,
    {name}`Cadence.Mix.overlapCount`, {name}`Cycle.Pulse.residues`, {name}`Cycle.Pulse.overlaps`
*
  * {ref "audio-limit-overlapping-sounds-and-effects"}[Size an audio bus and identify overlapping clips]
  * {name}`Capacity.peak`, {name}`Capacity.peakPoint`, {name}`Capacity.peakDuring`, {name}`Capacity.peakPointDuring`, {name}`Capacity.peakTimeDuring`, {name}`Capacity.overloadWindows`, {name}`Capacity.overloadRuns`, {name}`Capacity.overloadTicks`, {name}`Capacity.firstOverload?`
*
  * {ref "audio-debounce-sound-triggers"}[Suppress repeated sound triggers before booking voices]
  * {name}`Timeline.debounce`, {name}`Timeline.debounceIndexed`, {name}`Timeline.debounceIndexed_eq`, {name}`Timeline.Debouncer.push`, {name}`Timeline.Debouncer.pushBatches`, {name}`Timeline.Debouncer.through`, {name}`Timeline.Debouncer.prune`, {name}`Timeline.Debouncer.size`, {name}`Timeline.Debouncer.lastAccepted?`
*
  * {ref "audio-vary-footstep-cooldown"}[Change footstep cooldowns without losing earlier triggers]
  * {name}`Timeline.Debouncer.Bounded.start`, {name}`Timeline.Debouncer.Bounded.push`, {name}`Timeline.Debouncer.Bounded.lastAccepted?`, {name}`Timeline.Debouncer.Bounded.Issue`, {name}`Timeline.Debouncer.Bounded.start_matches`, {name}`Timeline.Debouncer.Bounded.push_matches`
*
  * {ref "audio-compare-extra-reservations-on-one-timeline"}[Compare extra reservations on one timeline]
  * {name}`LoadIndex.build`, {name}`LoadIndex.add`, {name}`LoadIndex.addBookings`, {name}`LoadIndex.peakDuring`, {name}`LoadIndex.peakTimeDuring?`, {name}`LoadIndex.peakPointDuring?`, {name}`LoadIndex.firstExcess`, {name}`Capacity.firstExcess`, {name}`Capacity.firstExcessAfter`, {name}`LoadIndex.Represents.firstExcess_filter`
*
  * {ref "audio-duck-music-during-playback"}[Check music ducking during interrupted playback]
  * {name}`VoicePool.ducks`, {name}`Duck.Request.fixedAttack`, {name}`Duck.attenuation`, {name}`Duck.firstGap`, {name}`Duck.firstExcess`, {name}`Duck.firstExcessWithValue`
*
  * {ref "audio-size-a-pool-with-protected-voices"}[Size a pool with protected voices and playback minimums]
  * {name Gamelib.VoicePool.Stealing.minimumFor}`Stealing.minimumFor`, {name Gamelib.VoicePool.Stealing.shortfalls}`Stealing.shortfalls`, {name Gamelib.VoicePool.Stealing.leastForDurations}`Stealing.leastForDurations`
*
  * {ref "audio-protect-dialogue-and-replace-the-oldest-ambience"}[Protect dialogue and replace the oldest ambience]
  * {name}`VoicePool.Stealing.frames`, {name Gamelib.VoicePool.Stealing.victim_spec}`Stealing.victim_spec`
*
  * {ref "audio-grouped-voices"}[Limit overlapping footsteps while protecting dialogue]
  * {name}`VoicePool.Grouped`, {name}`VoicePool.Grouped.count`, {name}`VoicePool.Grouped.admit`,
    {name}`VoicePool.Grouped.frames`, {name}`VoicePool.Grouped.durations`,
    {name}`VoicePool.Grouped.frames_valid`, {name}`VoicePool.Grouped.follows_frames`,
    {name}`VoicePool.Grouped.snapshot_valid`, {name}`VoicePool.Grouped.duration_iff`,
    {name}`VoicePool.Grouped.shortfalls`, {name}`VoicePool.Grouped.shortfalls_empty_iff`
*
  * {ref "audio-grouped-capacity"}[Size a shared voice pool with fixed group limits]
  * {name}`VoicePool.Grouped.withCapacity`, {name}`VoicePool.Grouped.limits`,
    {name}`VoicePool.Grouped.leastForDurations`, {name}`VoicePool.Grouped.minimumFor`,
    {name}`VoicePool.Grouped.minimumFor_spec`, {name}`VoicePool.Grouped.frames_stable`
*
  * {ref "audio-grouped-warning"}[Find a warning that disappears with more voices]
  * {name}`VoicePool.Grouped.frameLimits`, {name}`VoicePool.Grouped.frameLimits_passes`,
    {name}`VoicePool.Limits.minimum`, {name}`VoicePool.Limits.safeFrom`
*
  * {ref "audio-validate-voice-trace"}[Validate recorded playback before generating captions]
  * {name}`VoicePool.traceIssue`, {name}`VoicePool.TraceIssue`, {name}`VoicePool.traceIssue_eq_none_iff`, {name}`VoicePool.Follows`
*
  * {ref "audio-compare-voice-policy"}[Check channel counts, priorities and ties against a reference policy]
  * {name}`VoicePool.allocationIssue`, {name}`VoicePool.AllocationIssue`, {name}`VoicePool.SameAllocation`, {name}`VoicePool.allocationIssue_eq_none_iff`
*
  * {ref "audio-compare-voice-policy"}[Transfer playback guarantees to a reordered recording]
  * {name}`VoicePool.SameAllocation.follows`, {name}`VoicePool.SameAllocation.snapshot_perm`, {name}`VoicePool.SameAllocation.traceDurations_eq`
*
  * {ref "audio-infer-channel-count"}[Infer every compatible voice limit from a recording]
  * {name}`VoicePool.Allocation.inferCapacity`, {name}`VoicePool.CapacityMatch.accepts`, {name}`VoicePool.Allocation.inferCapacity_spec`
*
  * {ref "audio-shared-recorded-capacity"}[Find a common channel count or two conflicting recordings]
  * {name}`VoicePool.CapacityMatch.shared`, {name}`VoicePool.CapacityMatch.shared_spec`, {name}`VoicePool.CapacityMatch.shared_accepts`, {name}`VoicePool.Allocation.inferCapacity_accepts`
*
  * {ref "audio-shared-recorded-capacity"}[Choose the smallest pool that matches recordings and gameplay checks]
  * {name}`VoicePool.Limits.minimumMatching`, {name}`VoicePool.Limits.minimumMatching_spec`
*
  * {ref "audio-repair-voice-limits"}[Find a channel count that fails the fewest scene checks]
  * {name}`VoicePool.Limits.feasible?`, {name}`VoicePool.Limits.conflict?`,
    {name}`VoicePool.Limits.singleRepairs?`, {name}`VoicePool.Limits.failedAt`,
    {name}`VoicePool.Limits.bestRepair`, {name}`VoicePool.Limits.bestRepair_spec`,
    {name}`VoicePool.Limits.bestRepairKeeping`, {name}`VoicePool.Limits.bestRepairKeeping_spec`
*
  * {ref "audio-simulate-voice-stealing-on-an-audio-bus"}[Size a voice pool and identify the first dropped clip]
  * {name}`VoicePool.required`, {name}`VoicePool.firstLoss`, {name}`VoicePool.prepare`, {name}`VoicePool.frames`, {name}`VoicePool.indexTrace`, {name}`VoicePool.playbackIndex`
*
  * {ref "audio-echo-search"}[Search finite surfaces for reflected sound paths]
  * {name Gamelib.RoomAudio.echo?}`RoomAudio.echo?`, {name Gamelib.RoomAudio.echoes}`RoomAudio.echoes`, {name Gamelib.RoomAudio.firstEcho?}`RoomAudio.firstEcho?`
*
  * {ref "audio-room-path"}[Trace reflections through rooms and check pitch shifts]
  * {name Gamelib.RoomAudio.path}`RoomAudio.path`, {name Gamelib.RoomAudio.doppler?}`RoomAudio.doppler?`
*
  * {ref "audio-unit-playback"}[Convert playback timelines and apply typed velocities]
  * {name Gamelib.UnitClock.timeline?}`UnitClock.timeline?`, {name Gamelib.UnitClock.playback?}`UnitClock.playback?`, {name Gamelib.Velocity3.perSample}`Velocity3.perSample`, {name Gamelib.Velocity3.displacement}`Velocity3.displacement`, {name Gamelib.UnitClock.timelineIssue?}`UnitClock.timelineIssue?`
*
  * {ref "audio-unit-clock"}[Convert frame times to playback ticks with distinct units]
  * {name Gamelib.UnitClock.convert?}`UnitClock.convert?`, {name Gamelib.UnitClock.cue?}`UnitClock.cue?`, {name Gamelib.UnitClock.distance}`UnitClock.distance`
*
  * {ref "audio-band-reflections"}[Muffle frequency bands and time a reflected sound]
  * {name Gamelib.Acoustics.direct}`Acoustics.direct`, {name Gamelib.Acoustics.reflected}`Acoustics.reflected`, {name Gamelib.SoundTap.reverb}`SoundTap.reverb`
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
  * {name}`DistanceGain`, {name}`Audio.spatial`, {name}`SpatialAudio.sample`, {name}`SpatialAudio.sample_positive_iff`, {name}`SpatialAudio.peak`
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
  * {name}`GainMix.firstExcess`, {name}`GainMix.firstExcessWithValue`, {name}`GainMix.fit`
*
  * {ref "audio-find-the-peak-combined-gain"}[Find the peak combined gain across overlapping fades]
  * {name}`GainMix.peakTick`, {name}`GainMix.peak_le_iff`, {name}`VoicePool.PlaybackIndex.totalGain`
*
  * {ref "audio-change-volume-during-a-fade"}[Change volume during a fade]
  * {name}`GainMix.liveTotal`, {name Gamelib.GainMix.livePeak}`livePeak`, {name Gamelib.GainMix.liveFirstExcess}`liveFirstExcess`, {name}`Timed.firstFailure?`, {name}`Timed.firstFailureWithin?`
*
  * {ref "audio-require-uninterrupted-playback-across-volume-changes"}[Require uninterrupted playback across volume changes]
  * {name}`GainMix.liveRuns`, {name}`Window.totalTicks`, {name}`Window.continuous`, {name}`Window.meetsDuration`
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
  * {name}`SnapshotLog.fork?`, {name}`SnapshotLog.Index.forkIndexed?`, {name}`LoopHistory.Index.forkIndexed?`
*
  * {ref "audio-extend-an-index-during-play"}[Extend an index during play]
  * {name}`SnapshotLog.extend?`, {name}`SnapshotLog.Index.extend?`, {name}`LoopHistory.Index.retarget`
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
  * {name}`Ramp.fraction`, {name}`Fade.progress_eq_fraction`, {name}`Fade.crossfade`, {name}`Fade.above`, {name}`VoicePool.gains`, {name}`VoicePool.PlaybackIndex.gains`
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
  * {name}`Booking.scheduleWithin`, {name}`Booking.scheduleWithin_channels`, {name}`Booking.scheduleWithin_one_score`, {name}`Booking.scheduleWithin_score_mono`, {name}`Booking.scheduleWithin_unit_score`
*
  * {ref "audio-schedule-uninterrupted-clips-on-one-channel"}[Schedule whole clips on one channel]
  * {name}`Booking.schedule`
*
  * {ref "audio-play-every-clip-with-the-fewest-channels"}[Pack every clip into the fewest channels]
  * {name}`Booking.channels`
*
  * {ref "audio-route-clips-to-eligible-channels"}[Assign eligible channels or isolate a conflict]
  * {name}`Booking.routeChannels`, {name}`Booking.routeChannelsOrConflict`, {name}`Booking.channelOptions`, {name}`Booking.channelOptionsWith`, {name}`Booking.channelConflict`, {name}`Assignment.conflict_of_empty_row`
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
  * {ref "systems-check-a-complete-feedback-recording"}[Find unexpected cues after all feedback requirements pass]
  * {name}`CueRule.satisfied`, {name}`CuePlan.issues`
*
  * {ref "systems-check-a-playback-log"}[Compare active tracks with a recorded playback log]
  * {name}`Playback.audit`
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
  * {name}`CueProgram.earliestIssue`, {name Gamelib.CueProgram.earliestIssueWithin}`earliestIssueWithin`, {name Gamelib.CueProgram.issueTradeoffs}`issueTradeoffs`, {name Gamelib.CueProgram.failureTime}`failureTime`, {name Gamelib.CueProgram.firstFailureTime}`firstFailureTime`, {name}`TimedCueIssue`
*
  * {ref "systems-find-the-earliest-failure-in-game-time"}[Bound consecutive pauses with pending feedback]
  * {name}`CueProgram.findStall`, {name Gamelib.CueProgram.longestStall}`longestStall`, {name Gamelib.CueProgram.findStallOver}`findStallOver`
*
  * {ref "systems-advance-several-feedback-ticks-per-input"}[Inspect simultaneous feedback failures]
  * {name}`CueTick.issues`, {name}`CueProgram.firstIssues`, {name}`CueProgram.firstIssues_append`
*
  * {ref "systems-advance-several-feedback-ticks-per-input"}[Check pauses and multi-tick inputs]
  * {name}`CueProgram.watchBatches`, {name}`CueProgram.watchBatches_bound`, {name Gamelib.CueProgram.runTicks}`runTicks`, {name}`ReplayAudit.firstSignal`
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
  * {name}`CuePlan.canCompleteWithin`, {name}`CuePlan.completionWithin?`, {name Gamelib.CuePlan.latestCompletionWithin}`latestCompletionWithin`, {name Gamelib.CuePlan.completionCurve}`completionCurve`
*
  * {ref "systems-choose-sounds-under-a-simultaneous-voice-limit"}[Check fixed cues for violations that additions cannot repair]
  * {name}`CuePlan.allowed`, {name Gamelib.CuePlan.allowed_of_accepts}`allowed_of_accepts`
*
  * {ref "systems-choose-sounds-under-a-simultaneous-voice-limit"}[Choose cues under concurrent resource limits]
  * {name}`CuePool.firstOverload?`, {name}`CuePlan.chooseCues?`, {name}`CuePlan.canChooseCuesWithPools`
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
  * {name}`System.stepReports`, {name}`System.StepReport.map`, {name}`System.stepReports_map`, {name}`System.mem_stepReports`, {name}`System.stepReports_rejected_iff`, {name}`System.findStepIssues_reports`, {name}`System.findStepIssues_clear_after`
*
  * {ref "systems-find-missing-feedback-channel"}[Find the shortest trace ending in a nonempty issue report]
  * {name}`System.findStepIssues`, {name}`System.findStepIssues_sound`, {name}`System.findStepIssues_clear`
*
  * {ref "dash-record-inputs"}[Record two dash charges spent on the same tick]
  * {name}`System.clockedRecording`, {name Gamelib.System.Clock.parallelRecharge}`Clock.parallelRecharge`
*
  * {ref "dash-return-ticks"}[Read charge returns before the player spends them again]
  * {name Gamelib.System.Recording.readCues}`Recording.readCues`, {name Gamelib.System.Clock.Cues.parallelRestored}`Clock.Cues.parallelRestored`
*
  * {ref "dash-check-flashes"}[Require exactly one HUD flash per recharge]
  * {name}`CuePlan.accepts`, {name}`CueRule`
*
  * {ref "dash-check-recharge-sounds"}[Distinguish a missing recharge sound from a late one]
  * {name}`CuePlan.issues`, {name}`CueRule.timing?`, {name}`CueRule.timings`, {name}`CueRule.count_timings_onTime`
*
  * {ref "dash-chime-playback"}[Check how long each requested chime actually plays]
  * {name Gamelib.CuePlayback.bookings}`CuePlayback.bookings`, {name Gamelib.CuePlayback.shortfalls}`CuePlayback.shortfalls`
*
  * {ref "dash-align-recharge-sounds"}[Count timing violations by rule pair or by offset without listing every pair]
  * {name}`CueRule.lagIssueCount`, {name}`CueRule.lagIssueCount_eq`, {name}`CuePlan.offsetIssueCounts`, {name}`CuePlan.offsetIssueCount`, {name}`CuePlan.offsetIssueCount_eq`, {name}`CuePlan.acceptsWithOffsets_iff_count`
*
  * {ref "dash-align-recharge-sounds"}[Check the gap between a flash and a chime for each recharge]
  * {name}`CuePlan.acceptsWithOffsets`, {name}`CuePlan.offsetIssues`, {name}`CuePlan.issuesWithOffsets_iff`, {name}`CueRule.withinLag`, {name}`CueRule.lagIssues`
*
  * {ref "dash-recharge-slack"}[Find the first timing violation and the minimum extra allowance]
  * {name}`CuePlan.firstOffsetIssue?`, {name}`CueRule.firstLagIssue?`, {name}`CuePlan.minimumOffsetSlack?`, {name}`CuePlan.minimumOffsetSlack?_spec`
*
  * {ref "systems-check-response-delays-and-repeated-flashes"}[Check flash timing and compare rolling windows with disjoint blocks]
  * {name}`CueRule.satisfied`, {name}`Quota.violations`, {name}`Quota.blocks`
*
  * {ref "systems-assign-each-cue-to-one-trigger"}[Assign one recorded output to one trigger]
  * {name}`CuePlan.assign`
*
  * {ref "systems-restore-snapshot"}[Restore a race after permanent input loss]
  * {name Gamelib.System.Prediction.Live.restore}`System.Prediction.Live.restore`, {name Gamelib.System.Prediction.Live.restore_covers}`System.Prediction.Live.restore_covers`
*
  * {ref "systems-recover-prediction"}[Recover missing inputs and prove prediction convergence]
  * {name Gamelib.System.Prediction.missingTicks}`System.Prediction.missingTicks`, {name Gamelib.System.Prediction.converge}`System.Prediction.converge`
*
  * {ref "systems-stream-recovery"}[Resume an ordered stream after loss or expiry]
  * {name Gamelib.StreamRecovery.receive}`StreamRecovery.receive`, {name Gamelib.StreamRecovery.timeout?}`StreamRecovery.timeout?`, {name Gamelib.StreamRecovery.reconnect}`StreamRecovery.reconnect`
*
  * {ref "systems-choose-opponent"}[Choose an opponent as rating limits widen]
  * {name Gamelib.Matchmaking.eligible}`Matchmaking.eligible`, {name Gamelib.Matchmaking.choose}`Matchmaking.choose`, {name Gamelib.Matchmaking.choose_first}`Matchmaking.choose_first`
*
  * {ref "systems-rewind-shot"}[Judge a delayed shot against a past snapshot]
  * {name Gamelib.LagCompensation.receive}`LagCompensation.receive`, {name Gamelib.LagCompensation.receive_ok_iff}`LagCompensation.receive_ok_iff`, {name Gamelib.LagCompensation.receive_stale}`LagCompensation.receive_stale`
*
  * {ref "systems-check-match-result"}[Check a matchmaker's role assignment or prove a shortage]
  * {name}`Matching.checkResult`, {name}`Matching.checkResult_impossible`, {name}`Matching.solve`, {name}`Matching.solve_spec`, {name}`Matching.checkResult_solve`
*
  * {ref "systems-recover-missing-cause-ids"}[List possible causes per output and fill only forced IDs]
  * {name}`CuePlan.causeSupport`, {name}`CuePlan.fillCauses`
*
  * {ref "systems-use-channel-timing-to-recover-cause-ids"}[Use channel timing to recover cause IDs]
  * {name}`CuePlan.ExplainsWith`, {name}`CuePlan.explainWith?`, {name Gamelib.CuePlan.classifyCausesWith}`classifyCausesWith`, {name Gamelib.CuePlan.causeSupportWith}`causeSupportWith`, {name Gamelib.CuePlan.fillCausesWith}`fillCausesWith`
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
  * {name}`CuePlan.Explains`, {name}`CuePlan.explain?`, {name}`CuePlan.classifyCauses`, {name}`CuePlan.causeChoices`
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
