import Gamelib.Interaction.EditSession

open Gamelib
namespace GamelibTest.EditSession

private abbrev Settings := Nat × Bool
private abbrev Key := EditSession.Input Bool Nat
private abbrev Signal := EditSession.Event Settings

private def plan : Gamelib.EditSession Settings Bool Nat where
  edit tab s n := if tab then
      if n ≤ 1 then some (s.1,n == 1) else none
    else some (n,s.2)
  valid s := s.1 ≤ 10

private def old : Settings := (2,false)
private def draft : Settings := (8,true)
private def ui := plan.system old false
private def edits : List Key := [.change 8,.switchTab true,.change 1]
private def pending := edits ++ [.apply]
private def retry := pending ++ [.complete 1 false,.apply]
private def done := retry ++ [.complete 2 true]

#guard (ui.replay [.apply]).isNone
#guard (ui.replay [.change 11,.apply]).isNone
#guard (ui.replay [.switchTab true,.change 2]).isNone
#guard (ui.replay [.change 8,.change 2,.apply]).isNone
#guard (ui.replay (edits ++ [.revert])).any fun c =>
  c.state.tab && !c.state.dirty && c.state.draft == old && c.signals.isEmpty
#guard (ui.replay pending).any fun c =>
  c.state.saved == old && c.state.draft == draft && c.state.phase == EditSession.Phase.pending
#guard ([.back,.change 0,.switchTab false,.revert,.apply,.discard,.keepEditing,
    .complete 0 true,.complete 2 false] : List Key).all fun key => (ui.replay (pending ++ [key])).isNone
#guard (ui.replay (retry ++ [.complete 1 true])).isNone
#guard (ui.replay (done ++ [.complete 2 true])).isNone
#guard (ui.replay done).any fun c =>
  c.state.saved == draft && !c.state.dirty && c.signals ==
    ([.request 1 draft,.failed 1,.request 2 draft,.committed 2 draft] : List Signal)
#guard (ui.replay (edits ++ [.back,.change 0])).isNone
#guard (ui.replay (edits ++ [.back,.keepEditing])).any fun c =>
  c.state.draft == draft && c.state.dirty && c.signals.isEmpty
#guard (ui.replay (done ++ [.change 0,.back,.discard])).any fun c =>
  c.state.saved == draft && c.state.draft == draft && c.state.phase == EditSession.Phase.closed
#guard (ui.replay [.back,.switchTab true]).isNone
private def direct : Gamelib.EditSession Settings Bool Nat := {plan with confirmDiscard := false}
#guard ((direct.system old false).replay (edits ++ [.back])).any
  fun c => c.state.draft == old && c.state.phase == EditSession.Phase.closed
#guard ((plan.system old false 10).replay (pending ++ [.complete 1 true])).isNone

#guard (plan.audit old [.request 1 draft]).any fun r => r.pending == some draft && r.saved == old
#guard (plan.audit old [.request 1 old]).isNone
#guard (plan.audit old [.request 1 (11,true)]).isNone
#guard (plan.audit old [.committed 1 draft]).isNone
#guard (plan.audit old [.request 1 draft,.committed 1 (8,false)]).isNone
#guard (plan.audit old [.request 1 draft,.request 2 draft]).isNone
#guard (plan.audit old [.request 1 draft,.closed]).isNone
#guard (plan.audit old [.request 1 draft,.failed 1,.request 1 draft]).isNone
#guard (plan.audit old [.closed,.request 1 draft]).isNone
#guard (plan.audit old [.request 11 draft,.committed 11 draft,.closed] 10).any fun r =>
  r.saved == draft && r.pending.isNone && r.closed && r.ticket == 11

private def issue (events : List Signal) :=
  match plan.inspect old events with
  | .ok _ => none
  | .error failure => some (failure.index,failure.reason)

#guard issue [.closed,.closed] == some (1,EditSession.LogIssue.afterClose)
#guard issue [.request 1 draft,.request 99 old] == some (1,EditSession.LogIssue.alreadyPending)
#guard issue [.committed 2 old] == some (0,EditSession.LogIssue.noRequest)
#guard issue [.failed 0] == some (0,EditSession.LogIssue.noRequest)
#guard issue [.request 3 old] == some (0,EditSession.LogIssue.wrongTicket 1 3)
#guard issue [.request 1 old] == some (0,EditSession.LogIssue.unchanged)
#guard issue [.request 1 (99,true)] == some (0,EditSession.LogIssue.invalidDraft)
#guard issue [.request 1 draft,.committed 1 old] == some (1,EditSession.LogIssue.valueMismatch)
#guard issue [.request 1 draft,.closed] == some (1,EditSession.LogIssue.closeWhilePending)
#guard issue [.request 1 draft,.failed 2] == some (1,EditSession.LogIssue.wrongTicket 1 2)

private def first : List Signal := [.request 1 draft,.failed 1,.request 2 draft]
private def later : List Signal := [.committed 1 old,.closed]
#guard match (plan.inspect old first).bind (fun r => plan.inspectFrom r first.length later) with
  | .error failure =>
    failure.index == 3 && failure.before.saved == old && failure.before.pending == some draft &&
      failure.before.ticket == 2 && failure.event == EditSession.Event.committed 1 old &&
      failure.reason == EditSession.LogIssue.wrongTicket 2 1
  | .ok _ => false

-- Compare with an independent audit of each prefix and every two-chunk split.
private def checkLog (code : Nat) :=
  let events : List Signal := [.request 1 draft,.request 2 draft,.failed 1,.committed 1 draft,
    .committed 2 old,.closed,.request 1 old,.request 1 (99,true)]
  let log := (List.range 4).map fun i => events[code / 8^i % 8]?.getD .closed
  let firstBad := (List.range log.length).find? fun i => (plan.audit old (log.take (i+1))).isNone
  let result := plan.inspect old log
  let summary := fun x : Except (EditSession.LogFailure Settings) (EditSession.Record Settings) =>
    match x with
    | .ok r => Sum.inl r
    | .error e => Sum.inr e
  let splits := (List.range (log.length+1)).all fun i =>
    let chunk := plan.inspect old (log.take i)
    summary (chunk.bind (fun r => plan.inspectFrom r i (log.drop i))) == summary result
  splits && match result with
    | .ok r => firstBad.isNone && plan.audit old log == some r
    | .error e => firstBad == some e.index && log[e.index]? == some e.event &&
        plan.audit old (log.take e.index) == some e.before

#guard (List.range 4096).all checkLog

end GamelibTest.EditSession
