import Gamelib.Verification.DialogueText

namespace GamelibTest.DialogueText
open Gamelib Gamelib.Dialogue

private def desk : Script Bool Bool Bool Unit Nat Unit Unit where
  start := false
  initial := false
  page
    | false => .menu () 0 [
        ⟨false,1,false,[Effect.require (!·),Effect.update (fun _ => true)]⟩,
        ⟨true,2,true,[Effect.require id]⟩,
        ⟨true,4,true,[Effect.require (fun _ => false)]⟩]
    | true => .ending () 3 ()

private def table : Localization Bool Nat Unit where
  locales := [false,true]
  keys := [0,1,2,3,4]
  parameters k := if k == 0 then [()] else []
  entries := [((false,0),[.slot ()]), ((true,0),[.slot ()]),
    ((false,1),[.literal "Ask"]), ((true,1),[.literal "Try"]),
    ((false,2),[.literal "Go"]), ((true,2),[.literal "Exit"]),
    ((false,3),[.literal "End"]), ((true,3),[.literal "Bye"])]

private abbrev Plan := TextPlan Bool Bool Bool Bool Nat Unit
private def plan : Plan where
  catalog := table.prepare
  locales := table.locales
  value s _ _ _ := some (if s.2 then "Ready" else "Wait")
  measure _ _ _ := String.length
  limit _ _ row := if row.action.isSome then 4 else 5

private def actions := [false,true]
private def next := Input.choose false
private def leave := Input.choose true

#guard desk.visibleText (false,false) == [⟨none,0⟩,⟨some false,1⟩]
#guard desk.visibleText (false,true) == [⟨none,0⟩,⟨some true,2⟩]
#guard desk.visibleText (true,true) == [⟨none,3⟩]
#guard !table.issues.isEmpty
#guard desk.auditText actions plan 1 == .cutoff
#guard desk.auditText actions plan 2 == .unreachable
#guard desk.auditText [false] plan 2 == .found [next]
#guard desk.textIssue? [false] plan (false,true) == some (.menu (.unlisted true))
#guard desk.auditText actions {plan with locales := []} 0 == .found []
#guard desk.textIssue? actions {plan with locales := []} (false,false) == some .noLocales

private def short : Plan := {plan with limit := fun _ _ _ => 4}
#guard desk.auditText actions short 0 == .cutoff
#guard desk.auditText actions short 1 == .found [next]
#guard desk.textIssue? actions short (false,true) == some (.display false ⟨none,0⟩ (.overflow 5 4))
#guard desk.textIssue? actions {plan with value := fun _ _ _ _ => none} (false,false) ==
  some (.display false ⟨none,0⟩ (.unbound ()))
#guard desk.textIssue? actions {plan with value := fun _ _ _ _ => some " "} (false,false) ==
  some (.display false ⟨none,0⟩ .blank)

private def withoutKey (k : Nat) : Plan :=
  {plan with catalog := ({table with entries := table.entries.filter (·.1 != (true,k))}).prepare}

#guard desk.auditText actions (withoutKey 2) 2 == .found [next]
#guard desk.textIssue? actions (withoutKey 2) (false,true) == some (.display true ⟨some true,2⟩ .missing)
#guard desk.auditText actions {withoutKey 2 with locales := [false]} 2 == .unreachable
#guard desk.auditText actions (withoutKey 3) 2 == .found [next,leave]
#guard desk.textIssue? actions (withoutKey 3) (true,true) == some (.display true ⟨none,3⟩ .missing)

-- A bad opening prompt takes precedence over a missing action on a later visit.
#guard desk.auditText [false] (withoutKey 0) 2 == .found []
#guard desk.textIssue? [] (withoutKey 0) (false,false) == some (.menu (.unlisted false))
#guard desk.textIssue? actions {plan with locales := [true,false]} (false,false) == none
#guard desk.textIssue? actions {short with locales := [true,false]} (false,true) ==
  some (.display true ⟨none,0⟩ (.overflow 5 4))

-- The prompt and both labels reuse a template. Replies in the second locale
-- collide, and only after the first choice changes the slot values.
private def shared : Script Bool Bool Bool Unit Nat Unit Unit where
  start := false
  initial := false
  page
    | false => .menu () 0 [⟨false,0,false,[Effect.update (fun _ => true)]⟩,⟨true,0,true,[]⟩]
    | true => .ending () 3 ()

private def labels : Plan := {plan with
  value := fun s second row _ => some
    (if row.action == some true then
      if s.2 && second then "GO" else "Exit"
    else "Go")}

private def exactLabel (_ : Bool) := id (α := String)
private def foldCase (_ : Bool) := String.toLower

#guard shared.auditLabels actions labels exactLabel 3 == .unreachable
#guard shared.auditLabels actions labels foldCase 0 == .cutoff
#guard shared.auditLabels actions labels foldCase 1 == .found [next]
#guard shared.labelIssue? actions labels foldCase (false,true) ==
  some (.conflict true ⟨false,0,"Go"⟩ ⟨true,0,"GO"⟩)
#guard shared.auditLabels actions {labels with locales := [false]} foldCase 3 == .unreachable
#guard shared.auditLabels actions labels (fun _ _ => "") 0 == .found []
#guard desk.auditLabels actions plan (fun _ _ => "") 3 == .unreachable
#guard shared.labelIssue? [true] labels foldCase (false,true) ==
  some (.text (.menu (.unlisted false)))
#guard shared.labelIssue? actions {labels with catalog := (withoutKey 0).catalog} foldCase (false,true) ==
  some (.text (.display true ⟨none,0⟩ .missing))

end GamelibTest.DialogueText
