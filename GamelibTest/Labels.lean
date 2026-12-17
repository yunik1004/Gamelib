import Gamelib.Interaction.Labels
import Gamelib.Presentation.Localization

namespace GamelibTest.Labels
open Gamelib

private def translations : Localization String Nat Unit where
  locales := ["en","fr"]
  keys := [0,1]
  parameters := fun _ => [()]
  entries := [
    (("en",0),[.literal "Open ",.slot ()]),
    (("en",1),[.literal "Resume ",.slot ()]),
    (("fr",0),[.literal "Charger ",.slot ()]),
    (("fr",1),[.literal "Charger ",.slot ()])]

private def plan : LabelPlan Bool Nat String (TextError Unit) :=
  let table := translations.prepare
  { locales := translations.locales
    render := fun s l i =>
      table.render l i (fun _ => some (if s || i == 0 then "1" else "2")) String.length 9 }

private def panel : Panel Nat Bool Unit Unit where
  viewport := ⟨0,0,100,100⟩
  widgets := [
    { id := 0, frame := ⟨0,0,20,20⟩, handle := fun _ _ => some () },
    { id := 1, frame := ⟨20,0,20,20⟩, handle := fun _ _ => some () },
    { id := 2, frame := ⟨40,0,20,20⟩, handle := fun _ _ => none, enabled := fun _ => false },
    { id := 3, frame := ⟨60,0,20,20⟩, handle := fun _ _ => none, visible := fun _ => false }]

private def game : Gamelib.System Bool Bool Unit :=
  ⟨false,fun _ a => some ⟨a,[]⟩⟩

#guard translations.issues.isEmpty
#guard plan.audit false (panel.focusOrder false) == []
#guard plan.audit true (panel.focusOrder true) == [.collision "fr" 0 1 "Charger 1"]
#guard plan.audit true [2] == [.invalid "en" 2 .undeclared,.invalid "fr" 2 .undeclared]
#guard plan.findFailure panel game [false,true] 0 == .cutoff
#guard plan.findFailure panel game [false,true] 1 == .found [true]
#guard plan.findFailure panel game [false] 1 == .unreachable
#guard {plan with locales := ["en"]}.findFailure panel game [false,true] 1 == .unreachable
#guard {plan with locales := []}.findFailure panel game [] 0 == .found []

private def plain : LabelPlan Unit String Unit Unit where
  locales := [()]
  render := fun _ _ i => .ok i

#guard plain.audit () [" A","A","A "," ",""] == [
  .collision () " A" "A" "A", .collision () " A" "A " "A",
  .collision () "A" "A " "A", .blank () " ", .blank () ""]
#guard plain.passes () []
#guard !plain.passes () [" A","A"]
#guard !plain.passes () ["A","A"]
#guard plain.passes () ["A","a"]
#guard !{plain with normalize := fun _ s => s.toLower}.passes () ["A","a"]
#guard {plain with locales := []}.audit () [] == [.noLocales]

private def erased := {plain with normalize := fun _ _ => " \t "}
#guard erased.audit () ["Play"] == [.blank () "Play"]
#guard erased.firstIssue? () ["Play"] == some (.blank () "Play")
#guard !erased.passes () ["Play"]

private def broken : LabelPlan Unit Nat String (TextError Unit) :=
  let table := translations.prepare
  { locales := ["en"]
    render := fun _ l i =>
      table.render l i (fun _ => if i == 0 then none else some "123") String.length 9 }
#guard broken.audit () [0,1] == [.invalid "en" 0 (.unbound ()),.invalid "en" 1 (.overflow 10 9)]
#guard !broken.passes () [0,1]

-- The search predicate can check a large screen without listing every equal pair.
#guard plain.passes () ((List.range 10000).map toString)

-- Choose the earliest first occurrence, even if another pair closes sooner.
#guard plain.firstIssue? () ["A","B","B"," A "] == some (.collision () "A" " A " "A")
#guard plain.firstIssue? () ["A","","A"] == some (.collision () "A" "A" "A")
#guard {plain with locales := []}.firstIssue? () [] == some .noLocales
#guard plain.firstIssue? () [] == none
#guard broken.firstIssue? () [0,1] == some (.invalid "en" 0 (.unbound ()))
#guard plan.firstIssue? true [0,1] == some (.collision "fr" 0 1 "Charger 1")

private def mixed : LabelPlan Unit Nat Bool Nat where
  locales := [false,true,false]
  render _ l i :=
    match i with
    | 0 => .error 7
    | 1 => .ok " "
    | 2 => .ok "A"
    | 3 => .ok " A"
    | _ => .ok (if l then "A" else "B")

-- Compare both compiled paths with the original suffix scan on short inputs.
private def reference (l : Bool) : List Nat → List (LabelIssue Nat Bool Nat)
  | [] => []
  | i :: rest =>
    let tail := reference l rest
    match mixed.label () l i with
    | .error e => .invalid l i e :: tail
    | .ok name =>
      if name.trimAscii.isEmpty then .blank l i :: tail
      else (rest.filterMap fun j =>
        if (mixed.label () l j).toOption == some name then some (.collision l i j name)
        else none) ++ tail

private def compare (n : Nat) : Bool :=
  let ids := (List.range 5).map fun i => n / 5^i % 5
  let issues := mixed.locales.flatMap fun l => reference l ids
  mixed.audit () ids == issues && mixed.firstIssue? () ids == issues.head?

#guard (List.range 3125).all compare
#guard (plain.audit () ((List.range 20000).map toString)).isEmpty
#guard plain.firstIssue? () (List.replicate 100000 "same") ==
  some (.collision () "same" "same" "same")

end GamelibTest.Labels
