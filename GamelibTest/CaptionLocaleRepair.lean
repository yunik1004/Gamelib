import Gamelib.Presentation.CaptionLocaleRepair

namespace GamelibTest.CaptionLocaleRepair
open Gamelib

private def clips : List (Booking Unit Nat) := [⟨(),1,⟨0,4,by decide⟩⟩]
private def panel : Caption.Panel String Char where
  limit := 1
  measure := List.length
  tokens := String.toList

private def labels : Localization String Nat Unit where
  locales := ["en","fr"]
  keys := [0,1,2,3]
  parameters k := if k == 1 then [()] else []
  entries := [
    (("en",0),[.literal "Run"]), (("en",1),[.slot ()]), (("en",2),[.literal "Go"]),
    (("fr",1),[.slot (),.literal "!"]), (("fr",2),[.literal "Va"]),
    (("en",3),[.literal "Go"]), (("fr",3),[.literal " "])]

private def add (k : Nat) : List (Caption Nat) := [⟨0,k,⟨0,4,by decide⟩⟩]
private def choose (name : Option String) (screens : List (String × Caption.Panel String Char × Nat))
    (budget : Nat) (base : List (Caption Nat) := []) :=
  Caption.completeLocales? ⟨1,id⟩ () clips (fun _ => true) 0 0 labels.prepare
    (fun _ _ _ => name) screens base add id [0,1,2,3] budget

private def cached (name : Option String) (screens : List (String × Caption.Panel String Char × Nat))
    (budget : Nat) (base : List (Caption Nat) := []) :=
  Caption.completeLocalesCached? ⟨1,id⟩ () clips (fun _ => true) 0 0 labels.prepare
    (fun _ _ _ => name) screens base add id [0,1,2,3] budget

private def both := [("en",panel,3),("fr",panel,4)]
#guard choose (some "Ada") [("en",panel,3)] 0 == some [0]
#guard choose (some "Ada") both 1 == some [1]
#guard choose (some "Ada") (("fr",panel,3) :: both) 1 == none
#guard choose (some "Ada") (("fr",panel,3) :: both) 2 == some [2]
#guard choose none both 1 == none
#guard choose none both 2 == some [2]
#guard choose none both 3 (add 0) == none
#guard choose none both 3 (add 3) == none
#guard choose none both 0 (add 2) == some []
#guard choose none [] 0 == some [0]
#guard choose none [("es",panel,9)] 3 == none
#guard choose (some "Ada") [("fr",{panel with ticks := fun s => 2*s.length},8)] 2 == some [2]

#guard cached none both 2 == some [2]
#guard cached none both 3 (add 3) == none
#guard cached none both 0 (add 2) == some []
#guard cached (some "Ada") (("fr",panel,3) :: both) 2 == some [2]
#guard cached none [] 0 == some [0]

-- Two rows use the same key. The longer substitution belongs to the second row.
private def repeated (width : Nat) :=
  Caption.completeLocalesCached? ⟨1,id⟩ () clips (fun _ => true) 0 0 labels.prepare
    (fun _ r _ => some (if r.slot.start == 0 then "Al" else "June"))
    [("fr",panel,width)] [⟨0,1,⟨0,2,by decide⟩⟩]
    (fun k => [⟨0,k,⟨2,4,by decide⟩⟩]) id [1,2] 2

#guard repeated 2 == none
#guard repeated 3 == some [2]
#guard repeated 4 == some [2]
#guard repeated 5 == some [1]

-- In both languages the only options are the name and the short command.
-- Both occupy the whole clip, so the line limit forbids selecting both.
private def compareWidths (code : Nat) :=
  let en := code % 6
  let fr := code / 6 % 6
  let budget := code / 36
  let expected := if en ≥ 3 && fr ≥ 4 && budget ≥ 1 then some [1]
    else if en ≥ 2 && fr ≥ 2 && budget ≥ 2 then some [2] else none
  let screens := [("en",panel,en),("fr",panel,fr)]
  choose (some "Ada") screens budget == expected &&
    cached (some "Ada") screens budget == expected

#guard (List.range 144).all compareWidths

-- The only bundle covering playback has no French entry. Reject it before
-- searching through any combinations of the empty bundles.
#guard Caption.completeLocales? ⟨1,id⟩ () clips (fun _ => true) 0 0 labels.prepare
  (fun _ _ _ => none) both [] (fun a => if a == 48 then add 0 else [])
  (fun _ => 0) (List.range 49) 0 == none

end GamelibTest.CaptionLocaleRepair
