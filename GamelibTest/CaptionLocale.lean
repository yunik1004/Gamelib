import Gamelib.Presentation.CaptionLocale
import Gamelib.Presentation.CaptionPanel

namespace GamelibTest.CaptionLocale
open Gamelib

private def labels : Localization String Nat Bool where
  locales := ["en","fr","de","es"]
  keys := [0,1]
  parameters k := if k == 0 then [true] else []
  entries := [
    (("en",0),[.slot true]), (("en",1),[.literal "Go"]),
    (("fr",0),[.literal "!",.slot true]), (("fr",1),[.literal "Allez"]),
    (("de",0),[.slot true]), (("de",1),[.literal "Los"]),
    (("es",0),[.slot true])]

private def rows : List (Caption Nat) :=
  [⟨8,0,⟨0,3,by decide⟩⟩,⟨3,1,⟨2,4,by decide⟩⟩,⟨9,0,⟨4,7,by decide⟩⟩]

private def values (_ : String) (r : Caption Nat) (_ : Bool) :=
  some (if r.booking == 8 then "Ada" else "June")

private def track (l : String) := Caption.translate labels.prepare values l rows

private def panel (l : String) : Caption.Panel String Char where
  tokens := String.toList
  limit := 2
  measure line := line.length * (if l == "de" then 2 else 1)

#guard (track "fr").toOption.map (fun rs =>
  rs.map fun r => (r.booking,r.content,r.slot.start,r.slot.stop)) ==
    some [(8,"!Ada",0,3),(3,"Allez",2,4),(9,"!June",4,7)]
#guard match Caption.translate labels.prepare (fun _ _ _ => none) "en" rows with
  | .error (r,.unbound true) => r.booking == 8
  | _ => false

private def size := Caption.Panel.sharedWidth panel track
#guard match size [] 10 with | .empty => true | _ => false
#guard match size ["en","fr","de"] 6 with | .sized 6 => true | _ => false
#guard match size ["en","fr"] 10 with | .sized 5 => true | _ => false
#guard match size ["en","es","fr","de"] 4 with
  | .blocked [("es",.error (r,.missing)),("fr",.ok fr),("de",.ok de)] =>
    r.booking == 3 && !(panel "fr" |>.crowded fr 4).isEmpty &&
      !(panel "de" |>.crowded de 4).isEmpty
  | _ => false

#guard match size ["de","en","de"] 5 with
  | .blocked xs => xs.map Prod.fst == ["de","de"]
  | _ => false

private def slow (l : String) := {panel l with ticks := String.length}
#guard match Caption.Panel.sharedWidth slow track ["en","fr"] 100 with
  | .blocked xs => xs.map Prod.fst == ["en","fr"]
  | _ => false

end GamelibTest.CaptionLocale
