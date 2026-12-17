import Gamelib.Presentation.CaptionFade
import Gamelib.Presentation.CaptionSync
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

private def diagnostics (ls : List String) (rs : List (Caption Nat)) :=
  (Caption.translationErrors labels.prepare values ls rs).map fun (l,r,e) => (l,r.booking,e)

#guard diagnostics [] rows == []
#guard diagnostics ["es"] [] == []
#guard diagnostics ["en","fr"] rows == []
#guard diagnostics ["es","fr","es"] (rows ++ rows) ==
  List.replicate 4 ("es",3,.missing)

-- The cache contains French only. Spanish falls back to direct substitution.
#guard Id.run do
  let locales := ["es","fr","es"]
  let fill := fun (_ : String) (_ : Caption Nat) (_ : Bool) => (none : Option String)
  let cues := Caption.Sync.prepare labels.prepare fill ["fr"] rows
  let expected : List (String × Nat × TextError Bool) := [("es",8,.unbound true),("es",3,.missing),("es",9,.unbound true),
    ("fr",8,.unbound true),("fr",9,.unbound true),
    ("es",8,.unbound true),("es",3,.missing),("es",9,.unbound true)]
  let project := fun (issue : String × Caption Nat × TextError Bool) =>
    (issue.1,issue.2.1.booking,issue.2.2)
  return (Caption.Sync.failures locales cues).map project == expected &&
    (Caption.translationErrors labels.prepare fill locales rows).map project == expected

-- Reuse one set of cues across languages, including an uncached success
-- and an uncached failure. Repeating the failed query repeats its report.
private def prepared := Caption.Sync.prepare labels.prepare values ["fr","fr"] rows
#guard (Caption.Sync.failures ["en","fr"] prepared).isEmpty
#guard (Caption.Sync.track "en" prepared).map Caption.content == ["Ada","Go","June"]
#guard (Caption.Sync.track "fr" prepared).map Caption.content == ["!Ada","Allez","!June"]
#guard (Caption.Sync.failures ["es","en","es"] prepared).map (fun x => x.2.1.booking) == [3,3]

example (locales : List String) (ok : Caption.Sync.failures locales prepared = []) :
    ∀ l ∈ locales, Caption.translate labels.prepare values l rows =
      .ok (Caption.Sync.track l prepared) :=
  (Caption.Sync.failures_empty_iff labels.prepare values ["fr","fr"] rows locales).mp ok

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

private def sync := Caption.synchronize labels.prepare values panel

#guard match sync [] rows 0 0 0 with | .empty => true | _ => false
#guard match sync ["en"] [] 0 0 0 with | .sized 0 [("en",[])] => true | _ => false
#guard match sync ["en","fr"] rows 0 0 4 with | .infeasible => true | _ => false
#guard match sync ["fr","en","fr"] rows 0 0 5 with
  | .sized 5 tracks => tracks.map (fun (l,rs) => (l,rs.map Caption.content)) ==
      [("fr",["!Ada","Allez","!June"]),("en",["Ada","Go","June"]),("fr",["!Ada","Allez","!June"])]
  | _ => false

#guard match Caption.synchronize labels.prepare (fun _ _ _ => none) panel
    ["es","en"] rows 0 0 0 with
  | .errors issues => issues.map (fun (l,r,e) => (l,r.booking,e)) ==
      [("es",8,.unbound true),("es",3,.missing),("es",9,.unbound true),
       ("en",8,.unbound true),("en",9,.unbound true)]
  | _ => false

private def timed := Caption.synchronize labels.prepare
  (fun _ r _ => some (if r.slot.stop == 3 then "Ada" else "changed"))
  slow ["en","fr"] (rows.take 1) 0

#guard match timed 0 20 with | .infeasible => true | _ => false
#guard match timed 1 2 with
  | .sized 2 [("en",[a]),("fr",[b])] =>
    a.slot.stop == 4 && b.slot.stop == 4 && a.content == "Ada" && b.content == "!Ada"
  | _ => false

private def style (l : String) : Caption.FadePanel String Char where
  panel := slow l
  contrast r := if r.slot.stop > 7 then ⟨1,0,1,9⟩ else ⟨1,0,0,9⟩
  fade r := if r.content == "!Ada" then ⟨8,0⟩ else ⟨0,0⟩

private def faded := Caption.synchronizeFades labels.prepare
  (fun _ r _ => if r.slot.stop == 3 then some "Ada" else none) style

#guard match faded [] rows 0 0 0 with | .empty => true | _ => false
#guard match faded ["fr"] [] 0 0 0 with | .sized 0 [("fr",[])] => true | _ => false
#guard match faded ["es","fr","es"] rows 0 0 0 with
  | .errors issues => issues.map (fun (l,r,e) => (l,r.booking,e)) ==
      [("es",3,.missing),("es",9,.unbound true),("fr",9,.unbound true),
       ("es",3,.missing),("es",9,.unbound true)]
  | _ => false

private def bilingual := faded ["fr","en","fr"] (rows.take 1) 0
#guard match bilingual 3 20 with | .infeasible => true | _ => false
#guard match bilingual 4 1 with | .infeasible => true | _ => false
#guard match bilingual 4 2 with
  | .sized 2 tracks => tracks.map (fun (l,rs) => (l,rs.map fun r => (r.content,r.slot.stop))) ==
      [("fr",[("!Ada",7)]),("en",[("Ada",7)]),("fr",[("!Ada",7)])]
  | _ => false

-- The French text needs seven ticks. The scene loses contrast at the next tick.
#guard match faded ["fr"] [⟨8,0,Window.mk 1 3⟩] 0 10 20 with
  | .infeasible => true
  | _ => false

end GamelibTest.CaptionLocale
