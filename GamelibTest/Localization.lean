import Gamelib.Presentation.Localization

namespace GamelibTest.Localization
open Gamelib

private inductive Field where
  | player | score
  deriving Repr, DecidableEq

open Field
private def labels : Gamelib.Localization String Nat Field where
  locales := ["en","fr"]
  keys := [1,2]
  parameters := fun k => if k == 1 then [player,score] else []
  entries := [
    (("en",1),[.slot player,.literal ": ",.slot score]),
    (("fr",1),[.slot score,.literal " / ",.slot player]),
    (("en",2),[.literal "Go"]),
    (("fr",2),[.literal "Départ"])]

private def args (name points : String) (v : Field) :=
  some (if v == player then name else points)
private def short := args "A" "1"
private def long := args "A" "123"
private def samples (_ : String) (k : Nat) := if k == 1 then [short,long] else [short]
private def text (l : String) (k : Nat) := labels.prepare.render l k

#guard labels.issues == []
#guard (labels.prepare.substitute "fr" 1 long).toOption == some "123 / A"
#guard (labels.prepare.substitute "en" 1 (fun _ => none)).toOption == none
#guard (text "fr" 1 long String.length 7).toOption == some "123 / A"
#guard (text "en" 1 short String.length 4).toOption == some "A: 1"
#guard match text "fr" 2 short String.utf8ByteSize 6 with
  | .error (.overflow 7 6) => true
  | _ => false
#guard match text "en" 1 (fun _ => none) String.length 99 with
  | .error (.unbound .player) => true
  | _ => false
#guard match text "es" 1 short String.length 99 with
  | .error .undeclared => true
  | _ => false
#guard labels.audit samples (fun _ _ => String.length) (fun _ _ => 7) == []
#guard labels.audit samples (fun _ _ => String.length) (fun _ _ => 6) ==
  [.sample "fr" 1 1 (.overflow 7 6)]
#guard labels.audit (fun l k => if l == "fr" && k == 2 then [] else [short])
  (fun _ _ => String.length) (fun _ _ => 9) == [.unsampled "fr" 2]

private def altered (parts : List (TextPart Field)) :=
  {labels with entries := (("en",1),parts)::labels.entries.tail}

#guard (altered [.slot player,.slot player]).issues ==
  [.entry "en" 1 (.parameters [player,score] [player,player])]
#guard (altered [.slot player,.slot score]).audit (fun _ _ => [args " " ""])
    (fun _ _ => String.length) (fun _ _ => 9) == [.sample "en" 1 0 .blank]
#guard ({labels with entries := labels.entries.tail}).issues == [.entry "en" 1 .missing]
#guard ({labels with entries := labels.entries ++ labels.entries.take 1}).issues ==
  [.entry "en" 1 .duplicate]
#guard ({labels with entries := (("en",3),[])::labels.entries}).issues ==
  [.entry "en" 3 .undeclared]
#guard ({labels with entries := labels.entries.take 3 ++ [(("fr",2),[TextPart.literal " \t"])]}).issues ==
  [.entry "fr" 2 .blank]
#guard ({labels with locales := [],keys := [],entries := []} : Gamelib.Localization String Nat Field).issues == [.noLocales,.noKeys]
#guard ({labels with locales := ["en","fr","fr"],keys := [1,2,1]}).issues ==
  [.repeatedLocale "fr",.repeatedKey 1]

#guard
  letI : Hashable String := ⟨fun _ => 0⟩
  letI : Hashable Nat := ⟨fun _ => 0⟩
  {labels with locales := ["fr","en","en","en","fr"],keys := [2,2,1,1,2]}.issues ==
    [.repeatedLocale "en",.repeatedLocale "en",.repeatedLocale "fr",
     .repeatedKey 2,.repeatedKey 1,.repeatedKey 2]

#guard
  let keys := List.range 100000
  let table : Gamelib.Localization Nat Nat Unit :=
    ⟨[0],keys ++ [99999,0,0],fun _ => [],keys.map fun k => ((0,k),[.literal "Go"])⟩
  table.issues == [.repeatedKey 99999,.repeatedKey 0,.repeatedKey 0]

-- For each pair choose zero, one or two copies. Only one full table passes.
private def copies (code : Nat) :=
  let entries := labels.entries.zipIdx.flatMap fun (row,i) =>
    List.replicate ((code / 3^i) % 3) row
  {labels with entries}
#guard (List.range 81).filter (fun n => (copies n).issues.isEmpty) == [40]

private def repeated : List (TextPart Field) := [.slot player,.literal "🎲",.slot player]
#guard TextPart.extent repeated String.length (fun _ => 8) == 17
#guard TextPart.extent repeated String.utf8ByteSize (fun _ => 8) == 20

example (value : Field → String) (h : (value player).length ≤ 8) :
    (TextPart.format repeated value).length ≤ 17 := by
  apply Nat.le_trans (TextPart.format_length_le repeated value (fun _ => 8) ?_)
  · decide
  · simpa [repeated,TextPart.slots] using h

#guard TextPart.extent (List.replicate 100000 (.slot (2 : Nat))) String.length id == 200000

end GamelibTest.Localization
