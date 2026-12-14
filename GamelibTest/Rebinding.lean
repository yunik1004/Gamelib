import Gamelib.Interaction.Rebinding

namespace GamelibTest.Rebinding
open Gamelib Gamelib.Keymap

private def slots : List (Slot String String String) := [
  ⟨["game"],"jump",["A","B"]⟩,
  ⟨["menu"],"confirm",["A","B"]⟩,
  ⟨["game","menu"],"pause",["A","B"]⟩]

private def saved : List (Entry String String String) := [
  ⟨["game"],"A","jump"⟩, ⟨["menu"],"A","confirm"⟩, ⟨["game","menu"],"A","pause"⟩]

#guard conflicts saved == [("game","A"),("menu","A")]
#guard (owners saved "menu" "A").map Entry.action == ["confirm","pause"]
#guard (binding saved).resolve "menu" "A" == none
#guard missing slots (binding saved) == slots
#guard (missing slots (binding saved.dropLast)).map Slot.action == ["pause"]
#guard (binding saved.dropLast).resolve "menu" "A" == some "confirm"
#guard (binding saved.dropLast).resolve "game" "A" == some "jump"
#guard (binding saved.dropLast).resolve "other" "A" == none
#guard conflicts (saved ++ saved) == [("game","A"),("menu","A")]

-- Two different keys for the same action do not satisfy a shared control.
private def splitKeys : Binding String String String where
  resolve c k := if (c == "game") == (k == "A") then some "pause" else none
#guard missing (slots.drop 2) splitKeys == slots.drop 2

private def prefs : List (Request String) := [⟨0,"A",2⟩,⟨1,"A",2⟩,⟨2,"A",3⟩]
#guard rebind slots [] prefs ==
  .assigned (saved.dropLast ++ [⟨["game","menu"],"B","pause"⟩]) [⟨2,"A",3⟩] 3
#guard match rebind slots [⟨2,"A",0⟩] prefs with
  | .assigned es unmet total => es.map Entry.key == ["B","B","A"] &&
    unmet == prefs.take 2 && total == 4 && (missing slots (binding es)).isEmpty
  | _ => false
#guard rebind slots [⟨2,"A",1⟩,⟨1,"A",1⟩] [] == .impossible
#guard rebind slots [] [⟨3,"B",0⟩] == .invalidRow ⟨3,"B",0⟩
#guard rebind slots [⟨1,"X",1⟩] [] == .impossible
#guard rebind (slots ++ [⟨["menu"],"back",[]⟩]) [] [] == .impossible
#guard rebind (slots.take 0) [] [] == .assigned [] [] 0

-- Enumerate every triple of keys independently of the assignment solver.
private def layouts (a b c : Slot Bool Bool Nat) : List Nat :=
  a.choices.flatMap fun x => b.choices.flatMap fun y => c.choices.filterMap fun z =>
    let good := [false,true].all fun mode =>
      let active := [(a,x),(b,y),(c,z)].filter fun t => t.1.contexts.contains mode
      let keys := active.map Prod.snd
      keys.eraseDups.length == keys.length
    if good then some ((if x then 1 else 0) + (if y then 2 else 0) + (if z then 4 else 0))
    else none

private def options (action : Nat) : List (Slot Bool Bool Nat) :=
  [[true],[false],[true,false]].flatMap fun contexts =>
    [[],[false],[true],[true,false]].map fun choices => ⟨contexts,action,choices⟩

private def agrees (a b c : Slot Bool Bool Nat) : Bool :=
  let totals := layouts a b c
  match rebind [a,b,c] [] [⟨0,false,1⟩,⟨1,false,2⟩,⟨2,false,4⟩] with
  | .impossible => totals.isEmpty
  | .invalidRow _ => false
  | .assigned es _ n => totals.contains n && totals.all (n ≤ ·) &&
    (conflicts es).isEmpty && (missing [a,b,c] (binding es)).isEmpty

example : ((options 0).all fun a => (options 1).all fun b =>
    (options 2).all (agrees a b)) = true := by native_decide

private def one (_ : String) := 1
#guard (compact slots [] ["A"] one).isNone
#guard (compact (slots.take 2) [] ["A","A"] one).map Prod.snd == some (["A"],1)
#guard (compact slots [⟨2,"B",0⟩] ["B","A","B"] one).map Prod.snd == some (["B","A"],2)
#guard (compact slots [⟨3,"B",0⟩] ["A","B"] one).isNone
#guard (compact slots [⟨1,"A",0⟩] ["B"] one).isNone
#guard (compact (slots.take 0) [] [] one).map Prod.snd == some ([],0)
#guard (compact slots [] ((List.range 100).map toString ++ ["A","B"]) one).map Prod.snd ==
  some (["A","B"],2)

-- A single costly key can cover both contexts. Two cheaper controls can win on total cost.
private def shared : List (Slot String String String) :=
  [⟨["game"],"jump",["A","X"]⟩,⟨["menu"],"confirm",["B","X"]⟩]
#guard (compact shared [] ["A","B","X"] one).map Prod.snd == some (["X"],1)
#guard (compact shared [] ["A","B","X"] (fun k => if k == "X" then 4 else 1)).map Prod.snd ==
  some (["A","B"],2)
#guard (compact shared [⟨0,"A",0⟩] ["A","B","X"] one).map (·.2.2) == some 2

private def compactAgrees (a b c : Slot Bool Bool Nat) (available : List Bool) : Bool :=
  let cost := fun k : Bool => if k then 1 else 3
  let valid := (layouts a b c).filter fun n =>
    (n == 7 || available.contains false) && (n == 0 || available.contains true)
  let price := fun n : Nat => (if n == 7 then 0 else 3) + (if n == 0 then 0 else 1)
  match compact [a,b,c] [] available cost with
  | none => valid.isEmpty
  | some (es,keys,total) =>
    let code := (es.zipIdx.map fun (e,i) => if e.key then 2^i else 0).sum
    valid.contains code && price code == total && valid.all (fun n => total ≤ price n) &&
      keys == available.eraseDups.filter (es.map Entry.key).contains &&
      (conflicts es).isEmpty && (missing [a,b,c] (binding es)).isEmpty

example : ((options 0).all fun a => (options 1).all fun b =>
    (options 2).all fun c => [[],[false],[true],[true,false,true]].all (compactAgrees a b c)) =
    true := by native_decide

end GamelibTest.Rebinding
