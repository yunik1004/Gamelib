import Gamelib.Verification.VariantStrategy

open Gamelib
namespace VariantStrategyTest

def game : System (Option Bool) Bool Unit :=
  ⟨none,fun s a => if s.isSome then none else some ⟨some a,[]⟩⟩
def both := [false,true]
def locked : VariantPlan (Option Bool) Bool Unit Bool where
  available
    | none => both
    | some b => [b]
  allows _ _ _ u v := u == v

-- Each complete recording has a solution, but the initial choice would need foresight.
#guard locked.findConflict game both 3 == .unreachable
#guard locked.strategy game both both 0 == .impossible
#guard locked.strategy game both both 1 == .impossible
#guard locked.strategy game [false] both 1 matches .ready _
#guard locked.strategy game both [] 0 == .impossible

def flexible : VariantPlan (Option Bool) Bool Unit Bool := { locked with allows := fun _ _ _ u v => u || !v }
#guard flexible.strategy game both both 0 == .cutoff
def showPath (xs : List Bool) :=
  match flexible.strategy game both both 1 with
  | .ready safe => flexible.display game both both safe xs
  | _ => none
#guard showPath [] == some [true]
#guard showPath [false] == some [true,false]
#guard showPath [true] == some [true,true]
#guard showPath [true,false] == none
#guard flexible.strategy game both [false] 1 == .impossible

def loopGame : System Unit Bool Unit := ⟨(),fun _ _ => some ⟨(),[]⟩⟩

-- Enumerate all sixteen reply tables and both openings on a looping game.
def compare (mask : Nat) :=
  let index := fun u a : Bool => 2*u.toNat + a.toNat
  let allowed := fun u a (v : Bool) => mask.testBit (2*index u a + v.toNat)
  let plan : VariantPlan Unit Bool Unit Bool :=
    ⟨fun _ => both,fun _ a _ u v => allowed u a v⟩
  let possible := (List.range 16).any fun table =>
    let reply := fun u a => table.testBit (index u a)
    let works := fun u => both.all fun a => allowed u a (reply u a)
    both.any fun first => works first && both.all fun a => works (reply first a)
  match plan.strategy loopGame both both 1 with
  | .ready safe =>
    possible && both.all fun a => both.all fun b =>
      match plan.display loopGame both both safe [a,b] with
      | some [u,v,w] => allowed u a v && allowed v b w &&
          plan.display loopGame both both safe [a] == some [u,v]
      | _ => false
  | .impossible => !possible
  | .cutoff => false

#guard (List.range 256).all compare

end VariantStrategyTest
