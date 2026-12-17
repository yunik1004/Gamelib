import Gamelib.Presentation.Playback

namespace GamelibTest.Tracks
open Gamelib

private def music : Track String Nat := ⟨"music",0⟩
private def theme : Track String Nat := ⟨"music",3⟩
private def wind : Track String Nat := ⟨"ambient",3⟩
private def cue : Track String Nat := ⟨"ui",4⟩

private def change := Playback.transition [music,wind] [theme,wind] [cue]
#guard change == [.stop music,.start theme,.once cue]
#guard Playback.audit [wind,music] [wind,theme] change == none
#guard Playback.transition [wind,theme] [theme,wind] [cue,cue] == [.once cue,.once cue]
#guard Playback.audit [music,music] [wind] change == some .duplicateInitial
#guard Playback.audit [music,wind] [theme,wind] (change ++ [.start theme]) ==
  some (.alreadyActive 4 theme)

private def weight (x : Track String Nat) : Nat := x.asset + 1

-- Recompute each prefix from scratch to check the incremental load and tie handling.
private def agrees (xs : List (Track String Nat)) (log : List (Playback String Nat)) : Bool :=
  match Playback.run xs log, Playback.peak weight xs log with
  | .error a, .error b => a == b
  | .ok _, .ok p =>
    p.index ≤ log.length && (List.range (log.length + 1)).all fun n =>
      let part := log.take n
      match Playback.run xs part with
      | .error _ => false
      | .ok active =>
        let tracks := match part.getLast? with
          | some (.once x) => x :: active
          | _ => active
        let load := (tracks.map weight).sum
        if n < p.index then load < p.load
        else if n == p.index then load == p.load else load ≤ p.load
  | _, _ => false

private def allLogs (log : List (Playback String Nat)) : Nat → Bool
  | 0 => [[],[music],[theme],[theme,music]].all (agrees · log)
  | n+1 =>
    let commands : List (Playback String Nat) :=
      [.start music,.start theme,.stop music,.stop theme,.once music,.once theme]
    commands.all fun e => allLogs (e :: log) n

example : allLogs [] 5 = true := by native_decide

#guard Playback.demand (fun x => x.asset) ((List.range 100000).map fun i => ⟨i,2⟩)
  (some (.once ⟨0,3⟩)) == 200003

end GamelibTest.Tracks
