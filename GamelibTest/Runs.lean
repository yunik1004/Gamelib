import Gamelib.Time.Runs

namespace GamelibTest.Runs
open Gamelib

private def layers : List Window :=
  [⟨8,10,by decide⟩,⟨1,4,by decide⟩,⟨0,2,by decide⟩,⟨4,5,by decide⟩,
   ⟨6,7,by decide⟩,⟨1,2,by decide⟩,⟨0,2,by decide⟩]

#guard (Window.runs layers).map (fun w => (w.start,w.stop)) == [(0,5),(6,7),(8,10)]
#guard Window.onsets layers == [0,6,8]
#guard Window.recentOnsets layers 8 8 == [6,8]
#guard Window.recentOnsets layers 9 8 == [0,6,8]
#guard (Window.onsetOverloads layers 0 0).isEmpty
#guard (Window.onsetOverloads [] 9 0).isEmpty
#guard (Window.onsetOverloads layers 9 2).map (fun (w,ss) => (w.start,w.stop,ss)) ==
  [(8,9,[0,6,8])]
#guard (Window.onsetOverloads layers 8 2).isEmpty

private def sparse : List Window :=
  [⟨10^12,10^12+4,by decide⟩,⟨0,1,by decide⟩]
#guard (Window.onsetOverloads sparse (10^12+1) 1).map (fun (w,_) => (w.start,w.stop)) ==
  [(10^12,10^12+1)]

private def check (n : Nat) :=
  let ws := (List.range 6).filterMap fun i =>
    let duration := n / 3^i % 3
    if h : 0 < duration then some (Window.mk i (i+duration) (by omega)) else none
  let lit (t : Nat) := ws.any (·.active t)
  let starts := (List.range 8).filter fun t => lit t && (t == 0 || !lit (t-1))
  Window.onsets ws.reverse == starts &&
    (List.range 7).all fun width => (List.range 4).all fun limit =>
      let reports := Window.onsetOverloads ws.reverse width limit
      (List.range 14).all fun t =>
        let expected := starts.filter fun s => t + 1 - width ≤ s && s ≤ t
        let actual := (reports.filter fun p => p.1.active t).map Prod.snd
        actual == if limit < expected.length then [expected] else []

#guard (List.range 729).all check

end GamelibTest.Runs
