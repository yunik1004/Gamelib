import Gamelib.Time.Capacity.Overload
import Gamelib.Time.Runs.Merge

/-! Report when too many runs start within a rolling time window. -/

namespace Gamelib.Window

private def charges (ws : List Window) (width : Nat) : List (Booking Unit Nat) :=
  if h : 0 < width then
    (onsets ws).map fun s => ⟨(),s,⟨s,s+width,by omega⟩⟩
  else []

private theorem charges_active (ws : List Window) (width t : Nat) :
    Capacity.activeAt () (charges ws width) t = recentOnsets ws width t := by
  unfold charges
  split
  · simp [Capacity.activeAt,List.filter_map,Function.comp_def,active,recentOnsets]
  · have : width = 0 := by omega
    simp [Capacity.activeAt,recentOnsets,this,List.filter_eq_nil_iff]

/-- Report each over-limit interval with the starts responsible for it.
A zero-width window counts no starts. -/
def onsetOverloads (ws : List Window) (width limit : Nat) : List (Window × List Nat) :=
  (Capacity.mk limit (fun _ => 1)).overloadWindows () (charges ws width)

theorem onsetOverloads_iff (ws : List Window) (width limit t : Nat) (starts : List Nat) :
    (∃ w, (w,starts) ∈ onsetOverloads ws width limit ∧ w.active t) ↔
      limit < (recentOnsets ws width t).length ∧ starts = recentOnsets ws width t := by
  rw [onsetOverloads,Capacity.overloadWindows_iff,Capacity.loadAt,charges_active]
  simp [Capacity.load,List.map_const',List.sum_replicate_nat]

end Gamelib.Window
