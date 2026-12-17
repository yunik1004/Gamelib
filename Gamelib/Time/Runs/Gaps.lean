import Gamelib.Time.Runs.Merge

/-! Find uncovered intervals inside a half-open window. -/

namespace Gamelib.Window

private def gapPiece (lo hi : Nat) : List Window :=
  if h : lo < hi then [⟨lo,hi,h⟩] else []

private theorem gapPiece_iff (lo hi t : Nat) :
    (∃ s ∈ gapPiece lo hi, s.active t) ↔ lo ≤ t ∧ t < hi := by
  unfold gapPiece
  split <;> simp [active] <;> omega

private def scanGaps (lo hi : Nat) : List Window → List Window
  | [] => gapPiece lo hi
  | s :: rest => gapPiece lo (min hi s.start) ++ scanGaps (max lo s.stop) hi rest

private def scanGapsRev (acc : List Window) (lo hi : Nat) : List Window → List Window
  | [] => ((gapPiece lo hi).reverseAux acc).reverse
  | s :: rest =>
    scanGapsRev ((gapPiece lo (min hi s.start)).reverseAux acc) (max lo s.stop) hi rest

private theorem scanGapsRev_eq (acc : List Window) (lo hi : Nat) (ws : List Window) :
    scanGapsRev acc lo hi ws = acc.reverse ++ scanGaps lo hi ws := by
  induction ws generalizing acc lo with
  | nil => simp [scanGapsRev,scanGaps,List.reverseAux_eq]
  | cons s rest ih => simp [scanGapsRev,scanGaps,ih,List.reverseAux_eq]

private def scanGapsFast := scanGapsRev []

@[csimp] private theorem scanGaps_fast : scanGaps = scanGapsFast := by
  funext lo hi ws
  simp [scanGapsFast,scanGapsRev_eq]

private theorem scanGaps_spec (lo hi : Nat) (ws : List Window)
    (order : ws.Pairwise (fun a b => a.stop < b.start)) :
    (scanGaps lo hi ws).Pairwise (fun a b => a.stop < b.start) ∧
    ∀ t, (∃ s ∈ scanGaps lo hi ws, s.active t) ↔
      lo ≤ t ∧ t < hi ∧ ¬∃ s ∈ ws, s.active t := by
  induction ws generalizing lo with
  | nil =>
    rw [scanGaps]
    exact ⟨by unfold gapPiece; split <;> simp,by simp [gapPiece_iff]⟩
  | cons s rest ih =>
    obtain ⟨later,ordered⟩ := List.pairwise_cons.mp order
    obtain ⟨sep,same⟩ := ih (max lo s.stop) ordered
    have ord := s.ordered
    rw [scanGaps,List.pairwise_append]
    constructor
    · refine ⟨by unfold gapPiece; split <;> simp,sep,?_⟩
      intro a ma b mb
      have bound := ((same b.start).mp ⟨b,mb,by simp [active,b.ordered]⟩).1
      unfold gapPiece at ma
      split at ma
      · obtain rfl := List.mem_singleton.mp ma
        simp; omega
      · simp at ma
    · intro t
      simp only [List.mem_append,List.mem_cons,or_and_right,exists_or,exists_eq_left,
        gapPiece_iff,same]
      by_cases before : t < s.start
      · have miss : ¬∃ u ∈ rest, u.active t := by
          rintro ⟨u,m,h⟩
          have := later u m
          simp [active] at h
          omega
        simp only [miss]; simp [active]; omega
      · by_cases hit : ∃ u ∈ rest, u.active t <;> simp only [hit] <;> simp [active] <;> omega

/-- Maximal gaps in coverage inside the half-open query. -/
def gaps (w : Window) (ws : List Window) := scanGaps w.start w.stop (runs ws)

theorem gaps_spec (w : Window) (ws : List Window) :
    (w.gaps ws).Pairwise (fun a b => a.stop < b.start) ∧
    ∀ t, (∃ s ∈ w.gaps ws, s.active t) ↔ w.active t ∧ ¬∃ s ∈ ws, s.active t := by
  obtain ⟨sep,same⟩ := scanGaps_spec w.start w.stop _ (runs_spec ws).1
  refine ⟨sep,fun t => ?_⟩
  rw [gaps,same,(runs_spec ws).2]
  simp [active,and_assoc]

@[simp] theorem runs_gaps (w : Window) (xs : List Window) :
    runs (w.gaps xs) = w.gaps xs :=
  (runs_eq_self_iff _).mpr (w.gaps_spec xs).1

@[simp] theorem gaps_runs (w : Window) (xs : List Window) :
    w.gaps (runs xs) = w.gaps xs := by
  simp only [gaps,runs_runs]

private def gapsFast (w : Window) (xs : List Window) :=
  scanGaps w.start w.stop (runs (xs.filter w.overlap))

@[csimp] private theorem gaps_fast : gaps = gapsFast := by
  funext w xs
  apply eq_of_separated (w.gaps_spec xs).1 (w.gaps_spec (xs.filter w.overlap)).1
  intro t
  rw [(w.gaps_spec xs).2,(w.gaps_spec (xs.filter w.overlap)).2]
  by_cases hit : w.active t
  · rw [w.active_filter_overlap xs hit]
  · simp [hit]

end Gamelib.Window
