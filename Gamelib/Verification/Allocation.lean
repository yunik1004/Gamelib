import Gamelib.Verification.Progress
namespace Gamelib

/-- Enumerate assignments with one legal destination per item and capacity one per slot. -/
def allocations {I S : Type} [DecidableEq S] (allowed : I → List S) :
    List I → List (List (I × S))
  | [] => [[]]
  | x :: xs =>
    let slots := (allowed x).eraseDups
    if slots.isEmpty then [] else
    (allocations allowed xs).flatMap fun a =>
      let occupied := a.map Prod.snd
      slots.filterMap fun s =>
        if occupied.contains s then none else some ((x,s)::a)

/-- Grow backwards from the goal set. The index of the first layer is an escape rank. -/
def layersTo {S : Type} [DecidableEq S] (states : List S) (next : S → List S)
    (known : List S) : Nat → List (List S)
  | 0 => [known]
  | n+1 =>
    let added := states.filter fun s => !known.contains s && (next s).any known.contains
    if added.isEmpty then [known] else known :: layersTo states next (added ++ known) n

private theorem layersTo_ne_nil {S : Type} [DecidableEq S] (states : List S)
    (next : S → List S) (known : List S) (fuel : Nat) :
    layersTo states next known fuel ≠ [] := by
  cases fuel with
  | zero => simp [layersTo]
  | succ n => rw [layersTo]; split <;> simp

private theorem layersTo_spec {S : Type} [DecidableEq S] (states : List S)
    (next : S → List S) (closed : ∀ a ∈ states, ∀ b ∈ next a, b ∈ states)
    (goals known : List S) (fuel : Nat)
    (bound : (states.filter (!known.contains ·)).length ≤ fuel)
    (base : goals ⊆ known)
    (sound : ∀ x ∈ known, ∃ t ∈ goals, PathTo next x t)
    (s : S) (hs : s ∈ states) :
    s ∈ (layersTo states next known fuel).getLast?.getD [] ↔
      ∃ t ∈ goals, PathTo next s t := by
  induction fuel generalizing known
  all_goals
    let added := states.filter fun x => !known.contains x && (next x).any known.contains
    have mem (x : S) : x ∈ added ↔ x ∈ states ∧ x ∉ known ∧ ∃ y ∈ next x, y ∈ known := by
      simp [added]
    have fixed (stop : added = []) :
        s ∈ known ↔ ∃ t ∈ goals, PathTo next s t := by
      refine ⟨sound s, ?_⟩
      rintro ⟨t, goal, path⟩
      by_cases h : s ∈ known
      · exact h
      have avoid := path.stays (fun x => x ∈ states ∧ x ∉ known) ⟨hs,h⟩ (by
        intro x hx y hy
        refine ⟨closed x hx.1 y hy, fun hit => ?_⟩
        have bad := (mem x).mpr ⟨hx.1,hx.2,y,hy,hit⟩
        rw [stop] at bad
        contradiction)
      exact absurd (base goal) avoid.2
    have dec (h : added ≠ []) :
        (states.filter (!(added ++ known).contains ·)).length <
          (states.filter (!known.contains ·)).length := by
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨h1,h2,_⟩ := (mem x).mp hx
      exact Network.remaining_lt states known added h1 h2 hx
    rw [layersTo]
  case zero =>
    apply fixed
    by_cases h : added = []
    · exact h
    · have := dec h
      omega
  case succ n ih =>
    change s ∈ (if added.isEmpty then [known] else
      known :: layersTo states next (added ++ known) n).getLast?.getD [] ↔ _
    split
    · rename_i stop
      exact fixed (List.isEmpty_iff.mp stop)
    · rename_i grow
      have lt := dec (fun h => grow (List.isEmpty_iff.mpr h))
      rw [List.getLast?_cons_of_ne_nil (layersTo_ne_nil _ _ _ _)]
      apply ih _ (by omega) (fun _ h => List.mem_append_right _ (base h))
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨y,hy,hit⟩ := ((mem x).mp h).2.2
        obtain ⟨t,ht,path⟩ := sound y hit
        exact ⟨t,ht,.step hy path⟩
      · exact sound x h

/-- The last backward layer contains every listed state with a finite path to a goal. -/
theorem mem_last_layersTo {S : Type} [DecidableEq S] (states : List S)
    (next : S → List S) (closed : ∀ a ∈ states, ∀ b ∈ next a, b ∈ states)
    (goals : List S) (s : S) (hs : s ∈ states) :
    s ∈ (layersTo states next goals states.length).getLast?.getD [] ↔
      ∃ t ∈ goals, PathTo next s t :=
  layersTo_spec states next closed goals goals states.length (List.length_filter_le _ _)
    (fun _ h => h) (fun x h => ⟨x,h,.here x⟩) s hs

def progressTo {S : Type} [DecidableEq S] (states : List S) (next : S → List S)
    (goal : S → Bool) : Progress S :=
  let ls := layersTo states next (states.filter goal) states.length
  ⟨states,next,goal,fun s => ls.findIdx (·.contains s)⟩

end Gamelib
