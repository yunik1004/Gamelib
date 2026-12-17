import Gamelib.Core.Foundation.Types
import Gamelib.Core.Threshold.Basic
import Gamelib.Core.Threshold.Prefix
import Gamelib.Interaction.TapPlan.Instant
import Gamelib.Interaction.TapPlan.Spaced.Search

/-! Combine per-key tap schedules and diagnose minimum-gap failures in chart order. -/

namespace Gamelib.InputCue

variable {K : Type} [DecidableEq K]

open TapPlan.Internal

-- Rest exclusions already live in bs. Each key only needs its press rows.
private def lane (k : K) : List (InputCue K) → List (InputCue K)
  | [] => []
  | .rest .. :: cs => lane k cs
  | .press p :: cs =>
    if k = p.key then .press p :: lane k cs else lane k cs

private def Legal (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K)) (xs : Timeline Nat K) :=
  Matches cs xs ∧ Free bs xs ∧ Spaced gap xs

omit [DecidableEq K] in
private theorem legal_tail {gap : K → Nat} {bs : Blocks K} {p : Prompt K}
    {cs : List (InputCue K)} {x : Timed Nat K} {xs : Timeline Nat K}
    (h : Legal gap bs (.press p :: cs) (x::xs)) : Legal gap bs cs xs :=
  ⟨h.1.2.2.2,fun y m => h.2.1 y (List.mem_cons_of_mem _ m),(List.pairwise_cons.mp h.2.2).2⟩

omit [DecidableEq K] in
private theorem legal_prepend {gap : K → Nat} {bs : Blocks K} {p : Prompt K}
    {cs ds : List (InputCue K)} {x : Timed Nat K} {xs ys : Timeline Nat K}
    (head : Legal gap bs (.press p :: cs) (x::xs)) (tail : Legal gap bs ds ys)
    (sub : ∀ y ∈ ys, y.event = p.key → y ∈ xs) :
    Legal gap bs (.press p :: ds) (x::ys) := by
  obtain ⟨⟨key,hit,priority,_⟩,free,sep⟩ := head
  refine ⟨⟨key,hit,fun y m k => priority y (sub y m k) k,tail.1⟩,?_,
    List.pairwise_cons.mpr ⟨?_,tail.2.2⟩⟩
  · intro y mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact free y (by simp)
    exact tail.2.1 y m
  · intro y m k
    exact (List.pairwise_cons.mp sep).1 y (sub y m (k.trans key)) k

private theorem legal_lane (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K))
    (xs : Timeline Nat K) (ok : Legal gap bs cs xs) (k : K) :
    Legal gap bs (lane k cs) (xs.filter (·.event == k)) := by
  induction cs generalizing xs with
  | nil => rw [show xs = [] from ok.1]; simp [Legal,lane,Matches,Free,Spaced]
  | cons c cs ih =>
    cases c with
    | rest => exact ih xs ok
    | press p =>
      cases xs with
      | nil => exact False.elim ok.1
      | cons x xs =>
        have key := ok.1.1
        have tail := ih xs (legal_tail ok)
        by_cases h : k = p.key
        · rw [lane,ite_eq_left h,List.filter_cons_of_pos (by simp [key,h])]
          exact legal_prepend ok tail (fun y m _ => (List.mem_filter.mp m).1)
        rw [lane,ite_eq_right h,List.filter_cons_of_neg (by simp [key,Ne.symm h])]
        exact tail

private abbrev Plans (K : Type) := K → Option (Timeline Nat K)

private def consume (f : Plans K) (k : K) (xs : Timeline Nat K) : Plans K :=
  fun j => if j = k then some xs else f j

private def weave (f : Plans K) : List (InputCue K) → Option (Timeline Nat K)
  | [] => some []
  | .rest .. :: cs => weave f cs
  | .press p :: cs =>
    match f p.key with
    | some (x :: xs) => (weave (consume f p.key xs) cs).map (x :: ·)
    | _ => none

private def Solved (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K)) (f : Plans K) :=
  ∀ k, match f k with
  | some xs => Legal gap bs (lane k cs) xs
  | none => ∀ xs, ¬Legal gap bs (lane k cs) xs

private theorem weave_spec (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K))
    (f : Plans K) (done : Solved gap bs cs f) :
    match weave f cs with
    | some xs => Legal gap bs cs xs ∧ ∀ x ∈ xs, ∃ ys, f x.event = some ys ∧ x ∈ ys
    | none => ∀ xs, ¬Legal gap bs cs xs := by
  induction cs generalizing f with
  | nil => simp [weave,Legal,Matches,Free,Spaced]
  | cons c cs ih =>
    cases c with
    | rest =>
      have tail := ih f done
      rw [weave]
      cases eq : weave f cs <;> rw [eq] at tail <;> exact tail
    | press p =>
      have here := done p.key
      rw [lane,ite_eq_left rfl] at here
      rw [weave]
      cases h : f p.key with
      | none =>
        rw [h] at here
        intro xs ok
        have bad := legal_lane gap bs _ xs ok p.key
        rw [lane,ite_eq_left rfl] at bad
        exact here _ bad
      | some ys =>
        rw [h] at here
        cases ys with
        | nil => exact False.elim here.1
        | cons y ys =>
          have next : Solved gap bs cs (consume f p.key ys) := by
            intro k
            by_cases same : k = p.key
            · subst k
              rw [consume,ite_eq_left rfl]
              exact legal_tail here
            have prev := done k
            rw [lane,ite_eq_right same] at prev
            rw [consume,ite_eq_right same]
            exact prev
          have tail := ih _ next
          dsimp only
          cases eq : weave (consume f p.key ys) cs <;> rw [eq] at tail
          · intro xs ok
            cases xs with
            | nil => exact False.elim ok.1
            | cons x xs => exact tail xs (legal_tail ok)
          · rename_i zs
            refine ⟨legal_prepend here tail.1 ?_,?_⟩
            · intro z m same
              obtain ⟨_,member,inside⟩ := tail.2 z m
              rw [consume,ite_eq_left same] at member
              cases member
              exact inside
            · intro z mem
              rcases List.mem_cons.mp mem with rfl | m
              · exact ⟨_,by rw [here.1.1,h],by simp⟩
              obtain ⟨us,member,inside⟩ := tail.2 z m
              unfold consume at member
              split at member
              · rename_i same
                cases member
                exact ⟨_,by rw [same,h],List.mem_cons_of_mem _ inside⟩
              exact ⟨us,member,inside⟩

private def lookupPlan (solve : Plans K) (cached : List (K × Option (Timeline Nat K)))
    (k : K) : Option (Timeline Nat K) :=
  match cached.lookup k with
  | some result => result
  | none => solve k

private theorem lookupPlan_eq (solve : Plans K) (keys : List K) :
    lookupPlan solve (keys.map fun k => (k,solve k)) = solve := by
  funext k
  induction keys with
  | nil => rfl
  | cons x xs ih =>
    by_cases same : k = x
    · subst x; simp [lookupPlan]
    simp only [lookupPlan,List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr same]
    exact ih

private def independent (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K)) :=
  if ordered cs then inOrder gap bs cs
  else
    let solve := fun k => dispatch gap bs (lane k cs)
    let keys := pressKeys cs
    let cached := keys.map fun k => (k,solve k)
    weave (lookupPlan solve cached) cs

private theorem independent_spec (gap : K → Nat) (bs : Blocks K) (cs : List (InputCue K)) :
    match independent gap bs cs with
    | some xs => Matches cs xs ∧ Free bs xs ∧ Spaced gap xs
    | none => ∀ xs, Matches cs xs → Free bs xs → ¬Spaced gap xs := by
  unfold independent
  by_cases h : ordered cs
  · rw [ite_eq_left h]
    exact inOrder_spec gap bs cs h
  rw [ite_eq_right h]
  simp only [lookupPlan_eq]
  let f := fun k => dispatch gap bs (lane k cs)
  have done : Solved gap bs cs f := by
    intro k
    have spec := dispatch_spec gap bs (lane k cs)
    unfold f
    cases eq : dispatch gap bs (lane k cs) <;> rw [eq] at spec
    · exact fun xs ok => spec xs ok.1 ok.2.1 ok.2.2
    exact spec
  have result := weave_spec gap bs cs f done
  cases eq : weave f cs <;> rw [eq] at result
  · exact fun xs ok free sep => result xs ⟨ok,free,sep⟩
  exact result.1

/-- Plan taps with a per-key minimum separation in ticks. Zero permits simultaneous taps. -/
def planSpaced (gap : K → Nat) (cs : List (InputCue K)) := independent gap (rests cs) cs

theorem planSpaced_spec (gap : K → Nat) (cs : List (InputCue K)) :
    match planSpaced gap cs with
    | some xs => Fits cs xs ∧ Spaced gap xs
    | none => ∀ xs, Fits cs xs → ¬Spaced gap xs := by
  have h := independent_spec gap (rests cs) cs
  unfold planSpaced
  cases eq : independent gap (rests cs) cs <;> rw [eq] at h
  · exact fun xs ok => h xs ok.1 ((free_rests ..).mpr ok.2)
  · exact ⟨⟨h.1,(free_rests ..).mp h.2.1⟩,h.2.2⟩

theorem planSpaced_iff (gap : K → Nat) (cs : List (InputCue K)) :
    (planSpaced gap cs).isSome ↔ ∃ xs, Fits cs xs ∧ Spaced gap xs := by
  have h := planSpaced_spec gap cs
  cases eq : planSpaced gap cs <;> rw [eq] at h
  · exact iff_of_false (by simp) fun ⟨xs,ok,sep⟩ => h xs ok sep
  · exact iff_of_true rfl ⟨_,h⟩

theorem planSpaced_fits {cs : List (InputCue K)} {xs : Timeline Nat K} {gap : K → Nat}
    (ok : planSpaced gap cs = some xs) : Fits cs xs := by
  have spec := planSpaced_spec gap cs
  rw [ok] at spec
  exact spec.1

/-- Return the same taps as `planSpaced` or the first zero-based row that
makes its prefix infeasible. The index counts both presses and rests. -/
def planSpacedChecked (gap : K → Nat) (cs : List (InputCue K)) : Except Nat (Timeline Nat K) :=
  Threshold.checkPrefixes (planSpaced gap) cs

theorem planSpacedChecked_toOption (gap : K → Nat) (cs : List (InputCue K)) :
    (planSpacedChecked gap cs).toOption = planSpaced gap cs :=
  Threshold.checkPrefixes_toOption _ _

theorem planSpacedChecked_spec (gap : K → Nat) (cs : List (InputCue K)) :
    match planSpacedChecked gap cs with
    | .ok xs => Fits cs xs ∧ Spaced gap xs
    | .error i => i < cs.length ∧
        ∀ n, (∃ ys, Fits (cs.take n) ys ∧ Spaced gap ys) ↔ n ≤ i := by
  have result := Threshold.checkPrefixes_spec (planSpaced gap) cs (fun rows xs => Fits rows xs ∧ Spaced gap xs) ?_ ?_ ?_
  · unfold planSpacedChecked
    cases h : Threshold.checkPrefixes (planSpaced gap) cs <;> rw [h] at result <;> exact result
  · intro rows
    have spec := planSpaced_spec gap rows
    cases h : planSpaced gap rows <;> rw [h] at spec
    · exact fun xs ok => spec xs ok.1 ok.2
    · exact spec
  · exact ⟨[],by simp [Fits,Matches,Spaced]⟩
  · intro rows xs ok n
    obtain ⟨ys,sub,fit⟩ := ok.1.sublist (List.take_sublist n rows)
    exact ⟨ys,fit,List.Pairwise.sublist sub ok.2⟩

/-- Largest feasible uniform same-key gap up to the supplied cap. -/
def greatestGap (cs : List (InputCue K)) (cap : Nat) : Option Nat :=
  Threshold.greatest? (fun g => (planSpaced (fun _ => g) cs).isSome) cap

theorem greatestGap_spec (cs : List (InputCue K)) (cap : Nat) :
    let feasible := fun g => ∃ xs, Fits cs xs ∧ Spaced (fun _ => g) xs
    match greatestGap cs cap with
    | none => ∀ g, g ≤ cap → ¬feasible g
    | some g => feasible g ∧ g ≤ cap ∧ ∀ n, n ≤ cap → feasible n → n ≤ g := by
  apply Threshold.greatest_spec _ _ (fun g => planSpaced_iff (fun _ => g) cs)
  rintro a b ⟨xs,ok,sep⟩ le
  refine ⟨xs,ok,List.Pairwise.imp ?_ sep⟩
  intro x y h same
  have := h same
  dsimp only at this ⊢
  omega

end Gamelib.InputCue
