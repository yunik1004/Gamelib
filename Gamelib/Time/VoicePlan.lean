import Gamelib.Core.Foundation.Sum
import Gamelib.Time.Voices.Planning

namespace Gamelib.VoicePool

/-- A bus in one scene. Minimums are mandatory even when the scene has zero
frequency. Targets and weights determine the cost of missing playback. -/
structure Scenario (I T : Type) where
  bus : I
  bookings : List (Booking I T)
  limit : Nat
  minimum : Voice T → Nat := fun _ => 0
  target : Voice T → Nat := fun v => v.slot.stop - v.slot.start
  weight : Voice T → Nat := fun _ => 1
  frequency : Nat := 1

variable {I T P : Type} [DecidableEq I]

namespace Scenario

variable (s : Scenario I T) (priority : T → Nat)

def Passes := (VoicePool.mk s.limit priority).Meets s.bus s.bookings s.minimum

def cost := s.frequency *
  (VoicePool.mk s.limit priority).shortfallCost s.bus s.bookings s.target s.weight

/-- Reuse each simulation for both the mandatory check and the soft score. -/
def prepareScore : (T → Nat) → Option Nat :=
  let play := prepareDurations s.bus s.bookings
  fun policy =>
    let played := play ⟨s.limit,policy⟩
    if (played.filter fun (v,n) => n < s.minimum v).isEmpty then
      some (s.frequency * sumBy (fun (v,n) => s.weight v * (s.target v - n))
        (played.filter fun (v,n) => n < s.target v))
    else none

theorem prepareScore_iff (n : Nat) :
    s.prepareScore priority = some n ↔ s.Passes priority ∧ n = s.cost priority := by
  let pool := VoicePool.mk s.limit priority
  change (if (pool.shortfalls s.bus s.bookings s.minimum).isEmpty then
    some (s.cost priority) else none) = some n ↔
    pool.Meets s.bus s.bookings s.minimum ∧ n = s.cost priority
  rw [← shortfalls_empty_iff]
  cases pool.shortfalls s.bus s.bookings s.minimum <;> simp [eq_comm]

end Scenario

private def totalScore (policy : T → Nat) : List ((T → Nat) → Option Nat) → Option Nat
  | [] => some 0
  | check :: rest => do
    let n ← check policy
    return n + (← totalScore policy rest)

private def accumulate (policy : T → Nat) (total : Nat) :
    List ((T → Nat) → Option Nat) → Option Nat
  | [] => some total
  | check :: rest => do
    let n ← check policy
    accumulate policy (total + n) rest

private theorem accumulate_eq (policy : T → Nat) (total : Nat)
    (checks : List ((T → Nat) → Option Nat)) :
    accumulate policy total checks = (totalScore policy checks).map (total + ·) := by
  induction checks generalizing total with
  | nil => simp [accumulate,totalScore]
  | cons check rest ih =>
    cases h : check policy <;> simp [accumulate,totalScore,h,ih,Function.comp_def,Nat.add_assoc]
    cases totalScore policy rest <;> rfl

private def totalScoreTR (policy : T → Nat) := accumulate policy 0

@[csimp] private theorem totalScore_fast : @totalScore = @totalScoreTR := by
  funext T policy checks
  simp [totalScoreTR,accumulate_eq]

variable (scenes : List (Scenario I T))

private theorem totalScore_iff (policy : T → Nat) (n : Nat) :
    totalScore policy (scenes.map Scenario.prepareScore) = some n ↔
      (∀ s ∈ scenes, s.Passes policy) ∧ n = (scenes.map fun s => s.cost policy).sum := by
  induction scenes generalizing n with
  | nil => simp [totalScore,eq_comm]
  | cons s rest ih =>
    simp only [List.map_cons,totalScore,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Scenario.prepareScore_iff,ih,List.forall_mem_cons,List.sum_cons]
    simp [eq_comm]
    grind

/-- Pick one priority policy for every supplied scene. Stop testing a policy
on its first failed minimum. Ties keep the first passing candidate. -/
def bestAcross (policies : List P) (priority : P → T → Nat) : Option (P × Nat) :=
  let checks := scenes.map Scenario.prepareScore
  (policies.filterMap fun p => (totalScore (priority p) checks).map (Prod.mk p)).minOn? Prod.snd

theorem bestAcross_spec (policies : List P) (priority : P → T → Nat) :
    let valid := fun p => p ∈ policies ∧ ∀ s ∈ scenes, s.Passes (priority p)
    let score := fun p => (scenes.map fun s => s.cost (priority p)).sum
    match bestAcross scenes policies priority with
    | none => ∀ p, ¬ valid p
    | some (p,n) => valid p ∧ n = score p ∧ ∀ q, valid q → n ≤ score q := by
  intro valid score
  let entries := policies.filterMap fun p =>
    (totalScore (priority p) (scenes.map Scenario.prepareScore)).map (Prod.mk p)
  have mem (p : P) (n : Nat) : (p,n) ∈ entries ↔ valid p ∧ n = score p := by
    simp [entries,List.mem_filterMap,Option.map_eq_some_iff,totalScore_iff,valid,score,and_assoc]
    grind
  unfold bestAcross
  cases h : entries.minOn? Prod.snd with
  | none =>
    intro p ok
    have present := List.isSome_minOn?_of_mem (f := Prod.snd) ((mem p _).mpr ⟨ok,rfl⟩)
    simp [h] at present
  | some winner =>
    obtain ⟨p,n⟩ := winner
    obtain ⟨ok,eq⟩ := (mem p n).mp (List.minOn?_mem h)
    refine ⟨ok,eq,?_⟩
    intro q pass
    have best := List.apply_get_minOn?_le_of_mem (f := Prod.snd) ((mem q _).mpr ⟨pass,rfl⟩)
    rw [Option.get_of_eq_some _ h] at best
    exact best

end Gamelib.VoicePool
