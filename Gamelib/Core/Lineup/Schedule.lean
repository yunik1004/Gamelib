import Gamelib.Core.Lineup.Draw

namespace Gamelib.Lineup

variable {A : Type}

section Schedule

variable {K : Type} [DecidableEq K]

/-- Assign all picks to distinct keys in the supplied order. -/
def schedule (groups : List (List A)) (slots : List K) (ticket : Nat) :
    Option (List (K × Pick A)) :=
  if slots.length = groups.length ∧ slots.Nodup then
    (draw groups ticket).map (slots.zipWith Prod.mk)
  else none

theorem schedule_iff (groups : List (List A)) (slots : List K) (ticket : Nat)
    (log : List (K × Pick A)) :
    schedule groups slots ticket = some log ↔
      slots.Nodup ∧ log.map Prod.fst = slots ∧ draw groups ticket = some (log.map Prod.snd) := by
  constructor
  · intro hit
    unfold schedule at hit
    split at hit
    · rename_i valid
      obtain ⟨xs,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
      have len : slots.length = xs.length := by
        rw [valid.1]
        simpa using (draw_spec ok).1.length_eq.symm
      exact ⟨valid.2,List.map_fst_zip (Nat.le_of_eq len),
        by rw [← List.zip_eq_zipWith,List.map_snd_zip (Nat.le_of_eq len.symm),ok]⟩
    · contradiction
  · rintro ⟨nd,keys,ok⟩
    have len : slots.length = groups.length := by
      rw [← keys]
      simpa using (draw_spec ok).1.length_eq
    rw [schedule,ite_eq_left ⟨len,nd⟩,ok,Option.map_some]
    exact congrArg some (List.zip_of_prod keys rfl).symm

/-- Check the recorded slot order as well as each group's index and value. -/
def ticketForSchedule [DecidableEq A] (groups : List (List A)) (slots : List K)
    (log : List (K × Pick A)) : Option Nat :=
  if slots.Nodup ∧ log.map Prod.fst = slots then ticketFor groups (log.map Prod.snd)
  else none

theorem ticketForSchedule_iff [DecidableEq A] (groups : List (List A)) (slots : List K)
    (log : List (K × Pick A)) (t : Nat) :
    ticketForSchedule groups slots log = some t ↔ schedule groups slots t = some log := by
  rw [schedule_iff,ticketForSchedule]
  split <;> simp [ticketFor_iff] <;> grind

inductive ScheduleIssue (K : Type) where
  | slotCount (expected actual : Nat)
  | duplicate (key : K)
  | emptyGroup (index : Nat)
  | invalidTicket (ticket exclusiveLimit : Nat)
  deriving Repr, DecidableEq

private def duplicate : List K → Option K
  | [] => none
  | x :: xs => if x ∈ xs then some x else duplicate xs

private theorem duplicate_none (slots : List K) : duplicate slots = none ↔ slots.Nodup := by
  induction slots with
  | nil => simp [duplicate]
  | cons x xs ih => by_cases h : x ∈ xs <;> simp [duplicate,h,ih]

/-- Report the first problem in the order of the constructors above. -/
def scheduleIssue (groups : List (List A)) (slots : List K) (t : Nat) :
    Option (ScheduleIssue K) :=
  if slots.length ≠ groups.length then some (.slotCount groups.length slots.length)
  else match duplicate slots with
  | some k => some (.duplicate k)
  | none =>
    let limit := count groups
    if limit = 0 then some (.emptyGroup (groups.findIdx List.isEmpty))
    else if limit ≤ t then some (.invalidTicket t limit)
    else none

theorem scheduleIssue_none_iff (groups : List (List A)) (slots : List K) (t : Nat) :
    scheduleIssue groups slots t = none ↔ (schedule groups slots t).isSome := by
  by_cases len : slots.length = groups.length
  · by_cases nd : slots.Nodup
    · simp [scheduleIssue,schedule,len,nd,(duplicate_none slots).mpr nd,draw_iff]
      split <;> simp_all
    · obtain ⟨k,h⟩ := Option.ne_none_iff_exists'.mp (mt (duplicate_none slots).mp nd)
      simp [scheduleIssue,schedule,len,nd,h]
  · simp [scheduleIssue,schedule,len]

private theorem duplicate_count {slots : List K} {k : K} (hit : duplicate slots = some k) :
    2 ≤ slots.count k := by
  induction slots with
  | nil => contradiction
  | cons x xs ih =>
    rw [duplicate] at hit
    split at hit
    · rename_i mem
      cases hit
      have := List.count_pos_iff.mpr mem
      simp
      omega
    · have := ih hit
      rw [List.count_cons]
      omega

theorem scheduleIssue_spec {groups : List (List A)} {slots : List K} {t : Nat}
    {issue : ScheduleIssue K} (hit : scheduleIssue groups slots t = some issue) :
    match issue with
    | .slotCount expected actual =>
      expected = groups.length ∧ actual = slots.length ∧ actual ≠ expected
    | .duplicate key => 2 ≤ slots.count key
    | .emptyGroup i => groups[i]? = some [] ∧ ∀ j < i, groups[j]? ≠ some []
    | .invalidTicket value limit => value = t ∧ limit = count groups ∧ 0 < limit ∧ limit ≤ value := by
  unfold scheduleIssue at hit
  split at hit
  · cases hit
    exact ⟨rfl,rfl,by assumption⟩
  split at hit
  · rename_i k dup
    cases hit
    exact duplicate_count dup
  dsimp only at hit
  split at hit
  · rename_i empty
    cases hit
    have lt := List.findIdx_lt_length.mpr ((count_zero_iff groups).mp empty)
    have info := (List.findIdx_eq lt).mp rfl
    constructor
    · rw [List.getElem?_eq_getElem lt]
      simpa using info.1
    · intro j before
      rw [List.getElem?_eq_getElem (Nat.lt_trans before lt)]
      simpa using info.2 j before
  split at hit
  · cases hit
    exact ⟨rfl,rfl,by omega,by assumption⟩
  · contradiction

end Schedule

end Gamelib.Lineup
