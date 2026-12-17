import Gamelib.Core.Lineup.Draw

namespace Gamelib.Lineup

variable {A : Type}

-- Check the unused suffix without computing a factorial or constructing any picks.
private def validFrom : List (List A) → Nat → Nat → Bool
  | [],_,t => t == 0
  | row :: rows,n,t =>
    if row.isEmpty then false else validFrom rows (n-1) (t / row.length / n)

private theorem validFrom_iff (groups : List (List A)) (t : Nat) :
    validFrom groups groups.length t ↔ t < count groups := by
  induction groups generalizing t with
  | nil => simp [validFrom,count]
  | cons row rows ih =>
    cases row with
    | nil => simp [validFrom,count]
    | cons x xs =>
      simp only [validFrom,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.length_cons,
        Nat.add_sub_cancel,ih,count,Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]

private def seek : List (List A) → Nat → Nat → Nat → Nat → Option (Pick A)
  | [],_,_,_,_ => none
  | row :: rows,n,g,slot,t =>
    if row.isEmpty then none else
    let q := t / row.length
    let pos := q % n
    if slot = pos then
      if validFrom rows (n-1) (q / n) then
        let i := t % row.length
        row[i]?.map fun v => ⟨g,i,v⟩
      else none
    else seek rows (n-1) (g+1) (if slot < pos then slot else slot-1) (q / n)

private theorem seek_eq (groups : List (List A)) (g slot t : Nat) :
    seek groups groups.length g slot t =
      (drawFrom groups g t).bind fun xs => xs[slot]? := by
  induction groups generalizing g slot t with
  | nil => simp [seek,drawFrom]; split <;> rfl
  | cons row rows ih =>
    by_cases empty : row = []
    · subst row; simp [seek,drawFrom]
    have idx := Nat.mod_lt t (List.length_pos_iff.mpr empty)
    let n := rows.length + 1
    let q := t / row.length
    have pos : q % n < n := Nat.mod_lt _ (Nat.succ_pos _)
    have valid : validFrom rows rows.length (q / n) =
        (drawFrom rows (g+1) (q / n)).isSome := by
      apply Bool.eq_iff_iff.mpr
      rw [validFrom_iff,drawFrom_iff]
    unfold q n at valid
    simp only [seek,drawFrom,List.length_cons,Nat.add_sub_cancel,List.isEmpty_iff,
      empty,↓reduceIte,List.getElem?_eq_getElem idx,ih,valid]
    cases hit : drawFrom rows (g+1) (t / row.length / (rows.length+1)) with
    | none => simp
    | some tail =>
      have len : tail.length = rows.length := by simpa using (drawFrom_spec hit).1.length_eq
      simp only [Option.isSome_some,↓reduceIte,Option.map_some,bind,Option.bind_some,
        Option.pure_def,List.getElem?_insertIdx]
      unfold q n at pos
      by_cases same : slot = t / row.length % (rows.length+1)
      · simp [same,show t / row.length % (rows.length+1) ≤ tail.length by omega]
      · simp only [same,↓reduceIte]
        split <;> rfl

/-- Read one zero-based slot. Invalid tickets, empty groups and out-of-range
slots return none. The selected pick retains its group and entry indices. -/
def pickAt? (groups : List (List A)) (slot ticket : Nat) :=
  seek groups groups.length 0 slot ticket

theorem pickAt_eq (groups : List (List A)) (slot ticket : Nat) :
    pickAt? groups slot ticket = (draw groups ticket).bind fun xs => xs[slot]? :=
  seek_eq groups 0 slot ticket

theorem pickAt_iff (groups : List (List A)) (slot ticket : Nat) :
    (pickAt? groups slot ticket).isSome ↔ slot < groups.length ∧ ticket < count groups := by
  rw [pickAt_eq,← draw_iff]
  cases hit : draw groups ticket with
  | none => simp
  | some xs =>
    have len : xs.length = groups.length := by simpa using (draw_spec hit).1.length_eq
    simp [len]

variable (test : A → Bool)

/-- Test a value at a zero-based slot of a recorded ticket. -/
def matchesSlot (groups : List (List A)) (slot ticket : Nat) : Bool :=
  ((draw groups ticket).bind fun xs => xs[slot]?).any fun p => test p.value

private def matchesPick (groups : List (List A)) (slot ticket : Nat) : Bool :=
  (pickAt? groups slot ticket).any fun p => test p.value

@[csimp] private theorem matchesSlot_fast : @matchesSlot = @matchesPick := by
  funext A test groups slot ticket
  rw [matchesPick,pickAt_eq,matchesSlot]

end Gamelib.Lineup
