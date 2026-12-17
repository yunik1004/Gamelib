/-! Decode an 8-bit sRGB channel to rational bounds in linear light. -/

namespace Gamelib.SRGB

/-- Inclusive rational bounds for one linear channel or a relative luminance. -/
structure Bounds where
  low : Rat
  high : Rat
  deriving DecidableEq, Repr

def Bounds.contains (b : Bounds) (x : Rat) := b.low ≤ x ∧ x ≤ b.high

def Bounds.valid (b : Bounds) := 0 ≤ b.low ∧ b.low ≤ b.high ∧ b.high ≤ 1

private def bisect (target lo hi : Rat) : Nat → Bounds
  | 0 => ⟨lo,hi⟩
  | n+1 =>
    let mid := (lo + hi) / 2
    if mid^5 ≤ target then bisect target mid hi n else bisect target lo mid n

private theorem bisect_spec (target lo hi : Rat) (n : Nat) (start : 0 ≤ lo)
    (ordered : lo ≤ hi) (stop : hi ≤ 1) (left : lo^5 ≤ target) (right : target ≤ hi^5) :
    let b := bisect target lo hi n
    b.valid ∧ b.low^5 ≤ target ∧ target ≤ b.high^5 ∧
      (b.high - b.low) * 2^n = hi - lo := by
  induction n generalizing lo hi with
  | zero => simp [bisect,Bounds.valid,start,ordered,stop,left,right]
  | succ n ih =>
    rw [bisect]
    let mid := (lo + hi) / 2
    have l : lo ≤ mid := by unfold mid; grind
    have h : mid ≤ hi := by unfold mid; grind
    split
    · rename_i yes
      obtain ⟨ok,a,b,width⟩ := ih mid hi (by grind) h stop yes right
      refine ⟨ok,a,b,?_⟩
      rw [Rat.pow_succ,← Rat.mul_assoc,width]
      unfold mid
      grind
    · rename_i no
      obtain ⟨ok,a,b,width⟩ := ih lo mid start l (by grind) left (by grind)
      refine ⟨ok,a,b,?_⟩
      rw [Rat.pow_succ,← Rat.mul_assoc,width]
      unfold mid
      grind

def encoded (v : UInt8) : Rat := v.toNat / (255 : Rat)

def base (v : UInt8) : Rat := (encoded v + 55/1000) / (1055/1000)

/-- Bound the nonlinear branch by comparing fifth powers with the twelfth power
of the normalized input. Each iteration halves the interval. Compiled code
reuses bounds at six and 24 bisections for each byte on demand. -/
def channel (v : UInt8) (iterations : Nat := 24) : Bounds :=
  if encoded v ≤ 4045/100000 then
    let y := encoded v / (1292/100)
    ⟨y,y⟩
  else if v == 255 then ⟨1,1⟩
  else bisect (base v ^ 12) 0 1 iterations

private theorem power_unit (x : Rat) (lo : 0 ≤ x) (hi : x ≤ 1) (n : Nat) : x^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_right ih lo
    grind

theorem channel_spec (v : UInt8) (iterations : Nat) :
    let b := channel v iterations
    b.valid ∧ (b.high - b.low) * 2^iterations ≤ 1 ∧
      if encoded v ≤ 4045/100000 then b.low = encoded v / (1292/100) ∧ b.high = b.low
      else b.low^5 ≤ base v ^ 12 ∧ base v ^ 12 ≤ b.high^5 := by
  have pos : 0 ≤ (v.toNat : Rat) := Rat.natCast_nonneg
  have cap : (v.toNat : Rat) ≤ 255 := by
    have le : v.toNat ≤ 255 := by have := v.toNat_lt; omega
    exact_mod_cast le
  unfold channel
  split
  · simp [Bounds.valid,encoded] at *
    grind
  · split
    · rename_i white
      have eq : v = 255 := by simpa using white
      subst v
      simp [Bounds.valid,show (1 : Rat) - 1 = 0 by grind]
      have eq : base 255 = 1 := by unfold base encoded; simp; grind
      rw [eq]
      grind
    · have lo : 0 ≤ base v := by unfold base encoded; grind
      have hi : base v ≤ 1 := by unfold base encoded; grind
      obtain ⟨ok,l,h,width⟩ := bisect_spec (base v ^ 12) 0 1 iterations
        (by decide) (by decide) (by decide)
        (by rw [show (0 : Rat)^5 = 0 by grind]; exact Rat.pow_nonneg lo)
        (by rw [show (1 : Rat)^5 = 1 by grind]; exact power_unit _ lo hi 12)
      exact ⟨ok,by rw [width]; grind,l,h⟩

private theorem bisect_step (target lo hi : Rat) (ordered : lo ≤ hi) (n : Nat) :
    (bisect target lo hi n).low ≤ (bisect target lo hi (n+1)).low ∧
    (bisect target lo hi (n+1)).high ≤ (bisect target lo hi n).high := by
  induction n generalizing lo hi with
  | zero =>
    simp only [bisect]
    split <;> simp only <;> grind
  | succ n ih =>
    simp only [bisect]
    split
    · exact ih _ _ (by grind)
    · exact ih _ _ (by grind)

/-- Further bisections can only narrow a channel interval. -/
theorem channel_refines (v : UInt8) {m n : Nat} (le : m ≤ n) :
    (channel v m).low ≤ (channel v n).low ∧ (channel v n).high ≤ (channel v m).high := by
  induction le with
  | refl => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | @step n _ ih =>
    have step : (channel v n).low ≤ (channel v (n+1)).low ∧
        (channel v (n+1)).high ≤ (channel v n).high := by
      unfold channel
      split
      · exact ⟨Rat.le_refl,Rat.le_refl⟩
      split
      · exact ⟨Rat.le_refl,Rat.le_refl⟩
      exact bisect_step _ _ _ (by decide) _
    exact ⟨Rat.le_trans ih.1 step.1,Rat.le_trans step.2 ih.2⟩

private theorem bisect_add (target lo hi : Rat) (m n : Nat) :
    bisect target lo hi (m+n) =
      let b := bisect target lo hi m
      bisect target b.low b.high n := by
  induction m generalizing lo hi with
  | zero => simp [bisect]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [bisect]
    split <;> apply ih

-- The linear branch and pure white are exact at every precision.
private def resume (v : UInt8) (b : Bounds) (extra : Nat) : Bounds :=
  if extra == 0 || b.low == b.high then b
  else bisect (base v ^ 12) b.low b.high extra

private theorem bisect_exact (target : Rat) (b : Bounds) (same : b.low = b.high) (n : Nat) :
    bisect target b.low b.high n = b := by
  obtain ⟨lo,hi⟩ := b
  change lo = hi at same
  subst hi
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bisect,show (lo + lo) / 2 = lo by grind,ite_self,ih]

private theorem resume_eq (v : UInt8) (m n : Nat) :
    resume v (channel v m) n = channel v (m+n) := by
  by_cases zero : n = 0
  · simp [zero,resume]
  unfold resume channel
  split
  · simp
  split
  · simp
  rw [bisect_add]
  simp only [Bool.or_eq_true,beq_iff_eq,zero,false_or]
  split
  · exact (bisect_exact _ _ (by assumption) _).symm
  · rfl

-- Cache each byte on demand. The default precision reuses the six-step interval.
private structure Entry where
  coarse : Thunk Bounds
  full : Thunk Bounds

private def entry (v : UInt8) : Entry :=
  let b := Thunk.mk fun _ => channel v 6
  ⟨b,Thunk.mk fun _ => resume v b.get 18⟩

private def table : Array Entry := Array.ofFn fun i => entry (UInt8.ofFin i)

private def lookup (v : UInt8) : Entry :=
  table[v.toNat]'(by rw [table,Array.size_ofFn]; exact v.toNat_lt)

private theorem lookup_eq (v : UInt8) : lookup v = entry v := by
  exact (Array.getElem_ofFn (f := fun i => entry (UInt8.ofFin i)) (i := v.toNat)
    (by rw [Array.size_ofFn]; exact v.toNat_lt)).trans (congrArg entry (UInt8.ofFin_toFin v))

private def cached (v : UInt8) (n : Nat) : Bounds :=
  if n < 6 then channel v n
  else if n < 24 then resume v (lookup v).coarse.get (n-6)
  else resume v (lookup v).full.get (n-24)

@[csimp] private theorem channel_cached : @channel = cached := by
  funext v n
  unfold cached
  rw [lookup_eq]
  split
  · rfl
  split
  · change channel v n = resume v (channel v 6) (n-6)
    rw [resume_eq,Nat.add_sub_of_le (by omega)]
  · change channel v n = resume v (resume v (channel v 6) 18) (n-24)
    rw [resume_eq,resume_eq,show 6 + 18 + (n-24) = n by omega]

end Gamelib.SRGB
