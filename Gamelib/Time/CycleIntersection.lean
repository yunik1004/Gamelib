import Gamelib.Time.Schedule.Cycle

namespace Gamelib.Cycle

/-- A cycle begins at its first tick and never fires before it. -/
def Occurs (c : Cycle) (t : Nat) :=
  c.first ≤ t ∧ (c.period : Int) ∣ (t : Int) - c.first

instance instDecidableOccurs (c : Cycle) (t : Nat) : Decidable (c.Occurs t) := by
  unfold Occurs
  infer_instance

theorem occurs_iff (c : Cycle) (t : Nat) :
    c.Occurs t ↔ ∃ i, t = c.due i := by
  constructor
  · rintro ⟨le,h⟩
    rw [← Int.natCast_sub le,Int.natCast_dvd_natCast] at h
    obtain ⟨i,hi⟩ := h
    exact ⟨i,by unfold due; rw [Nat.mul_comm i]; omega⟩
  · rintro ⟨i,rfl⟩
    unfold Occurs due
    exact ⟨by omega,⟨i,by grind⟩⟩

private def bezout (a b : Nat) : Int × Int :=
  if _h : a = 0 then (0,1)
  else
    let (x,y) := bezout (b % a) a
    (y - (b / a : Nat) * x,x)
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

private theorem bezout_spec (a b : Nat) :
    (a : Int) * (bezout a b).1 + (b : Int) * (bezout a b).2 = (a.gcd b : Int) := by
  rw [bezout]
  split
  · subst a
    simp
  next h =>
    have ih := bezout_spec (b % a) a
    have eq : ((b % a : Nat) : Int) + a * ((b / a : Nat) : Int) = b := by
      exact_mod_cast Nat.mod_add_div b a
    rw [Nat.gcd_rec]
    dsimp only
    grind
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

variable (a b : Cycle)

private def joined : Cycle :=
  let g := a.period.gcd b.period
  let p := a.period.lcm b.period
  let start := max a.first b.first
  let offset := ((b.first : Int) - a.first) / g
  let x := (a.first : Int) + a.period * ((bezout a.period b.period).1 * offset)
  ⟨start + ((x - start) % p).toNat,p,Nat.lcm_pos a.positive b.positive⟩

private theorem joined_spec
    (ok : (a.period.gcd b.period : Int) ∣ (b.first : Int) - a.first) :
    a.Occurs (joined a b).first ∧ b.Occurs (joined a b).first ∧
      (joined a b).first < max a.first b.first + a.period.lcm b.period := by
  let g := a.period.gcd b.period
  let p := a.period.lcm b.period
  let start := max a.first b.first
  let q := ((b.first : Int) - a.first) / g
  let u := (bezout a.period b.period).1
  let v := (bezout a.period b.period).2
  let x := (a.first : Int) + a.period * (u * q)
  let r := (x - start) % (p : Int)
  have pos : 0 < p := Nat.lcm_pos a.positive b.positive
  have lo : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hi : r < (p : Int) := Int.emod_lt_of_pos _ (by omega)
  have link : (p : Int) ∣ ((joined a b).first : Int) - x := by
    refine ⟨-((x-start)/p),?_⟩
    change ((start + r.toNat : Nat) : Int) - x = _
    rw [Int.natCast_add,Int.toNat_of_nonneg lo]
    unfold r
    rw [Int.emod_def]
    grind
  have ua : (a.period : Int) ∣ x - a.first := ⟨u*q,by unfold x; omega⟩
  have vb : (b.period : Int) ∣ x - b.first := by
    have lin : (a.period : Int)*u + b.period*v = g := bezout_spec ..
    have mul : (g : Int)*q = (b.first : Int) - a.first := Int.mul_ediv_cancel' ok
    refine ⟨-(v*q),?_⟩
    unfold x
    grind
  have base : (joined a b).first = start + r.toNat := rfl
  have left := Int.dvd_add (Int.dvd_trans
    (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left a.period b.period)) link) ua
  have right := Int.dvd_add (Int.dvd_trans
    (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right a.period b.period)) link) vb
  have cancel (y z : Int) : y - x + (x - z) = y - z := by omega
  rw [cancel] at left right
  exact ⟨⟨by unfold start at base; omega,left⟩,⟨by unfold start at base; omega,right⟩,
    by change _ < start + p; omega⟩

private theorem difference (c : Cycle) {t u : Nat} (ht : c.Occurs t) (hu : c.Occurs u)
    (le : u ≤ t) : c.period ∣ t-u := by
  rw [← Int.ofNat_dvd,Int.natCast_sub le]
  have h := Int.dvd_sub ht.2 hu.2
  rwa [show (t : Int) - c.first - (u - c.first) = t-u by omega] at h

private theorem advance (c : Cycle) {t u : Nat} (ht : c.Occurs t) (le : t ≤ u)
    (dvd : c.period ∣ u-t) : c.Occurs u := by
  have h := Int.ofNat_dvd.mpr dvd
  rw [Int.natCast_sub le] at h
  exact ⟨Nat.le_trans ht.1 le,by
    simpa only [show (u : Int) - t + (t - c.first) = u - c.first by omega] using
      Int.dvd_add h ht.2⟩

/-- All ticks shared by two cycles, starting at their earliest coincidence.
The resulting period is the least common multiple. -/
def intersect : Option Cycle :=
  if (a.period.gcd b.period : Int) ∣ (b.first : Int) - a.first then some (joined a b) else none

theorem intersect_spec (t : Nat) :
    (∃ c ∈ a.intersect b, c.Occurs t) ↔ a.Occurs t ∧ b.Occurs t := by
  unfold intersect
  split
  next ok =>
    obtain ⟨left,right,limit⟩ := joined_spec a b ok
    let c := joined a b
    have period : c.period = a.period.lcm b.period := rfl
    simp
    constructor
    · intro hit
      have dvd := c.difference hit (u := c.first) ⟨Nat.le_refl _,by simp⟩ hit.1
      rw [period] at dvd
      exact ⟨a.advance left hit.1 (Nat.dvd_trans (Nat.dvd_lcm_left ..) dvd),
        b.advance right hit.1 (Nat.dvd_trans (Nat.dvd_lcm_right ..) dvd)⟩
    · rintro ⟨ha,hb⟩
      have le : c.first ≤ t := by
        apply Nat.le_of_not_gt
        intro bad
        have dvd := Nat.lcm_dvd (a.difference left ha (Nat.le_of_lt bad))
          (b.difference right hb (Nat.le_of_lt bad))
        have bound := Nat.le_of_dvd (Nat.sub_pos_of_lt bad) dvd
        have := ha.1
        have := hb.1
        change c.first < _ at limit
        omega
      exact c.advance (t := c.first) ⟨Nat.le_refl _,by simp⟩ le
        (Nat.lcm_dvd (a.difference ha left le) (b.difference hb right le))
  next no =>
    simp
    intro ha hb
    apply no
    have x := Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left a.period b.period)) ha.2
    have y := Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right a.period b.period)) hb.2
    have h := Int.dvd_sub x y
    rwa [show (t : Int) - a.first - (t - b.first) = b.first - a.first by omega] at h

/-- With no constraints, every tick qualifies, starting at zero. -/
def common : List Cycle → Option Cycle
  | [] => some ⟨0,1,by decide⟩
  | c :: cs => (common cs).bind c.intersect

-- Process the suffix first, stopping at the first incompatible intersection.
private def commonTR (cs : List Cycle) : Option Cycle :=
  cs.reverse.foldlM (fun acc c => c.intersect acc) ⟨0,1,by decide⟩

@[csimp] private theorem common_eq : common = commonTR := by
  funext cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [common, ih]
    simp [commonTR, List.foldlM_append]

theorem common_spec (cs : List Cycle) (t : Nat) :
    (∃ c ∈ common cs, c.Occurs t) ↔ ∀ c ∈ cs, c.Occurs t := by
  induction cs with
  | nil => simp [common,Occurs]
  | cons c cs ih =>
    rw [common,List.forall_mem_cons,← ih]
    cases h : common cs with
    | none => simp
    | some d => rw [Option.bind_some,intersect_spec]; simp

end Gamelib.Cycle
