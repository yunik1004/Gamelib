import Gamelib.Time.VoiceStealing.Playback

/-! Enforce a shared voice pool limit and a separate limit for each group. -/

namespace Gamelib.VoicePool

/-- Classify each task into one group. All groups share the pool's scoring policy. -/
structure Grouped (T G : Type) where
  pool : Stealing T
  group : T → G
  limit : G → Nat

namespace Grouped
variable {T G : Type} (p : Grouped T G)

/-- Change the shared capacity while keeping group limits and scoring fixed. -/
def withCapacity (k : Nat) : Grouped T G :=
  {p with pool := {p.pool with limit := k}}

@[simp] theorem withCapacity_limit : p.withCapacity p.pool.limit = p := rfl

variable [DecidableEq G]

/-- Count active voices whose tasks belong to this group. -/
def count (active : List (Voice T)) (g : G) : Nat :=
  active.countP fun v => p.group v.task == g

/-- Both the shared pool and each group stay within capacity. -/
def Valid (active : List (Voice T)) : Prop :=
  active.length ≤ p.pool.limit ∧ ∀ g, p.count active g ≤ p.limit g

@[simp] theorem valid_nil : p.Valid [] := by simp [Valid,count]

theorem valid_filter {active : List (Voice T)} (ok : p.Valid active) (f : Voice T → Bool) :
    p.Valid (active.filter f) :=
  ⟨Nat.le_trans List.filter_sublist.length_le ok.1,
    fun g => Nat.le_trans List.filter_sublist.countP_le (ok.2 g)⟩

private def localPool (size : Nat) : Stealing T where
  limit := size
  score v w := if p.group w.task = p.group v.task then p.pool.score v w else none

/-- A full group can replace only its own voices, even with room in the pool.
Otherwise use the shared policy. In either case, protected voices stay active. -/
def admit (active : List (Voice T)) (incoming : Voice T) :=
  let g := p.group incoming.task
  if p.count active g < p.limit g then p.pool.admit active incoming
  else (p.localPool active.length).admit active incoming

/-- While both pools have space, the group limit decides admission in both. -/
theorem admit_withCapacity_eq (k l : Nat) (active : List (Voice T)) (v : Voice T)
    (hk : active.length < k) (hl : active.length < l) :
    (p.withCapacity k).admit active v = (p.withCapacity l).admit active v := by
  have eq : (p.withCapacity k).pool.admit active v = (p.withCapacity l).pool.admit active v := by
    simp [Stealing.admit,withCapacity,hk,hl]
  simp only [admit,eq]
  rfl

theorem admit_perm (active : List (Voice T)) (v : Voice T) :
    ((p.admit active v).1 ++ (p.admit active v).2.toList).Perm (v :: active) := by
  simp only [admit]
  split <;> exact Stealing.admit_perm _ active v

variable {active : List (Voice T)} {incoming v : Voice T}

/-- A protected incumbent survives both shared and group capacity checks. -/
theorem keep_protected (mem : v ∈ active) (safe : p.pool.score incoming v = none) :
    v ∈ (p.admit active incoming).1 := by
  simp only [admit]
  split
  · exact p.pool.keep_protected mem safe
  · exact (p.localPool active.length).keep_protected mem (by simp [localPool,safe])

/-- A full group cannot displace an incumbent in another group. -/
theorem keep_other_of_full (mem : v ∈ active)
    (full : p.limit (p.group incoming.task) ≤ p.count active (p.group incoming.task))
    (other : p.group v.task ≠ p.group incoming.task) :
    v ∈ (p.admit active incoming).1 := by
  simp only [admit,ite_eq_right (Nat.not_lt.mpr full)]
  exact (p.localPool active.length).keep_protected mem (by simp [localPool,other])

/-- At the group limit, the lost voice is either a member of the same group
or the incoming voice itself if no incumbent in that group can yield. -/
theorem loss_of_full (full : p.limit (p.group v.task) ≤ p.count active (p.group v.task)) :
    ∃ w, (p.admit active v).2 = some w ∧ p.group w.task = p.group v.task := by
  simp only [admit,ite_eq_right (Nat.not_lt.mpr full)]
  let q := p.localPool active.length
  cases hit : q.victim v active with
  | none =>
    rw [q.reject active v (Nat.le_refl _) ((q.victim_none v active).mp hit)]
    exact ⟨v,rfl,rfl⟩
  | some w =>
    obtain ⟨n,_,_,score,_⟩ := q.victim_spec hit
    obtain ⟨_,_,_,out,_⟩ := q.replace_oldest (Nat.le_refl _) hit
    refine ⟨w,by rw [out],?_⟩
    simp [q,localPool] at score
    exact score.1

theorem admit_valid {active : List (Voice T)} (ok : p.Valid active) (incoming : Voice T) :
    p.Valid (p.admit active incoming).1 := by
  constructor
  · simp only [admit]
    split
    · exact p.pool.admit_bound ok.1 incoming
    · exact Nat.le_trans ((p.localPool active.length).admit_bound (Nat.le_refl _) incoming) ok.1
  · intro g
    have balance := (p.admit_perm active incoming).countP_eq (fun v => p.group v.task == g)
    rw [List.countP_append,List.countP_cons] at balance
    have bound := ok.2 g
    unfold count at bound ⊢
    by_cases same : p.group incoming.task = g
    · subst g
      simp only [beq_self_eq_true,ite_true] at balance
      by_cases room : p.count active (p.group incoming.task) < p.limit (p.group incoming.task)
      · unfold count at room
        omega
      · obtain ⟨w,loss,eq⟩ := p.loss_of_full (Nat.le_of_not_lt room)
        simp [loss,eq] at balance
        omega
    · simp [same] at balance
      omega

end Grouped
end Gamelib.VoicePool
