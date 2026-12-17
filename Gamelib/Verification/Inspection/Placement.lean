import Gamelib.Core.Slider
import Gamelib.Verification.Inspection.Markers

/-! Place a target marker on its own tick grid within a signed lag interval. -/

namespace Gamelib.MarkerFacts

variable {E F : Type} [DecidableEq E] (source : E) (allowed : Interval Rat)
    (a : MarkerFacts E) (b : MarkerFacts F)

-- The value at position n is the lag relative to the source, in time units.
private def offsets (b : MarkerFacts F) (t : Rat) : Slider :=
  ⟨b.grid.origin - t, b.grid.rate⁻¹, b.duration - 1, Rat.inv_pos.mpr b.grid.positive⟩

private theorem offsets_value (t : Rat) {n : Nat} (valid : n < b.duration) :
    (offsets b t).value n = b.grid.timeAt n - t := by
  simp only [Slider.value,offsets,Nat.min_eq_left (show n ≤ b.duration - 1 by omega),
    TickGrid.timeAt,Rat.div_def]
  grind

/-- Return the inclusive range of feasible target ticks without scanning the clip.
An error identifies a bad source marker. A valid source gives `.ok none` when
no tick fits. Only the target grid and duration matter, so a target marker
can be placed before it exists. -/
def targetTicks : Except Issue (Option (Interval Nat)) :=
  match a.time source with
  | .error issue => .error issue
  | .ok t => .ok (if b.duration = 0 then none else (offsets b t).positions allowed)

/-- A candidate must lie inside the target clip and satisfy both lag bounds. -/
def Feasible (n : Nat) : Prop :=
  ∃ t, a.time source = .ok t ∧ n < b.duration ∧ allowed.contains (b.grid.timeAt n - t)

/-- The measured lag passes exactly when the selected target occurs once,
at a feasible tick. The placement calculation itself ignores existing markers. -/
theorem lagWithin_iff_feasible [DecidableEq F] (message : String) (target : F) :
    (lagWithin message source target allowed).test (a,b) = true ↔
      ∃ j, b.ticks target = [j] ∧ Feasible source allowed a b j := by
  rw [lagWithin_iff]
  constructor
  · rintro ⟨i,j,hi,hj,bi,bj,ok⟩
    exact ⟨j,hj,_,(time_eq_ok_iff ..).mpr ⟨i,hi,bi,rfl⟩,bj,ok⟩
  · rintro ⟨j,hj,t,hit,bj,ok⟩
    obtain ⟨i,hi,bi,rfl⟩ := (time_eq_ok_iff ..).mp hit
    exact ⟨i,j,hi,hj,bi,bj,ok⟩

/-- The returned range contains every feasible tick and no others. -/
theorem targetTicks_spec :
    match targetTicks source allowed a b with
    | .error issue => a.time source = .error issue
    | .ok none => (a.time source).toOption.isSome ∧ ∀ n, ¬ Feasible source allowed a b n
    | .ok (some range) => ∀ n, range.contains n ↔ Feasible source allowed a b n := by
  unfold targetTicks
  cases h : a.time source with
  | error => rfl
  | ok t =>
    by_cases empty : b.duration = 0
    · simp [empty,Feasible,h,Except.toOption]
    simp only [ite_eq_right empty]
    have spec := (offsets b t).positions_spec allowed
    cases hp : (offsets b t).positions allowed with
    | none =>
      rw [hp] at spec
      refine ⟨rfl,?_⟩
      rintro n ⟨u,hu,valid,ok⟩
      rw [h] at hu
      cases hu
      exact spec n (by simp only [offsets]; omega) (by rwa [offsets_value b t valid])
    | some range =>
      rw [hp] at spec
      intro n
      rw [spec]
      simp only [Feasible,h,Except.ok.injEq,exists_eq_left']
      by_cases valid : n < b.duration
      · rw [offsets_value b t valid]
        simp only [offsets]
        exact and_congr_left fun _ => by omega
      · simp only [offsets]
        have : ¬n ≤ b.duration - 1 := by omega
        simp [valid,this]

private def nearest (requested : Nat) (r : Interval Nat) : Nat :=
  max r.first (min requested r.last)

private theorem nearest_spec {P : Nat → Prop} (r : Interval Nat) (requested : Nat)
    (spec : ∀ n, r.contains n ↔ P n) :
    let distance := fun n => requested - n + (n - requested)
    let n := nearest requested r
    P n ∧ ∀ m, P m → m ≠ n → distance n < distance m := by
  have := r.ordered
  unfold nearest
  refine ⟨(spec _).mp (by unfold Interval.contains; omega),?_⟩
  intro m feasible ne
  have hm := (spec m).mpr feasible
  unfold Interval.contains at hm
  dsimp only
  omega

/-- Keep a requested tick if it fits. Otherwise suggest the nearest permitted
tick, even when the request itself is outside the clip. -/
def closestTick (requested : Nat) : Except Issue (Option Nat) :=
  match targetTicks source allowed a b with
  | .error issue => .error issue
  | .ok range => .ok (range.map (nearest requested))

/-- A suggestion minimizes the number of target ticks moved, strictly beating
every other feasible tick. -/
theorem closestTick_spec (requested : Nat) :
    let distance := fun n => requested - n + (n - requested)
    match closestTick source allowed a b requested with
    | .error issue => a.time source = .error issue
    | .ok none => (a.time source).toOption.isSome ∧ ∀ n, ¬ Feasible source allowed a b n
    | .ok (some n) => Feasible source allowed a b n ∧
        ∀ m, Feasible source allowed a b m → m ≠ n → distance n < distance m := by
  have spec := targetTicks_spec source allowed a b
  unfold closestTick
  cases h : targetTicks source allowed a b with
  | error => rw [h] at spec; exact spec
  | ok range =>
    cases range with
    | none => rw [h] at spec; exact spec
    | some r =>
      rw [h] at spec
      exact nearest_spec r requested spec

/-- A source time and its permitted target lag. Resolving each source separately
allows one list to combine recordings with different event types and grids. -/
structure LagConstraint where
  time : Except Issue Rat
  allowed : Interval Rat

/-- Retain lookup failures so the joint query can identify their list position. -/
def constraintFor : LagConstraint := ⟨a.time source, allowed⟩

/-- A target time satisfies a resolved source's inclusive lag bounds. -/
def LagConstraint.accepts (c : LagConstraint) (t : Rat) : Prop :=
  ∃ s, c.time = .ok s ∧ c.allowed.contains (t - s)

@[simp] theorem constraintFor_feasible (n : Nat) :
    (n < b.duration ∧ (constraintFor source allowed a).accepts (b.grid.timeAt n)) ↔
      Feasible source allowed a b n := by
  simp only [constraintFor,LagConstraint.accepts,Feasible]
  grind

private def clipTicks (duration : Nat) : Option (Interval Nat) :=
  if duration = 0 then none else some ⟨0,duration - 1,Nat.zero_le _⟩

private def narrow (r : Option (Interval Nat)) (s : Rat) (window : Interval Rat)
    (b : MarkerFacts F) : Option (Interval Nat) := do
  let x ← r
  let y ← (offsets b s).positions window
  if h : max x.first y.first ≤ min x.last y.last then
    some ⟨_,_,h⟩
  else none

private def scan (b : MarkerFacts F) (i : Nat) (r : Option (Interval Nat)) :
    List LagConstraint → Except (Nat × Issue) (Option (Interval Nat))
  | [] => .ok r
  | c :: cs =>
    match c.time with
    | .error e => .error (i,e)
    | .ok t => scan b (i+1) (narrow r t c.allowed b) cs

variable (cs : List LagConstraint)

/-- Intersect all lag constraints on the target grid in one pass. An empty list
permits the whole clip. The first source error takes precedence over an empty
intersection and includes the zero-based constraint index. -/
def commonTicks (cs : List LagConstraint) (b : MarkerFacts F) :=
  scan b 0 (clipTicks b.duration) cs

/-- Return the nearest jointly permitted tick, if any. -/
def closestCommonTick (cs : List LagConstraint) (b : MarkerFacts F) (requested : Nat) :
    Except (Nat × Issue) (Option Nat) :=
  match commonTicks cs b with
  | .error issue => .error issue
  | .ok range => .ok (range.map (nearest requested))


private def covers (r : Option (Interval Nat)) (n : Nat) : Prop :=
  match r with
  | none => False
  | some x => x.contains n

private theorem narrow_spec (r : Option (Interval Nat)) (s : Rat) (window : Interval Rat)
    (n : Nat) (valid : n < b.duration) :
    covers (narrow r s window b) n ↔ covers r n ∧ window.contains (b.grid.timeAt n - s) := by
  cases r with
  | none => simp [covers,narrow]
  | some x =>
    have spec := (offsets b s).positions_spec window
    have le : n ≤ (offsets b s).steps := by simp only [offsets]; omega
    cases hp : (offsets b s).positions window with
    | none =>
      rw [hp] at spec
      have h := spec n le
      rw [offsets_value b s valid] at h
      simp [covers,narrow,hp,h]
    | some y =>
      rw [hp] at spec
      have h := spec n
      rw [offsets_value b s valid, and_iff_right le] at h
      rw [← h]
      simp [narrow,hp,covers,Interval.contains]
      by_cases hxy : max x.first y.first ≤ min x.last y.last <;> simp [hxy] <;> omega

/-- All source lookups succeeded. This does not require a common target tick. -/
def Resolved (cs : List LagConstraint) : Prop :=
  ∀ c ∈ cs, c.time.toOption.isSome = true

/-- The first unresolved source follows a prefix of valid lookups. -/
def FirstIssue (cs : List LagConstraint) (index : Nat) (e : Issue) : Prop :=
  ∃ pre c post, cs = pre ++ c :: post ∧ pre.length = index ∧ Resolved pre ∧ c.time = .error e

private theorem scan_spec (i : Nat) (r : Option (Interval Nat))
    (bound : ∀ n, covers r n → n < b.duration) :
    match scan b i r cs with
    | .error (j,e) => ∃ k, j = i + k ∧ FirstIssue cs k e
    | .ok out => Resolved cs ∧ ∀ n, covers out n ↔
        covers r n ∧ ∀ c ∈ cs, c.accepts (b.grid.timeAt n) := by
  induction cs generalizing i r with
  | nil => simp [scan,Resolved]
  | cons c cs ih =>
    cases ht : c.time with
    | error e =>
      simp only [scan,ht]
      exact ⟨0,rfl,[],c,cs,rfl,rfl,by simp [Resolved],ht⟩
    | ok s =>
      simp only [scan,ht]
      have step (n : Nat) : covers (narrow r s c.allowed b) n ↔
          covers r n ∧ c.accepts (b.grid.timeAt n) := by
        by_cases hn : n < b.duration
        · simp [narrow_spec b r s c.allowed n hn,LagConstraint.accepts,ht]
        have no : ¬covers r n := fun h => hn (bound n h)
        cases r with
        | none => simp [narrow,covers]
        | some x =>
          cases hp : (offsets b s).positions c.allowed with
          | none => simp [narrow,hp,covers] at no ⊢; exact fun h => absurd h no
          | some y =>
            by_cases hxy : max x.first y.first ≤ min x.last y.last <;>
              simp [narrow,hp,hxy,covers,Interval.contains] at no ⊢ <;> omega
      specialize ih (i+1) (narrow r s c.allowed b) (fun n hn => bound n ((step n).mp hn).1)
      cases h : scan b (i+1) (narrow r s c.allowed b) cs with
      | error err =>
        obtain ⟨j,e⟩ := err
        rw [h] at ih
        obtain ⟨k,hj,pre,d,post,eq,len,good,bad⟩ := ih
        exact ⟨k+1,by omega,c::pre,d,post,by simp [eq],by simp [len],
          by simp [Resolved,ht,Except.toOption] at good ⊢; exact good,bad⟩
      | ok out =>
        rw [h] at ih
        exact ⟨by simpa [Resolved,ht,Except.toOption] using ih.1,
          fun n => by rw [ih.2,step]; simp [and_assoc]⟩

/-- The target tick lies in the clip and satisfies every source. -/
def JointlyFeasible (cs : List LagConstraint) (b : MarkerFacts F) (n : Nat) : Prop :=
  n < b.duration ∧ ∀ c ∈ cs, c.accepts (b.grid.timeAt n)

/-- The scan reports the first source error or exactly the jointly feasible ticks. -/
theorem commonTicks_spec (cs : List LagConstraint) (b : MarkerFacts F) :
    match commonTicks cs b with
    | .error (i,e) => FirstIssue cs i e
    | .ok none => Resolved cs ∧ ∀ n, ¬ JointlyFeasible cs b n
    | .ok (some r) => Resolved cs ∧ ∀ n, r.contains n ↔ JointlyFeasible cs b n := by
  have clip (n : Nat) : covers (clipTicks b.duration) n ↔ n < b.duration := by
    unfold clipTicks
    split <;> simp [covers,Interval.contains] <;> omega
  have spec := scan_spec b cs 0 (clipTicks b.duration) (fun n => (clip n).mp)
  unfold commonTicks
  cases h : scan b 0 (clipTicks b.duration) cs with
  | error err =>
    obtain ⟨i,e⟩ := err
    rw [h] at spec
    simpa using spec
  | ok out =>
    rw [h] at spec
    cases out <;> simp only [clip] at spec <;> simpa [covers,JointlyFeasible] using spec

/-- The suggested tick strictly minimizes displacement among all joint solutions. -/
theorem closestCommonTick_spec (cs : List LagConstraint) (b : MarkerFacts F) (requested : Nat) :
    let distance := fun n => requested - n + (n - requested)
    match closestCommonTick cs b requested with
    | .error (i,e) => FirstIssue cs i e
    | .ok none => Resolved cs ∧ ∀ n, ¬ JointlyFeasible cs b n
    | .ok (some n) => Resolved cs ∧ JointlyFeasible cs b n ∧
        ∀ m, JointlyFeasible cs b m → m ≠ n → distance n < distance m := by
  have spec := commonTicks_spec cs b
  unfold closestCommonTick
  cases h : commonTicks cs b with
  | error err => cases err; rw [h] at spec; exact spec
  | ok out =>
    cases out with
    | none => rw [h] at spec; exact spec
    | some r =>
      rw [h] at spec
      exact ⟨spec.1,nearest_spec r requested spec.2⟩

end Gamelib.MarkerFacts
