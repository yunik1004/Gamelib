import Gamelib.Time.Cadence
import Gamelib.Interaction.Hold.Controller
import Gamelib.Logic.Bands.Fitting

/-! Fit hold and repeat timing to event counts from isolated presses. -/

namespace Gamelib.Hold

/-- Tune one timing parameter at a time. A disabled repeat stays disabled. -/
inductive Field where
  | delay | period
  deriving Repr, DecidableEq

namespace Field

def value (field : Field) (rule : Hold) : Nat :=
  match field with
  | .delay => rule.delay
  | .period => (rule.period.map Subtype.val).getD 1

def set (field : Field) (rule : Hold) (n : Nat) : Hold :=
  match field with
  | .delay => {rule with delay := max 1 n, positive := by omega}
  | .period => {rule with period := rule.period.map fun _ => ⟨max 1 n,by omega⟩}

theorem set_value (field : Field) (rule : Hold) :
    field.set rule (field.value rule) = rule := by
  obtain ⟨d,p,h⟩ := rule
  cases field <;> cases p <;> simp [set,value,Nat.max_eq_right h]
  rename_i period
  exact Subtype.ext (Nat.max_eq_right period.property)

/-- Largest positive setting that still reaches event index i.
Zero excludes all choices and none permits every positive choice. -/
private def last (field : Field) (rule : Hold) (duration i : Nat) : Option Nat :=
  if i ≠ 0 ∧ rule.period.isNone then some 0
  else match field with
    | .delay => some (duration - i * (rule.period.map Subtype.val).getD 0)
    | .period =>
      if i = 0 then (if rule.delay ≤ duration then none else some 0)
      else some ((duration - rule.delay) / i)

private theorem last_iff (field : Field) (rule : Hold) (t i n : Nat) (pos : 0 < n) :
    (field.last rule t i).all (n ≤ ·) ↔ i < (field.set rule n).count 0 t := by
  rw [lt_count]
  obtain ⟨d,p,h⟩ := rule
  cases i with
  | zero =>
    cases field <;> simp [last,deadline,set,Nat.max_eq_right pos]
    split <;> simp_all <;> omega
  | succ i =>
    cases p with
    | none => cases field <;> simp [last,set] <;> omega
    | some p =>
      cases field with
      | delay => simp [last,set,deadline,Nat.max_eq_right pos]; omega
      | period =>
        simp [last,set,deadline,Nat.max_eq_right pos,Nat.le_div_iff_mul_le (Nat.succ_pos i)]
        rw [Nat.mul_comm n]
        have : 0 < (i + 1) * n := Nat.mul_pos (Nat.succ_pos i) pos
        omega

end Field

/-- Count only hold and repeat events. Zero means a tap. -/
structure Trial (K Id : Type) where
  id : Id
  key : K
  duration : Nat
  minimum : Nat
  maximum : Option Nat := none
  deriving Repr, DecidableEq

namespace Trial

variable {K Id : Type} (trial : Trial K Id)

def matchesCount (n : Nat) : Prop :=
  trial.minimum ≤ n ∧ ∀ m ∈ trial.maximum, n ≤ m

def limit (field : Field) (rule : Hold) : Band Id :=
  let upper := match trial.minimum with
    | 0 => none
    | i+1 => (field.last rule trial.duration i).map (· + 1)
  match trial.maximum with
  | none => ⟨"",1,upper,trial.id⟩
  | some m =>
    match field.last rule trial.duration m with
    | none => ⟨"",1,some 1,trial.id⟩
    | some x => ⟨"",x+1,upper,trial.id⟩

theorem limit_iff (field : Field) (rule : Hold) (n : Nat) :
    (trial.limit field rule).accepts n ↔ 0 < n ∧
      trial.matchesCount ((field.set rule n).count 0 trial.duration) := by
  let last := field.last rule trial.duration
  let upper := match trial.minimum with
    | 0 => none
    | i+1 => (last i).map (· + 1)
  by_cases pos : 0 < n
  · have low : ¬ upper.any (· ≤ n) ↔
        trial.minimum ≤ (field.set rule n).count 0 trial.duration := by
      unfold upper
      cases h : trial.minimum with
      | zero => simp
      | succ i =>
        rw [Nat.succ_le_iff,← field.last_iff rule _ _ n pos]
        unfold last
        dsimp only
        cases field.last rule trial.duration i <;> simp <;> omega
    unfold matchesCount
    rw [← low]
    cases m : trial.maximum with
    | none => simp [limit,m,Band.accepts,upper,last,pos] <;> omega
    | some x =>
      have high := field.last_iff rule trial.duration x n pos
      cases e : field.last rule trial.duration x <;>
        simp [limit,m,Band.accepts,upper,last,e,pos] at high ⊢
      · omega
      · rw [and_comm]
        exact and_congr_right fun _ => by omega
  · cases m : trial.maximum with
    | none => simp [limit,m,Band.accepts,pos] <;> omega
    | some x => cases e : field.last rule trial.duration x <;>
        simp [limit,m,Band.accepts,e,pos] <;> omega

end Trial

variable {K Id : Type} [DecidableEq K] (config : K → Hold)

/-- Count hold and repeat signals in a complete, isolated press, including a signal
due on release. Compiled calls use the count formula without generating events. -/
def observed (key : K) (start duration : Nat) : Option Nat :=
  ((system config).replay
    [⟨start,.key ⟨key,true⟩⟩,⟨start+duration,.key ⟨key,false⟩⟩]).map fun out =>
      (out.signals.filter fun e => e.event.2 != .tap).length

theorem observed_eq (key : K) (start duration : Nat) :
    observed config key start duration = some ((config key).count 0 duration) := by
  unfold observed
  rw [release config key (Nat.le_add_right ..)]
  by_cases short : duration < (config key).delay
  · have zero := ((config key).count_eq_zero 0 duration).mpr (by omega)
    simp [short,zero]
  have all : (scheduled config key start start (start + duration)).filter
      (fun e => e.event.2 != .tap) = scheduled config key start start (start + duration) := by
    apply List.filter_eq_self.mpr
    intro e hit
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hit
    obtain ⟨i,_,_,_,rfl⟩ := (mem_between _).mp ha
    split <;> rfl
  have zero := ((config key).count_eq_zero start start).mpr (by
    have := (config key).positive
    omega)
  simp [short,all]
  simp [scheduled,between,zero]
  simp [count,Nat.add_sub_add_left]

-- Skip materializing one signal per repeat when only the count is requested.
private def observedFast {K : Type} [DecidableEq K] (config : K → Hold)
    (key : K) (_start duration : Nat) : Option Nat :=
  some ((config key).count 0 duration)

@[csimp] private theorem observed_fast : @observed = @observedFast := by
  funext K inst config key start duration
  exact observed_eq config key start duration

variable (field : Field) (trials : List (Trial K Id))

def constraints := trials.map fun t => (t.key,t.limit field (config t.key))

/-- Pick the nearest valid delay or repeat period independently for each key. -/
def tune : Except (K × Band Id × Band Id) (K → Hold) :=
  (Band.fit (constraints config field trials) (fun k => field.value (config k))).map
    fun values k => field.set (config k) (values k)

theorem tune_spec :
    match tune config field trials with
    | .error (k,a,b) => (k,a) ∈ constraints config field trials ∧
        (k,b) ∈ constraints config field trials ∧ ∀ n, ¬ (a.accepts n ∧ b.accepts n)
    | .ok out =>
        (∀ t ∈ trials, ∀ start,
          ∃ n, observed out t.key start t.duration = some n ∧ t.matchesCount n) ∧
        ∀ k, ∃ n, out k = field.set (config k) n ∧
          ∀ m, (∀ b, (k,b) ∈ constraints config field trials → b.accepts m) → m ≠ n →
            let target := field.value (config k)
            (n - target) + (target - n) < (m - target) + (target - m) := by
  have spec := Band.fit_spec (constraints config field trials) (fun k => field.value (config k))
  unfold tune
  cases h : Band.fit (constraints config field trials) (fun k => field.value (config k)) <;>
    rw [h] at spec
  · exact spec
  next values =>
    refine ⟨?_,fun k => ⟨values k,rfl,spec.2 k⟩⟩
    intro t ht start
    have mem : (t.key,t.limit field (config t.key)) ∈ constraints config field trials :=
      List.mem_map_of_mem ht
    exact ⟨_,observed_eq ..,((t.limit_iff ..).mp (spec.1 _ _ mem)).2⟩

/-- Fit one repeating rule shared by every key in the trial list. -/
def schedule : Cadence.Schedule Id where
  after := trials.filterMap fun t =>
    t.maximum.map fun m => ⟨t.id,m,t.duration⟩
  byTick := trials.filterMap fun t =>
    match t.minimum with
    | 0 => none
    | i+1 => some ⟨t.id,i,t.duration⟩

/-- Construct a repeating hold, clamping both timings to at least one tick. -/
def repeating (d p : Nat) : Hold :=
  {delay := max 1 d,period := some ⟨max 1 p,by omega⟩,positive := by omega}

private theorem reached {d p : Nat} (hd : 0 < d) (hp : 0 < p) (i t : Nat) :
    i < (repeating d p).count 0 t ↔ d + i * p ≤ t := by
  simp [lt_count,deadline,repeating,Nat.max_eq_right hd,Nat.max_eq_right hp]

omit [DecidableEq K] in
theorem schedule_iff {d p : Nat} (hd : 0 < d) (hp : 0 < p) :
    (schedule trials).Fits d p ↔
      ∀ t ∈ trials, t.matchesCount ((repeating d p).count 0 t.duration) := by
  simp only [Cadence.Schedule.Fits,schedule,hd,hp,true_and,List.forall_mem_filterMap]
  constructor
  · rintro ⟨lower,upper⟩ t ht
    constructor
    · cases h : t.minimum with
      | zero => exact Nat.zero_le _
      | succ i =>
        exact (reached hd hp i _).mpr
          (upper t ht ⟨t.id,i,t.duration⟩ (by simp [h]))
    · intro m hm
      apply Nat.le_of_not_gt
      change ¬ m < (repeating d p).count 0 t.duration
      rw [reached hd hp]
      exact Nat.not_le_of_gt (lower t ht ⟨t.id,m,t.duration⟩ (by
        rw [Option.mem_def.mp hm]; rfl))
  · intro ok
    constructor
    · intro t ht b hit
      obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact Nat.lt_of_not_ge fun h => Nat.not_lt_of_ge ((ok t ht).2 m hm)
        ((reached hd hp m _).mpr h)
    · intro t ht b hit
      cases h : t.minimum with
      | zero => simp [h] at hit
      | succ i =>
        simp [h] at hit
        subst b
        have lo := (ok t ht).1
        rw [h] at lo
        exact (reached hd hp i _).mp lo

/-- Jointly fit a shared delay and period. The period takes priority.
The returned rule always repeats. -/
def tuneRepeating (delay period : Nat) : Option Hold :=
  ((schedule trials).fit delay period).map fun (d,p) => repeating d p

theorem tuneRepeating_spec (delay period : Nat) :
    match tuneRepeating trials delay period with
    | none => ∀ d p, ¬ (schedule trials).Fits d p
    | some rule => rule.period.isSome ∧ ∀ t ∈ trials, ∀ start,
        ∃ n, observed (fun _ => rule) t.key start t.duration = some n ∧ t.matchesCount n := by
  have spec := (schedule trials).fit_spec delay period
  unfold tuneRepeating
  cases h : (schedule trials).fit delay period <;> rw [h] at spec
  · exact spec
  next pair =>
    obtain ⟨d,p⟩ := pair
    have ok : (schedule trials).Fits d p := spec.1
    refine ⟨rfl,?_⟩
    intro t ht start
    exact ⟨_,observed_eq ..,(schedule_iff trials ok.1 ok.2.1).mp ok t ht⟩

end Gamelib.Hold
