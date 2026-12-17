import Gamelib.Interaction.DoubleTapTracks.Isolation

/-! Fit per-key release intervals and report incompatible trials or invalid recordings. -/

namespace Gamelib.DoubleTap

namespace KeyTrack
variable {K Id : Type}
variable [DecidableEq K] (config : K → Hold) (gap : K → Option Nat)
variable (tracks : List (KeyTrack K Id))

open KeyTrack.Internal (gather)

inductive FitIssue (K Id : Type) where
  | conflict (a b : Trial K Id)
  | recording (issue : Issue K Id)
  /-- Unreachable for fitted gaps by `fit_ne_mismatch`. -/
  | mismatch (key : K) (diff : TraceDiff (Output K))
  deriving Repr, DecidableEq

variable (extra : List (Trial K Id))

/-- Fit release intervals and additional deadlines. Compiled code checks
the recordings without replaying them, using the equivalence proved below. -/
def fit : Except (FitIssue K Id) (K → Option Nat) :=
  match tune gap (trials tracks ++ extra) with
  | .error (a,b) => .error (.conflict a b)
  | .ok next =>
    match audit config next tracks with
    | .error issue => .error (.recording issue)
    | .ok (some (k,d)) => .error (.mismatch k d)
    | .ok none => .ok next

/-- The fitted latency is closest to the old one among all settings satisfying
the release and deadline constraints for this key. -/
def Closest (next : K → Option Nat) : Prop :=
  let requirements := trials tracks ++ extra
  (∀ t ∈ requirements, t.want.fits (next t.key)) ∧
  ∀ k g, (∀ t ∈ requirements, t.key = k → t.want.fits g) → g ≠ next k →
    distance (next k) (gap k) < distance g (gap k)

/-- Each isolated recording produces the same events as its key in the
combined replay, including times. The combined replay uses distinct keys. -/
def Reproduces (next : K → Option Nat) : Prop :=
  (tracks.map KeyTrack.key).Nodup ∧
  ∃ raw out, combine config next tracks = .ok raw ∧
    (system config next).replay raw = some out ∧
    ∀ t ∈ tracks, ∃ xs,
      Group.recording config next t.key t.durations t.groups t.start = .ok xs ∧
      let expected := Group.forecast t.key (latency (next t.key)) t.start t.groups
      fromIdle config next t.start xs = some expected ∧
        expected.signals = out.signals.filter fun e => e.event.1 == t.key

theorem fit_iff (next : K → Option Nat) :
    fit config gap tracks extra = .ok next ↔
      Closest gap tracks extra next ∧ Reproduces config tracks next := by
  let requirements := trials tracks ++ extra
  have spec := tune_spec gap requirements
  unfold fit
  cases eq : tune gap (trials tracks ++ extra) with
  | error err =>
    obtain ⟨a,b⟩ := err
    rw [show tune gap requirements = .error (a,b) from eq] at spec
    obtain ⟨ha,hb,same,bad⟩ := spec
    constructor
    · intro h; cases h
    · rintro ⟨⟨valid,_⟩,_⟩
      have left := valid a ha
      rw [same] at left
      exact (bad _ ⟨left,valid b hb⟩).elim
  | ok found =>
    rw [show tune gap requirements = .ok found from eq] at spec
    have good : Closest gap tracks extra found := spec
    constructor
    · intro ok
      dsimp only at ok
      cases check : audit config found tracks with
      | error => rw [check] at ok; cases ok
      | ok d =>
        cases d with
        | some pair => cases pair; rw [check] at ok; cases ok
        | none =>
          rw [check] at ok
          cases ok
          obtain ⟨out,playOk,same⟩ := (audit_iff config next tracks).mp check
          obtain ⟨raw,merged,run⟩ := (play_spec config next tracks).mp playOk
          obtain ⟨nd,parts⟩ := (combine_iff config next tracks).mp ⟨raw,merged⟩
          refine ⟨good,nd,raw,out,merged,run,?_⟩
          intro t ht
          obtain ⟨xs,rec⟩ := parts t ht
          refine ⟨xs,rec,?_,same t ht⟩
          apply (Group.recording_iff config next t.key t.durations t.groups t.start rec).mp
          exact fun r hr => good.1 r (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,ht,hr⟩))
    · rintro ⟨optimal,_,raw,out,merged,run,parts⟩
      have equal : next = found := by
        funext k
        apply Classical.byContradiction
        intro ne
        have a := good.2 k (next k) (fun t m h => h ▸ optimal.1 t m) ne
        have b := optimal.2 k (found k) (fun t m h => h ▸ good.1 t m) (Ne.symm ne)
        exact Nat.lt_asymm a b
      subst found
      have check : audit config next tracks = .ok none := by
        apply (audit_iff config next tracks).mpr
        refine ⟨out,(play_spec config next tracks).mpr ⟨raw,merged,run⟩,?_⟩
        intro t ht
        obtain ⟨_,_,_,same⟩ := parts t ht
        exact same
      simp [check]

private theorem gather_issue (seen : List K) {err : Issue K Id}
    (bad : gather config gap seen tracks = .error err) :
    match err with
    | .duplicate k => 2 ≤ (seen ++ tracks.map KeyTrack.key).count k
    | .invalid k s why => ∃ t ∈ tracks, t.key = k ∧
        Group.recording config gap k t.durations t.groups t.start = .error (s,why) := by
  induction tracks generalizing seen with
  | nil => cases bad
  | cons t ts ih =>
    rw [gather] at bad
    by_cases dup : t.key ∈ seen
    · rw [ite_eq_left dup] at bad
      cases bad
      have positive := List.count_pos_iff.mpr dup
      simp [List.count_append]
      omega
    rw [ite_eq_right dup] at bad
    cases rec : Group.recording config gap t.key t.durations t.groups t.start <;> rw [rec] at bad
    · rename_i pair
      cases pair
      cases bad
      exact ⟨t,by simp,rfl,rec⟩
    · dsimp only at bad
      cases h : gather config gap (t.key :: seen) ts <;> rw [h] at bad <;> cases bad
      have spec := ih _ h
      cases err with
      | duplicate k =>
        simp [List.count_append,List.count_cons] at spec ⊢
        omega
      | invalid k s why =>
        obtain ⟨x,m,e,r⟩ := spec
        exact ⟨x,List.mem_cons_of_mem _ m,e,r⟩

/-- A conflict rules out every setting for that key. Invalid inputs name a
repeated key or a rejected stroke. A replay discrepancy identifies the
first failing track and its first unequal event. -/
theorem fit_error {err : FitIssue K Id} (bad : fit config gap tracks extra = .error err) :
    let requirements := trials tracks ++ extra
    match err with
    | .conflict a b => a ∈ requirements ∧ b ∈ requirements ∧ a.key = b.key ∧
        ∀ g, ¬ (a.want.fits g ∧ b.want.fits g)
    | .recording (.duplicate k) => 2 ≤ (tracks.map KeyTrack.key).count k
    | .recording (.invalid k s why) => ∃ next t, tune gap requirements = .ok next ∧ t ∈ tracks ∧
        t.key = k ∧ Group.recording config next k t.durations t.groups t.start = .error (s,why)
    | .mismatch k d =>
      ∃ next out before t after, tune gap requirements = .ok next ∧
        play config next tracks = .ok out ∧ tracks = before ++ t :: after ∧ t.key = k ∧
        TraceDiff.find (Group.forecast k (latency (next k)) t.start t.groups).signals
          (out.signals.filter fun e => e.event.1 == k) = some d ∧
        ∀ x ∈ before, (Group.forecast x.key (latency (next x.key)) x.start x.groups).signals =
          out.signals.filter fun e => e.event.1 == x.key := by
  unfold fit at bad
  cases eq : tune gap (trials tracks ++ extra) <;> rw [eq] at bad
  · rename_i pair
    cases pair
    cases bad
    have spec := tune_spec gap (trials tracks ++ extra)
    rw [eq] at spec
    exact spec
  · rename_i next
    dsimp only [audit] at bad
    cases p : play config next tracks <;> rw [p] at bad
    · rename_i issue
      cases bad
      unfold play at p
      split at p <;> cases p
      rename_i h
      unfold combine at h
      cases g : gather config next [] tracks <;> rw [g] at h <;> cases h
      have spec := gather_issue config next tracks [] g
      cases issue with
      | duplicate => exact spec
      | invalid =>
        obtain ⟨t,m,e,r⟩ := spec
        exact ⟨next,t,eq,m,e,r⟩
    · rename_i out
      simp only [Except.map] at bad
      split at bad <;> cases bad
      · rename_i impossible; cases impossible
      rename_i a b hit
      have hit := Except.ok.inj hit
      obtain ⟨before,t,after,splitAt,found,earlier⟩ := List.findSome?_eq_some_iff.mp hit
      obtain ⟨diff,has,same⟩ := Option.map_eq_some_iff.mp found
      cases same
      exact ⟨next,out,before,t,after,eq,p,splitAt,rfl,has,
        fun x m => (TraceDiff.find_none_iff ..).mp (Option.map_eq_none_iff.mp (earlier x m))⟩

/-- Check the duration and overlap constraints without building a timeline. -/
private def firstIssue (threshold : Nat) (ss : List (Group.Stroke Id)) :=
  ss.findSome? fun s => (s.issue threshold).map (s,·)

omit [DecidableEq K] in
private theorem firstIssue_eq (k : K) (threshold wait a : Nat) (ss : List (Group.Stroke Id)) :
    firstIssue threshold ss =
      match Group.Stroke.record k threshold wait a ss with
      | .error err => some err
      | .ok _ => none := by
  induction ss generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [Group.Stroke.record]
    cases h : x.issue threshold with
    | some e => simp [firstIssue,List.findSome?,h]
    | none =>
      have head : firstIssue threshold (x :: xs) = firstIssue threshold xs := by
        simp [firstIssue,List.findSome?,h]
      rw [head,ih (a+x.elapsed)]
      dsimp only
      cases Group.Stroke.record k threshold wait (a+x.elapsed) xs <;> rfl

private def validate (seen : List K) : List (KeyTrack K Id) → Except (Issue K Id) Unit
  | [] => .ok ()
  | t :: ts =>
    if t.key ∈ seen then .error (.duplicate t.key)
    else match firstIssue (config t.key).delay (Group.strokes t.durations t.groups) with
    | some (s,why) => .error (.invalid t.key s why)
    | none => validate (t.key :: seen) ts

private theorem validate_eq (seen : List K) :
    validate config seen tracks = (gather config gap seen tracks).map fun _ => () := by
  induction tracks generalizing seen with
  | nil => rfl
  | cons t ts ih =>
    rw [validate,gather]
    split
    · rfl
    rw [firstIssue_eq t.key _ (latency (gap t.key)) t.start]
    unfold Group.recording
    cases Group.Stroke.record t.key (config t.key).delay (latency (gap t.key)) t.start
        (Group.strokes t.durations t.groups) with
    | error e => cases e; rfl
    | ok =>
      dsimp only
      rw [ih]
      cases gather config gap (t.key :: seen) ts <;> rfl

private def fitFast : Except (FitIssue K Id) (K → Option Nat) :=
  match tune gap (trials tracks ++ extra) with
  | .error (a,b) => .error (.conflict a b)
  | .ok next =>
    match validate config [] tracks with
    | .error issue => .error (.recording issue)
    | .ok _ => .ok next

private theorem fit_eq_fast : fit config gap tracks extra = fitFast config gap tracks extra := by
  unfold fit fitFast
  cases eq : tune gap (trials tracks ++ extra) with
  | error e => cases e; rfl
  | ok next =>
    dsimp only
    have spec := tune_spec gap (trials tracks ++ extra)
    rw [eq] at spec
    rw [validate_eq config next,
      audit_eq_of_fits config next tracks (fun r m => spec.1 r (List.mem_append_left _ m))]
    unfold combine
    cases gather config next [] tracks <;> rfl

@[csimp] private theorem fit_fast : @fit = @fitFast := by
  funext K Id inst config gap tracks extra
  exact fit_eq_fast config gap tracks extra

theorem fit_ne_mismatch (k : K) (d : TraceDiff (Output K)) :
    fit config gap tracks extra ≠ .error (.mismatch k d) := by
  rw [fit_eq_fast]
  unfold fitFast
  split
  · simp
  · split <;> simp

/-- Timing feasibility and a valid initial recording suffice for a joint fit.
Changing the gaps cannot change which strokes overlap or reach a hold. -/
theorem fit_exists_iff :
    (∃ next, fit config gap tracks extra = .ok next) ↔
      (∃ raw, combine config gap tracks = .ok raw) ∧
      ∃ candidate : K → Option Nat,
        ∀ r ∈ trials tracks ++ extra, r.want.fits (candidate r.key) := by
  have valid : (∃ raw, combine config gap tracks = .ok raw) ↔
      validate config [] tracks = .ok () := by
    unfold combine
    rw [validate_eq config gap]
    cases gather config gap [] tracks <;> simp [Except.map]
  rw [valid]
  simp only [fit_eq_fast,fitFast]
  have spec := tune_spec gap (trials tracks ++ extra)
  cases eq : tune gap (trials tracks ++ extra) <;> rw [eq] at spec
  · rename_i pair
    obtain ⟨a,b⟩ := pair
    obtain ⟨ha,hb,same,bad⟩ := spec
    constructor
    · rintro ⟨_,h⟩; cases h
    · rintro ⟨_,candidate,ok⟩
      have left := ok a ha
      rw [same] at left
      exact (bad _ ⟨left,ok b hb⟩).elim
  · rename_i next
    cases validate config [] tracks with
    | error => simp
    | ok => exact ⟨fun _ => ⟨rfl,next,spec.1⟩, fun _ => ⟨next,rfl⟩⟩

end KeyTrack
end Gamelib.DoubleTap
