import Gamelib.Core.History
import Gamelib.Interaction.DoubleTapTuning

namespace Gamelib.DoubleTap

/-- One key's groups on a common clock, with an optional start offset. -/
structure KeyTrack (K Id : Type) where
  key : K
  groups : List (Group Id)
  start : Nat := 0
  durations : Id → Group.Durations := fun _ => ⟨0,0⟩

namespace KeyTrack
variable {K Id : Type}

inductive Issue (K Id : Type) where
  | duplicate (key : K)
  | invalid (key : K) (stroke : Group.Stroke Id) (reason : Group.Issue)
  deriving Repr, DecidableEq

abbrev Raw (K : Type) := Timeline Nat (Hold.Input K)

def trials (tracks : List (KeyTrack K Id)) :=
  tracks.flatMap fun t => Group.trialsFor t.key t.groups

/-- Stable chronological order. Equal timestamps retain track and input order. -/
def chronological (raw : Raw K) := raw.mergeSort fun x y => x.atTime ≤ y.atTime

theorem ordered (raw : Raw K) :
    (chronological raw).Pairwise fun a b => a.atTime ≤ b.atTime :=
  Timed.sort_ordered raw

theorem permutation (raw : Raw K) : (chronological raw).Perm raw :=
  List.mergeSort_perm _ _

theorem preserves_order {part raw : Raw K} (sub : part.Sublist raw)
    (sorted : part.Pairwise fun a b => a.atTime ≤ b.atTime) :
    part.Sublist (chronological raw) := by
  apply List.sublist_mergeSort _ _ _ sub
  · simp; intros; omega
  · simp; intros; omega
  · simpa using sorted

variable [DecidableEq K] (config : K → Hold) (gap : K → Option Nat)

private def gather (seen : List K) : List (KeyTrack K Id) → Except (Issue K Id) (Raw K)
  | [] => .ok []
  | t :: ts =>
    if t.key ∈ seen then .error (.duplicate t.key)
    else match Group.recording config gap t.key t.durations t.groups t.start with
    | .error (s,why) => .error (.invalid t.key s why)
    | .ok raw => (gather (t.key :: seen) ts).map (raw ++ ·)

variable (tracks : List (KeyTrack K Id))

/-- Validate tracks in declaration order and keep each track's final tick. -/
def combine := (gather config gap [] tracks).map chronological

theorem combine_ordered {raw : Raw K} (ok : combine config gap tracks = .ok raw) :
    raw.Pairwise fun a b => a.atTime ≤ b.atTime := by
  unfold combine at ok
  cases h : gather config gap [] tracks <;> rw [h] at ok <;> cases ok
  exact ordered _

/-- Replay all keys together. A validated recording always has a result. -/
def play : Except (Issue K Id) (Change (State K) (Output K)) :=
  match h : combine config gap tracks with
  | .error e => .error e
  | .ok raw => .ok (((system config gap).replay raw).get
      (replay_ordered config gap raw (combine_ordered config gap tracks h)))

theorem play_spec {out : Change (State K) (Output K)} :
    play config gap tracks = .ok out ↔
      ∃ raw, combine config gap tracks = .ok raw ∧ (system config gap).replay raw = some out := by
  unfold play
  split
  · simp_all
  · rename_i raw h
    have valid := replay_ordered config gap raw (combine_ordered config gap tracks h)
    simp [h]
    constructor
    · intro eq
      exact (Option.some_get valid).symm.trans (congrArg some eq)
    · intro eq
      exact Option.some.inj ((Option.some_get valid).trans eq)

/-- Compare the complete event stream, including order within each tick. -/
def compare (expected : List (Output K)) :=
  (play config gap tracks).map fun out => TraceDiff.find expected out.signals

theorem compare_iff (expected : List (Output K)) :
    compare config gap tracks expected = .ok none ↔
      ∃ raw out, combine config gap tracks = .ok raw ∧
        (system config gap).replay raw = some out ∧ out.signals = expected := by
  have eq : (∃ raw out, combine config gap tracks = .ok raw ∧
        (system config gap).replay raw = some out ∧ out.signals = expected) ↔
      ∃ out, play config gap tracks = .ok out ∧ out.signals = expected := by
    simp only [play_spec]
    constructor
    · rintro ⟨raw,out,h,r,e⟩
      exact ⟨out,⟨raw,h,r⟩,e⟩
    · rintro ⟨out,⟨raw,h,r⟩,e⟩
      exact ⟨raw,out,h,r,e⟩
  rw [eq]
  unfold compare
  cases play config gap tracks <;> simp [Except.map,TraceDiff.find_none_iff]
  exact eq_comm

/-- Compare each key to its own forecast. Ignore ordering between different
keys at the same tick. Report the first failing track in declaration order. -/
def audit :=
  (play config gap tracks).map fun out =>
    tracks.findSome? fun t =>
      let expected := Group.forecast t.key (latency (gap t.key)) t.start t.groups
      let actual := out.signals.filter fun e => e.event.1 == t.key
      (TraceDiff.find expected.signals actual).map (t.key,·)

theorem audit_iff :
    audit config gap tracks = .ok none ↔
      ∃ out, play config gap tracks = .ok out ∧
        ∀ t ∈ tracks, (Group.forecast t.key (latency (gap t.key)) t.start t.groups).signals =
          out.signals.filter fun e => e.event.1 == t.key := by
  unfold audit
  cases play config gap tracks <;>
    simp [Except.map,List.findSome?_eq_none_iff,TraceDiff.find_none_iff]

private theorem gather_iff (seen : List K) :
    (∃ raw, gather config gap seen tracks = .ok raw) ↔
      (tracks.map KeyTrack.key).Nodup ∧
      ∀ t ∈ tracks, t.key ∉ seen ∧
        ∃ xs, Group.recording config gap t.key t.durations t.groups t.start = .ok xs := by
  induction tracks generalizing seen with
  | nil => simp [gather]
  | cons t ts ih =>
    rw [gather]
    by_cases dup : t.key ∈ seen
    · simp [dup]
    rw [ite_eq_right dup]
    cases rec : Group.recording config gap t.key t.durations t.groups t.start with
    | error err => cases err; simp [rec]
    | ok xs =>
      have next := ih (t.key :: seen)
      cases h : gather config gap (t.key :: seen) ts <;> rw [h] at next <;>
        simp [Except.map,rec,dup,List.mem_map] at next ⊢ <;> grind

/-- A joint replay exists exactly when keys are distinct and every track
can produce its own input recording. -/
theorem combine_iff :
    (∃ raw, combine config gap tracks = .ok raw) ↔
      (tracks.map KeyTrack.key).Nodup ∧
      ∀ t ∈ tracks, ∃ xs, Group.recording config gap t.key t.durations t.groups t.start = .ok xs := by
  have spec := gather_iff config gap tracks []
  unfold combine
  cases h : gather config gap [] tracks <;> rw [h] at spec <;> simpa [Except.map] using spec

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

private def changes (k : K) (xs : Raw K) :=
  (xs.map (Hold.isolateInput k)).countP nonTick

private theorem local_shape (t : KeyTrack K Id) {xs : Raw K}
    (ok : Group.recording config gap t.key t.durations t.groups t.start = .ok xs) :
    (∀ i ∈ xs, i.event ≠ .cancel) ∧ xs.map (Hold.isolateInput t.key) = xs ∧
      ∀ k, k ≠ t.key → changes k xs = 0 := by
  obtain ⟨_,_,info⟩ := Group.Stroke.record_shape t.key _ _ _ _ ok
  constructor
  · intro i m
    rcases (info i m).2 with eq | ⟨_,eq⟩ <;> simp [eq]
  constructor
  · change _ = xs
    conv => rhs; rw [← List.map_id xs]
    apply List.map_congr_left
    intro i m
    rcases (info i m).2 with eq | ⟨_,eq⟩ <;> simp [Hold.isolateInput,eq]
  · intro k ne
    unfold changes
    apply List.countP_eq_zero.mpr
    intro i m
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp m
    rcases (info j h).2 with eq | ⟨_,eq⟩ <;> simp [Hold.isolateInput,eq,Ne.symm ne,nonTick]

private theorem gathered (seen : List K) {raw : Raw K}
    (ok : gather config gap seen tracks = .ok raw) :
    (∀ i ∈ raw, i.event ≠ .cancel) ∧
    (∀ k ∈ seen, changes k raw = 0) ∧
    ∀ t ∈ tracks, t.key ∉ seen ∧ ∃ xs,
      Group.recording config gap t.key t.durations t.groups t.start = .ok xs ∧
      xs.Sublist raw ∧ changes t.key raw = changes t.key xs := by
  induction tracks generalizing seen raw with
  | nil => cases ok; simp [changes]
  | cons t ts ih =>
    rw [gather] at ok
    split at ok
    · cases ok
    rename_i fresh
    cases r : Group.recording config gap t.key t.durations t.groups t.start with
    | error e => cases e; rw [r] at ok; cases ok
    | ok xs =>
      rw [r] at ok
      dsimp only at ok
      cases g : gather config gap (t.key :: seen) ts with
      | error => rw [g] at ok; cases ok
      | ok ys =>
        rw [g] at ok
        cases ok
        obtain ⟨safe,_,other⟩ := local_shape config gap t r
        obtain ⟨safe',absent,parts⟩ := ih _ g
        have add (k : K) : changes k (xs ++ ys) = changes k xs + changes k ys := by
          simp [changes]
        refine ⟨?_,?_,?_⟩
        · intro i m
          exact (List.mem_append.mp m).elim (safe i) (safe' i)
        · intro k m
          rw [add,other k (by rintro rfl; contradiction),absent k (by simp [m]),Nat.zero_add]
        · intro u m
          rcases List.mem_cons.mp m with rfl | mem
          · exact ⟨fresh,xs,r,List.sublist_append_left _ _,by rw [add,absent _ (by simp),Nat.add_zero]⟩
          obtain ⟨diff,z,rec,sub,count⟩ := parts u mem
          simp at diff
          exact ⟨diff.2,z,rec,sub.trans (List.sublist_append_right _ _),
            by rw [add,other _ diff.1,Nat.zero_add,count]⟩

/-- If a track's release requirements hold, its joint signals match its
forecast, even when other tracks have different end times or invalid gaps. -/
theorem play_track {out : Change (State K) (Output K)}
    (ok : play config gap tracks = .ok out)
    (t : KeyTrack K Id) (mem : t ∈ tracks)
    (fits : ∀ r ∈ Group.trialsFor t.key t.groups, r.want.fits (gap r.key)) :
    (Group.forecast t.key (latency (gap t.key)) t.start t.groups).signals =
      out.signals.filter (Hold.onKey t.key) := by
  obtain ⟨raw,merged,run⟩ := (play_spec config gap tracks).mp ok
  unfold combine at merged
  cases g : gather config gap [] tracks with
  | error => rw [g] at merged; cases merged
  | ok all =>
    rw [g] at merged
    cases merged
    obtain ⟨safe,_,parts⟩ := gathered config gap tracks [] g
    obtain ⟨_,xs,record,sub,count⟩ := parts t mem
    obtain ⟨nonempty,sorted,info⟩ := Group.Stroke.record_shape t.key _ _ _ _ record
    have same := (local_shape config gap t record).2.1
    let project := Hold.isolateInput t.key
    let ys := (chronological all).map project
    have inside : xs.Sublist ys := by
      have h := (preserves_order sub sorted).map (Hold.isolateInput t.key)
      rwa [same] at h
    have counts : xs.countP nonTick = ys.countP nonTick := by
      unfold changes at count
      rw [same] at count
      exact count.symm.trans (((permutation all).map project).countP_eq nonTick).symm
    have time (i : Timed Nat (Hold.Input K)) : (project i).atTime = i.atTime := by
      unfold project Hold.isolateInput
      split <;> try rfl
      split <;> rfl
    have ord : ys.Pairwise (fun i j => i.atTime ≤ j.atTime) := by
      simpa only [ys,List.pairwise_map,time] using ordered all
    have keep : ∀ i ∈ ys, i.event ≠ .cancel := by
      intro i m
      obtain ⟨j,h,rfl⟩ := List.mem_map.mp m
      have ne := safe j ((permutation all).mem_iff.mp h)
      unfold project Hold.isolateInput
      split <;> try exact ne
      split <;> simp [ne]
    have localRun := (Group.recording_iff config gap t.key t.durations t.groups t.start record).mp fits
    rw [← fromIdle_start config gap nonempty (fun i m => (info i m).1)] at localRun
    obtain ⟨clock,idle⟩ := Group.forecast_idle t.key t.groups (latency (gap t.key)) t.start
    let expected := Group.forecast t.key (latency (gap t.key)) t.start t.groups
    have final : expected = ⟨(⟨clock,[]⟩,[]),expected.signals⟩ :=
      congrArg (fun s => Change.mk s expected.signals) idle
    change (system config gap).replay xs = some expected at localRun
    rw [final] at localRun
    obtain ⟨_,isolated⟩ := insert_ticks config gap inside counts ord keep
      (s := (system config gap).initial) (fun _ _ => Nat.zero_le _) localRun
    change (system config gap).replay ys = _ at isolated
    unfold ys project at isolated
    rw [isolate_replay,run] at isolated
    exact (congrArg Change.signals (Option.some.inj isolated)).symm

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
    rw [validate_eq config next]
    cases g : gather config next [] tracks with
    | error issue =>
      have bad : combine config next tracks = .error issue := by simp [combine,g,Except.map]
      have err : play config next tracks = .error issue := by
        unfold play
        split <;> simp_all
      simp [audit,err,Except.map]
    | ok raw =>
      have merged : combine config next tracks = .ok (chronological raw) := by
        simp [combine,g,Except.map]
      obtain ⟨out,run⟩ := Option.isSome_iff_exists.mp
        (replay_ordered config next _ (ordered raw))
      have played := (play_spec config next tracks).mpr ⟨_,merged,run⟩
      have spec := tune_spec gap (trials tracks ++ extra)
      rw [eq] at spec
      have good : audit config next tracks = .ok none := by
        apply (audit_iff config next tracks).mpr
        refine ⟨out,played,fun t ht => play_track config next tracks played t ht ?_⟩
        exact fun r m => spec.1 r (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,ht,m⟩))
      rw [good]
      rfl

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
