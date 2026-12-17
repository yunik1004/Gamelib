import Gamelib.Interaction.DoubleTapTracks.Replay
import Gamelib.Interaction.DoubleTap.Isolation
import Gamelib.Interaction.DoubleTap.Recording

/-! Prove that a key meeting its timing constraints keeps its forecast in a joint replay. -/

namespace Gamelib.DoubleTap

namespace KeyTrack
variable {K Id : Type}
variable [DecidableEq K] (config : K → Hold) (gap : K → Option Nat)
variable (tracks : List (KeyTrack K Id))

open KeyTrack.Internal (gather)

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
    rcases (info j h).2 with eq | ⟨_,eq⟩ <;> simp [Hold.isolateInput,eq,Ne.symm ne,nonTick,Hold.nonTick]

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

/-- If every trial fits its key's gap, the audit reports exactly the validation
error from combining the tracks, or no discrepancy on success. -/
theorem audit_eq_of_fits
    (fits : ∀ r ∈ trials tracks, r.want.fits (gap r.key)) :
    audit config gap tracks = (combine config gap tracks).map (fun _ => none) := by
  cases merged : combine config gap tracks with
  | error issue =>
    have err : play config gap tracks = .error issue := by
      unfold play
      split <;> simp_all
    simp [audit,err,Except.map]
  | ok raw =>
    obtain ⟨out,run⟩ := Option.isSome_iff_exists.mp
      (replay_ordered config gap raw (combine_ordered config gap tracks merged))
    have played := (play_spec config gap tracks).mpr ⟨_,merged,run⟩
    apply (audit_iff config gap tracks).mpr
    refine ⟨out,played,fun t ht => play_track config gap tracks played t ht ?_⟩
    exact fun r m => fits r (List.mem_flatMap.mpr ⟨t,ht,m⟩)

end KeyTrack
end Gamelib.DoubleTap
