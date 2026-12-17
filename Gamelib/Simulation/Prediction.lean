import Gamelib.Simulation.Dynamics.Basic

/-! Correct a provisional input log from a replay-certified checkpoint.
One input represents one simulation tick, including any simultaneous player commands. -/

namespace Gamelib.System

variable {S A E : Type} (game : System S A E)

/-- A confirmed prefix and a replaceable suffix. Each cached result includes
the signals emitted by its own segment in order. -/
structure Prediction where
  confirmed : Array A
  checkpoint : Change S E
  trusted : game.replay confirmed.toList = some checkpoint
  provisional : List A
  forecast : Change S E
  simulated : game.runFrom checkpoint.state provisional = some forecast

namespace Prediction

/-- Ticks count from zero across the full input log. A replacement may make
a later input illegal, in which case the rejection names that later tick. -/
inductive Failure (A : Type) where
  | confirmed (tick : Nat)
  | outOfRange (tick : Nat)
  | rejected (tick : Nat) (input : A)
  deriving DecidableEq, Repr

-- Keep the counter relative, even when a remote checkpoint has a large tick.
@[inline] private def run (s : S) (tick : Nat) (rev : List E) (xs : List A) :
    Except (Failure A) (Change S E) :=
  (System.Internal.collect game s 0 rev xs).mapError fun (i,a) => .rejected (tick+i) a

private theorem run_eq (s : S) (tick : Nat) (rev : List E) (xs : List A) :
    (run game s tick rev xs).toOption =
      (game.runFrom s xs).map (fun c => ⟨c.state,rev.reverse ++ c.signals⟩) := by
  rw [← System.Internal.collect_eq game s 0 rev xs]
  unfold run
  cases System.Internal.collect game s 0 rev xs <;> rfl

private theorem run_ok {s : S} {tick : Nat} {xs : List A} {out : Change S E}
    (ok : run game s tick [] xs = .ok out) : game.runFrom s xs = some out := by
  have h := run_eq game s tick [] xs
  rw [ok] at h
  simpa [Except.toOption] using h.symm

/-- Run a segment from a supplied state. Report a rejected input at its absolute tick. -/
@[inline] def simulateFrom (s : S) (tick : Nat) (xs : List A) : Except (Failure A) (Change S E) :=
  run game s tick [] xs

theorem simulateFrom_eq (s : S) (tick : Nat) (xs : List A) :
    (simulateFrom game s tick xs).toOption = game.runFrom s xs := by
  simpa [simulateFrom] using run_eq game s tick [] xs

theorem simulateFrom_ok {s : S} {tick : Nat} {xs : List A} {out : Change S E}
    (ok : simulateFrom game s tick xs = .ok out) : game.runFrom s xs = some out :=
  run_ok game ok

private theorem run_error {s : S} {tick : Nat} {rev : List E} {xs : List A} {e : Failure A}
    (bad : run game s tick rev xs = .error e) :
    ∃ before a after t, xs = before ++ a :: after ∧ game.endpoint s before = some t ∧
      game.step t a = none ∧ e = .rejected (tick + before.length) a := by
  unfold run at bad
  cases h : System.Internal.collect game s 0 rev xs with
  | ok out => rw [h] at bad; contradiction
  | error err =>
    obtain ⟨pre,a,post,t,eq,path,stop,rfl⟩ := System.Internal.collect_error game h
    rw [h] at bad
    cases bad
    exact ⟨pre,a,post,t,eq,path,stop,by simp⟩

theorem simulateFrom_error {s : S} {tick : Nat} {xs : List A} {e : Failure A}
    (bad : simulateFrom game s tick xs = .error e) :
    ∃ before a after t, xs = before ++ a :: after ∧ game.endpoint s before = some t ∧
      game.step t a = none ∧ e = .rejected (tick + before.length) a :=
  run_error game bad

end Prediction

/-- Start from a checkpoint justified by a successful replay. Only the provisional
inputs execute here. Use this when the confirmed log has already been simulated. -/
def predictFrom (confirmed : Array A) (checkpoint : Change S E)
    (trusted : game.replay confirmed.toList = some checkpoint) (provisional : List A) :
    Except (Prediction.Failure A) (Prediction game) :=
  match h : Prediction.run game checkpoint.state confirmed.size [] provisional with
  | .error e => .error e
  | .ok out => .ok ⟨confirmed,checkpoint,trusted,provisional,out,Prediction.run_ok game h⟩

/-- Simulate both segments, stopping at the first rejected input. -/
def predict (confirmed provisional : List A) : Except (Prediction.Failure A) (Prediction game) :=
  match h : Prediction.run game game.initial 0 [] confirmed with
  | .error e => .error e
  | .ok checkpoint =>
    game.predictFrom confirmed.toArray checkpoint (by simpa [replay] using Prediction.run_ok game h)
      provisional

namespace Prediction
variable {game} (p : Prediction game)

def inputs := p.confirmed.toList ++ p.provisional

/-- Final state and complete signal log. Replacing this log drops all stale
predictions. It cannot undo effects already delivered outside the simulation. -/
def output : Change S E := ⟨p.forecast.state,p.checkpoint.signals ++ p.forecast.signals⟩

theorem replay_eq : game.replay p.inputs = some p.output := by
  have base := p.trusted
  unfold replay at *
  rw [inputs,run_append,base]
  simp [p.simulated,output]

/-- Replace one provisional tick and resimulate the suffix from the checkpoint.
The confirmed boundary stays fixed, so later corrections may arrive out of order. -/
def correct (tick : Nat) (input : A) : Except (Failure A) (Prediction game) :=
  if tick < p.confirmed.size then .error (.confirmed tick)
  else if tick - p.confirmed.size < p.provisional.length then
    game.predictFrom p.confirmed p.checkpoint p.trusted
      (p.provisional.set (tick - p.confirmed.size) input)
  else .error (.outOfRange tick)

/-- A rejection identifies the first disabled input, after a successful prefix. -/
def Rejected (m : System S A E) (xs : List A) (e : Failure A) : Prop :=
  ∃ before a after s, xs = before ++ a :: after ∧ m.endpoint m.initial before = some s ∧
    m.step s a = none ∧ e = .rejected before.length a

/-- Rejection rules out a complete replay, including any partial signals. -/
theorem Rejected.replay_none {xs : List A} {e : Failure A} (bad : Rejected game xs e) :
    game.replay xs = none := by
  obtain ⟨pre,a,post,s,rfl,run,rejected,_⟩ := bad
  have stop : game.endpoint game.initial (pre ++ a :: post) = none := by
    simp [endpoint_append,run,endpoint,rejected]
  simpa [endpoint_eq,replay] using stop

theorem correct_ok {tick : Nat} {input : A} {next : Prediction game}
    (ok : p.correct tick input = .ok next) :
    p.confirmed.size ≤ tick ∧ tick < p.inputs.length ∧
    next.confirmed = p.confirmed ∧ next.checkpoint = p.checkpoint ∧
    next.inputs = p.inputs.set tick input ∧
    game.replay (p.inputs.set tick input) = some next.output := by
  unfold correct at ok
  split at ok
  · contradiction
  · rename_i lo
    split at ok
    · rename_i hi
      unfold predictFrom at ok
      split at ok
      · contradiction
      · have len : tick < p.inputs.length := by simp [inputs]; omega
        have bound : p.confirmed.toList.length ≤ tick := by simp; omega
        have log : next.inputs = p.inputs.set tick input := by
          cases ok
          simp [inputs,List.set_append_right _ _ bound]
        refine ⟨by omega,len,?_,?_,log,log ▸ next.replay_eq⟩ <;> cases ok <;> rfl
    · contradiction

/-- For a provisional tick, correction succeeds exactly when full replay succeeds.
Equality includes both the final state and every signal, in emission order. -/
theorem correct_replay (tick : Nat) (input : A)
    (lo : p.confirmed.size ≤ tick) (hi : tick < p.inputs.length) :
    (p.correct tick input).toOption.map output = game.replay (p.inputs.set tick input) := by
  have bound : p.confirmed.toList.length ≤ tick := by simpa using lo
  have valid : tick - p.confirmed.size < p.provisional.length := by
    simp [inputs] at hi
    omega
  have base := p.trusted
  unfold replay at *
  rw [correct,ite_eq_right (by omega),ite_eq_left valid,inputs,List.set_append_right _ _ bound,
    run_append,base]
  simp only [Array.length_toList]
  unfold predictFrom
  split <;> rename_i h
  · have absent := run_eq game p.checkpoint.state p.confirmed.size [] (p.provisional.set (tick - p.confirmed.size) input)
    rw [h] at absent
    simp [Except.toOption] at absent
    simp [← absent,Except.toOption]
  · simp [run_ok game h,output,Except.toOption]

end Prediction

variable {game}

theorem predictFrom_ok {confirmed : Array A} {checkpoint : Change S E}
    {trusted : game.replay confirmed.toList = some checkpoint} {provisional : List A}
    {next : Prediction game}
    (ok : game.predictFrom confirmed checkpoint trusted provisional = .ok next) :
    next.confirmed = confirmed ∧ next.checkpoint = checkpoint ∧ next.provisional = provisional := by
  unfold predictFrom at ok
  split at ok
  · contradiction
  · cases ok
    exact ⟨rfl,rfl,rfl⟩

theorem predictFrom_error {confirmed : Array A} {checkpoint : Change S E}
    {trusted : game.replay confirmed.toList = some checkpoint} {provisional : List A}
    {e : Prediction.Failure A}
    (bad : game.predictFrom confirmed checkpoint trusted provisional = .error e) :
    Prediction.Rejected game (confirmed.toList ++ provisional) e := by
  unfold predictFrom at bad
  split at bad
  · rename_i h
    cases bad
    obtain ⟨pre,a,post,s,eq,run,stop,why⟩ := Prediction.run_error game h
    refine ⟨confirmed.toList ++ pre,a,post,s,by simp [eq],?_,stop,by simpa using why⟩
    unfold replay at trusted
    rw [endpoint_append,endpoint_eq, trusted]
    exact run
  · contradiction

theorem predict_error {confirmed provisional : List A} {e : Prediction.Failure A}
    (bad : game.predict confirmed provisional = .error e) :
    Prediction.Rejected game (confirmed ++ provisional) e := by
  unfold predict at bad
  split at bad
  · rename_i h
    cases bad
    obtain ⟨pre,a,post,s,eq,run,stop,why⟩ := Prediction.run_error game h
    exact ⟨pre,a,post ++ provisional,s,by simp [eq],run,stop,by simpa using why⟩
  · simpa using predictFrom_error bad

theorem predict_ok {confirmed provisional : List A} {p : Prediction game}
    (ok : game.predict confirmed provisional = .ok p) :
    p.confirmed.toList = confirmed ∧ p.provisional = provisional ∧
      game.replay (confirmed ++ provisional) = some p.output := by
  have replayed := p.replay_eq
  unfold predict at ok
  split at ok
  · contradiction
  · obtain ⟨eq,_,same⟩ := predictFrom_ok ok
    simpa [Prediction.inputs,eq,same] using replayed

namespace Prediction
variable (p : Prediction game)

/-- Invalid positions never run the simulation. Otherwise the first rejected
input belongs to the corrected log, even when it follows the replacement. -/
theorem correct_error {tick : Nat} {input : A} {e : Failure A}
    (bad : p.correct tick input = .error e) :
    (tick < p.confirmed.size ∧ e = .confirmed tick) ∨
    (p.inputs.length ≤ tick ∧ e = .outOfRange tick) ∨
    (p.confirmed.size ≤ tick ∧ tick < p.inputs.length ∧
      Rejected game (p.inputs.set tick input) e) := by
  unfold correct at bad
  split at bad
  · exact Or.inl ⟨by assumption,(Except.error.inj bad).symm⟩
  · right
    split at bad
    · right
      have bound : p.confirmed.toList.length ≤ tick := by simp; omega
      rw [inputs,List.set_append_right _ _ bound,Array.length_toList]
      exact ⟨by omega,by simp; omega,predictFrom_error bad⟩
    · exact Or.inl ⟨by simp [inputs]; omega,(Except.error.inj bad).symm⟩

/-- Validate edits against a segment of `count` ticks starting at `first`. -/
def invalidEditAt? (first count : Nat) (edits : List (Nat × A)) : Option (Failure A) :=
  let stop := first + count
  edits.findSome? fun (tick,_) =>
    if tick < first then some (.confirmed tick)
    else if stop ≤ tick then some (.outOfRange tick)
    else none

/-- Report the first edit outside the provisional segment in request order,
even when an earlier replacement would be rejected by the simulation. -/
def firstInvalidEdit? (edits : List (Nat × A)) : Option (Failure A) :=
  invalidEditAt? p.confirmed.size p.provisional.length edits

theorem firstInvalidEdit?_eq_none_iff (edits : List (Nat × A)) :
    p.firstInvalidEdit? edits = none ↔
      ∀ e ∈ edits, p.confirmed.size ≤ e.1 ∧ e.1 < p.inputs.length := by
  simp [firstInvalidEdit?,invalidEditAt?,inputs,List.findSome?_eq_none_iff,Prod.forall]
  grind

/-- A boundary error names the first invalid request, regardless of tick order.
Every edit before it has a valid provisional position. -/
theorem firstInvalidEdit?_eq_some_iff (edits : List (Nat × A)) (why : Failure A) :
    p.firstInvalidEdit? edits = some why ↔
      ∃ before tick a after, edits = before ++ (tick,a) :: after ∧
        p.firstInvalidEdit? before = none ∧
        ((tick < p.confirmed.size ∧ why = .confirmed tick) ∨
          (p.inputs.length ≤ tick ∧ why = .outOfRange tick)) := by
  simp only [firstInvalidEdit?,invalidEditAt?,List.findSome?_eq_some_iff,List.findSome?_eq_none_iff,Prod.exists,
    inputs,List.length_append,Array.length_toList]
  apply exists_congr
  intro before
  apply exists_congr
  intro tick
  apply exists_congr
  intro a
  apply exists_congr
  intro after
  grind

/-- Apply absolute edits in request order, skipping ticks outside the segment.
Use `invalidEditAt?` before patching to reject the entire packet on an invalid tick. -/
def patch (first : Nat) (xs : Array A) (edits : List (Nat × A)) : List A :=
  (edits.foldl (fun acc e =>
    if e.1 < first then acc else acc.setIfInBounds (e.1 - first) e.2) xs).toList

private theorem patch_eq (base : List A) (xs : Array A) (edits : List (Nat × A))
    (lo : ∀ e ∈ edits, base.length ≤ e.1) :
    base ++ patch base.length xs edits =
      edits.foldl (fun acc e => acc.set e.1 e.2) (base ++ xs.toList) := by
  induction edits generalizing xs with
  | nil => rfl
  | cons e rest ih =>
    rw [List.forall_mem_cons] at lo
    rw [List.foldl_cons,List.set_append_right _ _ lo.1]
    simpa only [patch,List.foldl_cons,ite_eq_right (Nat.not_lt.mpr lo.1),Array.toList_setIfInBounds] using
      ih (xs.setIfInBounds (e.1 - base.length) e.2) lo.2

private theorem patch_inputs (edits : List (Nat × A)) (valid : p.firstInvalidEdit? edits = none) :
    p.confirmed.toList ++ patch p.confirmed.size p.provisional.toArray edits =
      edits.foldl (fun acc e => acc.set e.1 e.2) p.inputs := by
  have range := (p.firstInvalidEdit?_eq_none_iff edits).mp valid
  simpa [inputs] using patch_eq p.confirmed.toList p.provisional.toArray edits
    (fun e m => by simpa using (range e m).1)

/-- Apply a batch atomically. Validate absolute ticks before simulating any input.
The last request for each tick wins. Replay the revised provisional segment once,
so intermediate edits need not form a legal path. An empty batch does no work. -/
def correctMany (edits : List (Nat × A)) : Except (Failure A) (Prediction game) :=
  if edits.isEmpty then .ok p else
    match p.firstInvalidEdit? edits with
    | some failure => .error failure
    | none => game.predictFrom p.confirmed p.checkpoint p.trusted
      (patch p.confirmed.size p.provisional.toArray edits)

@[simp] theorem correctMany_nil : p.correctMany [] = .ok p := rfl

@[simp] theorem correctMany_singleton (tick : Nat) (input : A) :
    p.correctMany [(tick,input)] = p.correct tick input := by
  by_cases lo : tick < p.confirmed.size
  · simp [correctMany,firstInvalidEdit?,invalidEditAt?,correct,lo]
  · by_cases hi : p.confirmed.size + p.provisional.length ≤ tick
    · have late : ¬ tick - p.confirmed.size < p.provisional.length := by omega
      simp [correctMany,firstInvalidEdit?,invalidEditAt?,correct,lo,hi,late]
    · have valid : tick - p.confirmed.size < p.provisional.length := by omega
      simp [correctMany,firstInvalidEdit?,invalidEditAt?,correct,lo,hi,valid,patch]

theorem correctMany_invalid {edits : List (Nat × A)} {e : Failure A}
    (invalid : p.firstInvalidEdit? edits = some e) :
    p.correctMany edits = .error e := by
  cases edits with
  | nil => contradiction
  | cons a rest => simp [correctMany,invalid]

theorem correctMany_ok {edits : List (Nat × A)} {next : Prediction game}
    (ok : p.correctMany edits = .ok next) :
    p.firstInvalidEdit? edits = none ∧ next.confirmed = p.confirmed ∧
      next.checkpoint = p.checkpoint ∧
      next.inputs = edits.foldl (fun acc e => acc.set e.1 e.2) p.inputs ∧
      game.replay (edits.foldl (fun acc e => acc.set e.1 e.2) p.inputs) = some next.output := by
  unfold correctMany at ok
  split at ok
  · rename_i empty
    cases List.isEmpty_iff.mp empty
    cases ok
    exact ⟨rfl,rfl,rfl,rfl,p.replay_eq⟩
  · split at ok
    · contradiction
    · rename_i valid
      obtain ⟨same,base,tail⟩ := predictFrom_ok ok
      have log : next.inputs = edits.foldl (fun acc e => acc.set e.1 e.2) p.inputs := by
        rw [inputs,same,tail,p.patch_inputs edits valid]
      exact ⟨valid,same,base,log,log ▸ next.replay_eq⟩

/-- Either the first invalid position wins, or every position is valid and the
final log has a first rejected input. No intermediate prediction is returned. -/
theorem correctMany_error {edits : List (Nat × A)} {e : Failure A}
    (bad : p.correctMany edits = .error e) :
    p.firstInvalidEdit? edits = some e ∨
      (p.firstInvalidEdit? edits = none ∧
        Rejected game (edits.foldl (fun acc edit => acc.set edit.1 edit.2) p.inputs) e) := by
  unfold correctMany at bad
  split at bad
  · contradiction
  · split at bad
    · rename_i invalid
      cases bad
      exact .inl invalid
    · rename_i valid
      exact .inr ⟨valid,by rw [← p.patch_inputs edits valid]; exact predictFrom_error bad⟩

/-- For valid positions a batch has exactly the final state and ordered signals
of full replay after applying every replacement from left to right. -/
theorem correctMany_replay (edits : List (Nat × A)) (valid : p.firstInvalidEdit? edits = none) :
    (p.correctMany edits).toOption.map output =
      game.replay (edits.foldl (fun acc e => acc.set e.1 e.2) p.inputs) := by
  cases result : p.correctMany edits with
  | ok next => exact (p.correctMany_ok result).2.2.2.2.symm
  | error why =>
    rcases p.correctMany_error result with bad | ⟨_,reject⟩
    · simp [valid] at bad
    · exact reject.replay_none.symm

/-- At each original tick the last replacement wins. With no edit at that
tick, the input is unchanged, including every confirmed input. -/
theorem correctMany_getElem? {edits : List (Nat × A)} {next : Prediction game}
    (ok : p.correctMany edits = .ok next) (tick : Nat) (bound : tick < p.inputs.length) :
    next.inputs[tick]? =
      ((edits.reverse.find? (fun e => e.1 == tick)).map Prod.snd).or p.inputs[tick]? := by
  rw [(p.correctMany_ok ok).2.2.2.1]
  generalize p.inputs = xs at bound ⊢
  clear ok
  induction edits generalizing xs with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨i,a⟩ := e
    rw [List.foldl_cons,ih _ (by simpa using bound),List.reverse_cons,List.find?_append]
    cases h : rest.reverse.find? (fun e => e.1 == tick) with
    | some => rfl
    | none =>
      by_cases eq : i = tick
      · subst i
        simp [Option.or,List.getElem?_set_self bound]
      · simp [Option.or,eq,List.getElem?_set_ne eq]

end Prediction
end Gamelib.System
