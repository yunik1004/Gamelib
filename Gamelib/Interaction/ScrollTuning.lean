import Gamelib.Interaction.ScrollReplay

namespace Gamelib.FocusScroll

variable {S I P A K E : Type} [DecidableEq I] (layout : FocusScroll S I)
  (panel : Panel I S P A) (ui : System (S × I) K E)

private def cap := panel.viewport.width + panel.viewport.height

private theorem distance_bound {state : S × I} {offset : Point2} {m : ScrollMotion}
    (ok : layout.motion panel state offset = .ok m) : m.distance ≤ cap panel := by
  have path := (layout.motion_path panel state offset ok m.distance 1).1
  have start := path.2.1 0 (by decide)
  have stop := path.2.1 1 (by decide)
  rw [m.atTick_zero] at start
  rw [(m.atTick_finish _ _).mpr (by simp)] at stop
  simp only [ScrollMotion.Within,scrollView,ScrollView.limit] at start stop
  simp only [ScrollMotion.distance,CameraRig.travel,cap]
  omega

-- A result either confirms this speed or skips a range known to fail.
-- None rules out every speed from here on.
private def Probe (works : Nat → Prop) (speed bound : Nat) (result : Option Nat) : Prop :=
  (∀ n, result = some n → speed ≤ n ∧ n ≤ bound ∧ (n = speed → works speed)) ∧
  ∀ s, speed ≤ s → works s → ∃ n, result = some n ∧ n ≤ s

-- When returning from an unfinished movement, a faster setting can increase
-- the distance left to cover faster than it increases the next allowance.
private def returnFloor (speed ticks deadline : Nat) (m back : ScrollMotion) :=
  if deadline ≤ ticks ∧ deadline * speed + (m.distance - ticks * speed) < back.distance
  then (back.ticks deadline).getD (cap panel)
  else 0

omit [DecidableEq I] in
private theorem returnFloor_le (speed ticks deadline : Nat) (m back : ScrollMotion)
    (s : Nat) (le : speed ≤ s)
    (fit : back.distance ≤ deadline * s + (m.distance - ticks * s)) :
    returnFloor panel speed ticks deadline m back ≤ s := by
  unfold returnFloor
  split
  · rename_i check
    have done : m.distance ≤ ticks * s := by
      have growth := Nat.mul_le_mul_right (s-speed) check.1
      rw [Nat.mul_sub,Nat.mul_sub] at growth
      have := Nat.mul_le_mul_left deadline le
      have := Nat.mul_le_mul_left ticks le
      omega
    rw [Nat.sub_eq_zero_of_le done,Nat.add_zero,Nat.mul_comm] at fit
    obtain ⟨n,eq,bound⟩ := (back.ticks_iff deadline s).mpr fit
    simpa [eq] using bound
  · exact Nat.zero_le _

-- Carry both endpoints through intervening resizes. Each required
-- input gives a lower bound. Stop at the first one that raises the speed.
private def through (speed ticks : Nat) (m : ScrollMotion) (focus : S × I)
    (elapsed : Nat) (start finish : Point2) : List (ScrollInput K) → Nat
  | [] => 0
  | input :: rest =>
    match ui.step focus input.key with
    | none => cap panel
    | some out =>
      let deadline := elapsed + input.ticks
      let next := if input.required then
          match layout.motion panel out.state finish with
          | .error _ => cap panel
          | .ok back =>
            let lower := returnFloor panel speed ticks deadline m back
            if speed < lower then lower
            else (layout.minimumSpeed panel out.state start (ticks+deadline)).getD (cap panel)
        else 0
      if speed < next then next else
        let v := layout.scrollView panel out.state
        through speed ticks m out.state deadline (v.clamp start) (v.clamp finish) rest

private theorem through_le (speed ticks : Nat) (m : ScrollMotion) (focus : S × I)
    (elapsed : Nat) (start finish offset : Point2) (rest : List (ScrollInput K))
    (s : Nat) (le : speed ≤ s)
    (a : CameraRig.travel offset start ≤ (ticks+elapsed)*s)
    (b : CameraRig.travel offset finish ≤ elapsed*s + (m.distance - ticks*s))
    (pass : layout.passesFrom panel s ui focus offset rest) :
    layout.through panel ui speed ticks m focus elapsed start finish rest ≤ s := by
  induction rest generalizing focus elapsed start finish offset with
  | nil => exact Nat.zero_le _
  | cons input rest ih =>
    rw [through]
    rw [passesFrom] at pass
    cases step : ui.step focus input.key <;> rw [step] at pass
    · contradiction
    rename_i out
    dsimp only at pass ⊢
    split at pass
    · contradiction
    rename_i clean
    have continueBound := ih out.state (elapsed+input.ticks)
        ((layout.scrollView panel out.state).clamp start)
        ((layout.scrollView panel out.state).clamp finish) _ (by
          have := layout.advance_bound panel s out.state offset start input
          rw [← Nat.add_assoc,Nat.add_mul]
          omega) (by
          have := layout.advance_bound panel s out.state offset finish input
          rw [Nat.add_mul]
          omega) pass
    by_cases req : input.required
    · rw [ite_eq_left req]
      have clear : layout.CanArrive panel out.state offset s input.ticks :=
        (layout.advance_ok panel s _ _ input).mp (by simpa using clean) req
      obtain ⟨back,eq,bound⟩ := layout.motion_bound panel out.state finish clear
      rw [eq]
      dsimp only
      by_cases jump : speed < returnFloor panel speed ticks (elapsed+input.ticks) m back
      · simp only [jump,↓reduceIte]
        apply returnFloor_le panel _ _ _ _ _ _ le
        rw [Nat.add_mul]
        omega
      · simp only [jump,↓reduceIte]
        split
        · obtain ⟨first,ok,dist⟩ := layout.motion_bound panel out.state start clear
          have possible := (layout.motion_iff panel out.state start s (ticks+(elapsed+input.ticks))).mp
            ⟨first,ok,by rw [← Nat.add_assoc,Nat.add_mul]; omega⟩
          obtain ⟨n,hit,low⟩ := (layout.minimumSpeed_iff _ _ _ _ _).mpr possible
          rw [hit]
          exact low
        · exact continueBound
    · simpa [req] using continueBound

private def lookAhead (speed ticks : Nat) (focus : S × I) (m : ScrollMotion)
    (rest : List (ScrollInput K)) :=
  layout.through panel ui speed ticks m focus 0 m.start m.finish rest

private theorem lookAhead_le (speed ticks : Nat) (focus : S × I) (m : ScrollMotion)
    (rest : List (ScrollInput K)) (s : Nat) (le : speed ≤ s)
    (pass : layout.passesFrom panel s ui focus (m.atTick s ticks) rest) :
    layout.lookAhead panel ui speed ticks focus m rest ≤ s := by
  exact layout.through_le panel ui speed ticks m focus 0 m.start m.finish _ rest s le
    (m.travel_bound s ticks) (by simp [m.remaining]) pass

private def probe (speed : Nat) (focus : S × I) (offset : Point2) :
    List (ScrollInput K) → Option Nat
  | [] => some speed
  | input :: rest =>
    match ui.step focus input.key with
    | none => none
    | some out =>
      match layout.motion panel out.state offset with
      | .error _ => if input.required then none else
          probe speed out.state ((layout.scrollView panel out.state).clamp offset) rest
      | .ok m =>
        if input.ticks = 0 then
          if input.required && 0 < m.distance then none else probe speed out.state m.start rest
        else if m.distance ≤ input.ticks * speed then probe speed out.state m.finish rest
        else if input.required then m.ticks input.ticks
        else if layout.passesFrom panel speed ui out.state (m.atTick speed input.ticks) rest then
          some speed
        else some (max (speed+1) (min (cap panel)
          (layout.lookAhead panel ui speed input.ticks out.state m rest)))

private theorem probe_spec (speed : Nat) (bounded : speed ≤ cap panel)
    (focus : S × I) (offset : Point2) (path : List (ScrollInput K)) :
    Probe (fun s => layout.passesFrom panel s ui focus offset path) speed (cap panel)
      (layout.probe panel ui speed focus offset path) := by
  induction path generalizing focus offset with
  | nil => simp [Probe,passesFrom,probe,bounded]
  | cons input rest ih =>
    rw [probe]
    simp only [passesFrom]
    cases step : ui.step focus input.key with
    | none => simp [Probe]
    | some out =>
      dsimp only
      cases hm : layout.motion panel out.state offset with
      | error =>
        simp only [advance,hm]
        cases r : input.required
        · simpa using ih out.state ((layout.scrollView panel out.state).clamp offset)
        · simp [Probe]
      | ok m =>
        simp only [advance,hm]
        have dist := layout.distance_bound panel hm
        by_cases zero : input.ticks = 0
        · by_cases bad : input.required ∧ 0 < m.distance
          · simp [Probe,zero,bad.1,bad.2]
          · simpa [zero,ScrollMotion.atTick_zero,bad] using ih out.state m.start
        have pos := Nat.pos_of_ne_zero zero
        by_cases fast : m.distance ≤ input.ticks * speed
        · have tail := ih out.state m.finish
          simp only [zero,fast,↓reduceIte]
          have same (s : Nat) (le : speed ≤ s) :
              (if (if input.required && input.ticks * s < m.distance then
                some (ScrollFault.late (m.ticks s)) else none).isSome then false
              else layout.passesFrom panel s ui out.state (m.atTick s input.ticks) rest) =
              layout.passesFrom panel s ui out.state m.finish rest := by
            have fit := Nat.le_trans fast (Nat.mul_le_mul_left input.ticks le)
            simp [Nat.not_lt.mpr fit,(m.atTick_finish _ _).mpr fit]
          exact ⟨fun n eq => ⟨(tail.1 n eq).1,(tail.1 n eq).2.1,fun e =>
            (same speed (Nat.le_refl _)).trans ((tail.1 n eq).2.2 e)⟩,
            fun s le yes => tail.2 s le ((same s le).symm.trans yes)⟩
        have small : speed < cap panel := by
          have := Nat.le_mul_of_pos_left speed pos
          omega
        cases r : input.required
        · simp only [zero,fast,↓reduceIte,Bool.false_and,Option.isSome_none,Bool.false_eq_true]
          split
          · rename_i pass
            simp [Probe,pass,bounded]
            exact fun _ le _ => le
          · rename_i fail
            simp only [Probe,Option.some.injEq]
            constructor
            · rintro _ rfl
              exact ⟨by omega,by omega,by omega⟩
            · intro s le yes
              have jump := layout.lookAhead_le panel ui speed input.ticks out.state m rest s le yes
              have lt : speed < s := by
                by_cases eq : speed = s
                · subst s
                  contradiction
                omega
              exact ⟨_,rfl,by omega⟩
        · simp only [zero,fast,↓reduceIte,Bool.true_and,decide_eq_true_eq]
          have existsRate := (m.ticks_iff input.ticks (cap panel)).mpr
            (Nat.le_trans dist (Nat.le_mul_of_pos_right _ pos))
          obtain ⟨n,eq,le⟩ := existsRate
          have higher : speed < n := by
            apply Nat.lt_of_not_ge
            intro low
            apply fast
            rw [Nat.mul_comm]
            exact (m.ticks_iff _ _).mp ⟨n,eq,low⟩
          refine ⟨fun k e => by rw [eq] at e; cases e; exact ⟨by omega,le,by omega⟩,?_⟩
          intro s _ pass
          refine ⟨n,eq,?_⟩
          have fit : m.distance ≤ s * input.ticks := by
            rw [Nat.mul_comm]
            apply Nat.le_of_not_gt
            intro miss
            simp [miss] at pass
          obtain ⟨k,e,b⟩ := (m.ticks_iff _ _).mpr fit
          rw [eq] at e
          cases e
          exact b

variable (initial : Point2)

private def collect (speed : Nat) : List (List (ScrollInput K)) → Option Nat
  | [] => some speed
  | path :: rest => do
    let n ← layout.probe panel ui speed ui.initial
      ((layout.scrollView panel ui.initial).clamp initial) path
    let m ← collect speed rest
    return max n m

/-- Each recording starts from the same controller state and initial offset.
Rejected keys and missed required displays both disqualify a speed. -/
def PassesAll (paths : List (List (ScrollInput K))) (speed : Nat) : Prop :=
  ∀ path ∈ paths, layout.firstFault panel speed ui initial path = none

private theorem collect_spec (paths : List (List (ScrollInput K))) (speed : Nat)
    (bounded : speed ≤ cap panel) :
    Probe (layout.PassesAll panel ui initial paths) speed (cap panel)
      (layout.collect panel ui initial speed paths) := by
  induction paths with
  | nil => simp [collect,Probe,PassesAll,bounded]
  | cons path rest ih =>
    have head := layout.probe_spec panel ui speed bounded ui.initial
      ((layout.scrollView panel ui.initial).clamp initial) path
    rw [collect]
    constructor
    · intro n eq
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at eq
      obtain ⟨a,ea,b,eb,rfl⟩ := eq
      obtain ⟨al,ah,yes⟩ := head.1 _ ea
      obtain ⟨bl,bh,ok⟩ := ih.1 _ eb
      refine ⟨by omega,by omega,fun same => ?_⟩
      rw [PassesAll,List.forall_mem_cons]
      exact ⟨(layout.firstFault_none _ _ _ _ _).mpr (yes (by omega)),ok (by omega)⟩
    · intro s le passes
      rw [PassesAll,List.forall_mem_cons] at passes
      obtain ⟨a,ea,al⟩ := head.2 s le ((layout.firstFault_none _ _ _ _ _).mp passes.1)
      obtain ⟨b,eb,bl⟩ := ih.2 s le passes.2
      exact ⟨max a b,by simp [ea,eb],by omega⟩

variable (paths : List (List (ScrollInput K)))

private def searchSpeed (speed : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 =>
    match layout.collect panel ui initial speed paths with
    | none => none
    | some next => if next = speed then some speed else searchSpeed next fuel

private theorem searchSpeed_spec (speed fuel : Nat)
    (bounded : speed ≤ cap panel) (enough : cap panel < speed+fuel) :
    match layout.searchSpeed panel ui initial paths speed fuel with
    | none => ∀ s, speed ≤ s → ¬layout.PassesAll panel ui initial paths s
    | some n => layout.PassesAll panel ui initial paths n ∧
        ∀ s, speed ≤ s → layout.PassesAll panel ui initial paths s → n ≤ s := by
  induction fuel generalizing speed with
  | zero => omega
  | succ fuel ih =>
    have proof := layout.collect_spec panel ui initial paths speed bounded
    rw [searchSpeed]
    cases hit : layout.collect panel ui initial speed paths with
    | none =>
      intro s le pass
      obtain ⟨_,eq,_⟩ := proof.2 _ le pass
      simp [hit] at eq
    | some next =>
      obtain ⟨lo,hi,ok⟩ := proof.1 _ hit
      dsimp only
      by_cases same : next = speed <;> simp only [same,↓reduceIte]
      · subst next
        exact ⟨ok rfl,fun _ le _ => le⟩
      · have skip (s) (le : speed ≤ s) (pass : layout.PassesAll panel ui initial paths s) :
            next ≤ s := by
          obtain ⟨n,eq,b⟩ := proof.2 _ le pass
          rw [hit] at eq
          cases eq
          exact b
        have tail := ih next hi (by omega)
        cases e : layout.searchSpeed panel ui initial paths next fuel <;> rw [e] at tail
        · exact fun s le pass => tail s (skip s le pass) pass
        · exact ⟨tail.1,fun s le pass => tail.2 s (skip s le pass) pass⟩

/-- Least nonnegative integer speed that passes every recording. Interrupted
motion can make a faster setting fail even when a slower one passes. -/
def fitSpeed : Option Nat :=
  layout.searchSpeed panel ui initial paths 0 (cap panel + 1)

theorem fitSpeed_spec :
    match layout.fitSpeed panel ui initial paths with
    | none => ∀ s, ¬layout.PassesAll panel ui initial paths s
    | some n => layout.PassesAll panel ui initial paths n ∧
        ∀ s, layout.PassesAll panel ui initial paths s → n ≤ s := by
  have proof := layout.searchSpeed_spec panel ui initial paths 0 (cap panel + 1)
    (Nat.zero_le _) (by omega)
  unfold fitSpeed
  cases h : layout.searchSpeed panel ui initial paths 0 (cap panel + 1) <;> rw [h] at proof
  · exact fun s => proof s (Nat.zero_le _)
  · exact ⟨proof.1,fun s => proof.2 s (Nat.zero_le _)⟩

end Gamelib.FocusScroll
