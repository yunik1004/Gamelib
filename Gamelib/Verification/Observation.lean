import Gamelib.Verification.Reachability
import Gamelib.Verification.SignalRoute

namespace Gamelib

/-- Project the state and ordered signals of a game into a shared observation format. -/
structure Observation (S E V W : Type) where
  state : S → V
  event : E → List W

namespace Observation
variable {S T A E F V W : Type} (left : Observation S E V W) (right : Observation T F V W)
  (first : System S A E) (second : System T A F)

def read (out : Change S E) : V × List W :=
  (left.state out.state,out.signals.flatMap left.event)

/-- Record one entry per accepted input, stopping at the first rejection. -/
def steps (s : S) : List A → List (V × List W)
  | [] => []
  | a :: rest =>
    match first.step s a with
    | none => []
    | some out => left.read out :: steps out.state rest

def record (path : List A) :=
  (left.state first.initial,left.steps first first.initial path)

section Reconstruction
variable (view : Observation S E V W) (game : System S A E)

/-- Emit one state and signal list per accepted input, including silent steps. -/
def frames : System S A (V × List W) where
  initial := game.initial
  step s a := (game.step s a).map fun c => ⟨c.state,[view.read c]⟩

theorem frames_runFrom (s : S) (xs : List A) :
    (view.frames game).runFrom s xs =
      (game.runFrom s xs).map fun c => ⟨c.state,view.steps game s xs⟩ := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [System.runFrom,System.runFrom,steps]
    have step : (view.frames game).step s a =
        (game.step s a).map (fun c => ⟨c.state,[view.read c]⟩) := rfl
    rw [step]
    cases h : game.step s a with
    | none => simp
    | some c =>
      cases tail : game.runFrom c.state xs <;> simp [ih,tail]

/-- Reject the entire recording when an input fails. Use record to inspect
the accepted prefix of a failing path. -/
def capture (xs : List A) : Option (V × List (V × List W)) :=
  ((view.frames game).replay xs).map fun c => (view.state game.initial,c.signals)

theorem capture_eq (xs : List A) :
    view.capture game xs = (game.replay xs).map (fun _ => view.record game xs) := by
  unfold capture System.replay
  rw [frames_runFrom]
  simp [frames,record,Function.comp_def]

theorem capture_length {xs : List A} {target : V × List (V × List W)}
    (ok : view.capture game xs = some target) : target.2.length = xs.length := by
  rw [capture_eq] at ok
  obtain ⟨c,run,rfl⟩ := Option.map_eq_some_iff.mp ok
  have len (s : S) (path : List A) (out : Change S E) (hit : game.runFrom s path = some out) :
      (view.steps game s path).length = path.length := by
    induction path generalizing s out with
    | nil => rfl
    | cons a rest ih =>
      cases step : game.step s a with
      | none => simp [System.runFrom,step] at hit
      | some next =>
        cases tail : game.runFrom next.state rest with
        | none => simp [System.runFrom,step,tail] at hit
        | some last => simp [steps,step,ih _ last tail]
  exact len game.initial xs c run

variable [BEq S] [Hashable S] [DecidableEq A] [DecidableEq V] [DecidableEq W]

/-- Reconstruct inputs from an observed recording. The source and target
games may use different action types. Each accepted input consumes one frame. -/
def reproduce (actions : List A) (target : V × List (V × List W)) : RouteResult A :=
  if view.state game.initial = target.1 then
    match (view.frames game).signalRoute target.2 actions target.2.length (fun _ => true) with
    | .cutoff => .unreachable
    | result => result
  else .unreachable

theorem reproduce_spec [LawfulBEq S] (actions : List A) (target : V × List (V × List W)) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧ view.capture game path = some target)
      target.2.length (view.reproduce game actions target) := by
  unfold reproduce
  split
  · rename_i same
    have cert := (view.frames game).signalRoute_spec target.2 actions target.2.length (fun _ => true)
    have matched := cert.transfer (q := fun path =>
        (∀ a ∈ path, a ∈ actions) ∧ view.capture game path = some target) (by
      intro path
      unfold capture
      cases h : (view.frames game).replay path <;> simp [same,Prod.ext_iff])
    cases h : (view.frames game).signalRoute target.2 actions target.2.length (fun _ => true) <;>
      rw [h] at matched
    case cutoff =>
      intro path hit
      exact (Nat.ne_of_lt (matched path hit)) (view.capture_length game hit.2)
    all_goals exact matched
  · rename_i diff
    rintro path ⟨_,run⟩
    obtain ⟨out,_,eq⟩ := Option.map_eq_some_iff.mp run
    exact diff (congrArg Prod.fst eq)

theorem reproduce_found [LawfulBEq S] {actions path : List A} {target : V × List (V × List W)}
    (found : view.reproduce game actions target = .found path) :
    (∀ a ∈ path, a ∈ actions) ∧ path.length = target.2.length ∧
    (game.replay path).isSome ∧ view.record game path = target := by
  have spec := view.reproduce_spec game actions target
  rw [found] at spec
  obtain ⟨⟨allowed,ok⟩,_,_⟩ := spec
  have len := view.capture_length game ok
  rw [capture_eq] at ok
  obtain ⟨out,run,same⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨allowed,len.symm,by simp [run],same⟩

inductive Reconstruction (A : Type) where
  | impossible
  | unique (path : List A)
  | ambiguous (first second : List A)
  | invalidCertificate
  deriving DecidableEq, Repr

private def alternative (actions : List A) (target : V × List (V × List W)) (path : List A) :=
  ((view.frames game).markPath path).signalRoute target.2 actions target.2.length
    (fun x => x.2 != some path.length)

/-- Classify the input lists that reproduce the entire recording.
Two different inputs can produce the same frame and reach the same state. -/
def classifyRecording (actions : List A) (target : V × List (V × List W)) : Reconstruction A :=
  match view.reproduce game actions target with
  | .unreachable => .impossible
  | .found first =>
    match view.alternative game actions target first with
    | .found second => .ambiguous first second
    | .unreachable | .cutoff => .unique first
    | .invalidCertificate => .invalidCertificate
  | _ => .invalidCertificate

omit [BEq S] [Hashable S] [DecidableEq A] [DecidableEq V] [DecidableEq W] in
def Reproduces (actions : List A) (target : V × List (V × List W)) (path : List A) : Prop :=
  (∀ a ∈ path, a ∈ actions) ∧ view.capture game path = some target

def ReconstructionSpec (actions : List A) (target : V × List (V × List W)) : Reconstruction A → Prop
  | .impossible => ∀ path, ¬ view.Reproduces game actions target path
  | .unique path => view.Reproduces game actions target path ∧
      ∀ other, view.Reproduces game actions target other → other = path
  | .ambiguous first second => view.Reproduces game actions target first ∧
      view.Reproduces game actions target second ∧ second ≠ first
  | .invalidCertificate => True

variable [LawfulBEq S]

private theorem alternative_spec (actions : List A) (target : V × List (V × List W))
    (first : List A) (hit : view.Reproduces game actions target first) :
    RouteResult.Spec (fun path => view.Reproduces game actions target path ∧ path ≠ first)
      target.2.length (view.alternative game actions target first) := by
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp hit.2
  have initial : view.state game.initial = target.1 := congrArg Prod.fst eq
  apply (((view.frames game).markPath first).signalRoute_spec target.2 actions target.2.length
    (fun x => x.2 != some first.length)).transfer
  intro path
  obtain ⟨pos,same,run⟩ := (view.frames game).markPath_replay first path
  unfold Reproduces capture
  rw [run]
  cases (view.frames game).replay path <;> simp [initial,same,Prod.ext_iff,and_assoc]

theorem classifyRecording_spec (actions : List A) (target : V × List (V × List W)) :
    view.ReconstructionSpec game actions target (view.classifyRecording game actions target) := by
  unfold classifyRecording
  have cert := view.reproduce_spec game actions target
  cases h : view.reproduce game actions target <;> rw [h] at cert
  case unreachable => exact cert
  case invalidCertificate => trivial
  case cutoff => trivial
  case found first =>
    simp only
    have alt := view.alternative_spec game actions target first cert.1
    cases other : view.alternative game actions target first <;> rw [other] at alt
    case found => exact ⟨cert.1,alt.1⟩
    case unreachable =>
      exact ⟨cert.1,fun xs ok => by
        apply Classical.byContradiction
        intro diff
        exact alt xs ⟨ok,diff⟩⟩
    case cutoff =>
      refine ⟨cert.1,?_⟩
      intro xs ok
      apply Classical.byContradiction
      intro diff
      exact (Nat.ne_of_lt (alt xs ⟨ok,diff⟩)) (view.capture_length game ok.2)
    case invalidCertificate => trivial

end Reconstruction

variable [DecidableEq V] [DecidableEq W]

/-- A missing outcome means that game rejected the input. Step indices start at one. -/
inductive Difference (A V W : Type) where
  | initial (before after : V)
  | step (index : Nat) (action : A) (before after : Option (V × List W))
  deriving Repr, DecidableEq

def Difference.index : Difference A V W → Nat
  | .initial .. => 0
  | .step n .. => n

private def scan (s : S) (t : T) (offset : Nat) : List A → Option (Difference A V W)
  | [] => none
  | a :: rest =>
    match first.step s a, second.step t a with
    | none, none => none
    | some x, none => some (.step (offset+1) a (some (left.read x)) none)
    | none, some y => some (.step (offset+1) a none (some (right.read y)))
    | some x, some y =>
      let u := left.read x
      let v := right.read y
      if u = v then scan x.state y.state (offset+1) rest
      else some (.step (offset+1) a (some u) (some v))

/-- Compare a recording in one pass without storing the history of either game. -/
def diagnose (path : List A) :=
  let x := left.state first.initial
  let y := right.state second.initial
  if x = y then left.scan right first second first.initial second.initial 0 path
  else some (.initial x y)

private def StepSpec (path : List A) (xs ys : List (V × List W)) (offset : Nat) :
    Option (Difference A V W) → Prop
  | none => xs = ys
  | some (.initial ..) => False
  | some (.step i a u v) =>
    ∃ n, i = offset + n + 1 ∧ path[n]? = some a ∧ xs.take n = ys.take n ∧
      xs[n]? = u ∧ ys[n]? = v ∧ u ≠ v

private theorem scan_spec (s : S) (t : T) (offset : Nat) (path : List A) :
    StepSpec path (left.steps first s path) (right.steps second t path) offset
      (left.scan right first second s t offset path) := by
  induction path generalizing s t offset with
  | nil => rfl
  | cons a rest ih =>
    rw [scan,steps,steps]
    cases x : first.step s a <;> cases y : second.step t a
    · rfl
    · exact ⟨0,rfl,rfl,rfl,rfl,rfl,by simp⟩
    · exact ⟨0,rfl,rfl,rfl,rfl,rfl,by simp⟩
    rename_i out next
    dsimp only
    split
    · rename_i same
      have tail := ih out.state next.state (offset+1)
      cases h : left.scan right first second out.state next.state (offset+1) rest <;>
        rw [h] at tail
      case none => rw [same]; exact congrArg (List.cons _) tail
      case some d =>
        cases d with
        | initial => contradiction
        | step i b u v =>
          obtain ⟨n,idx,act,prev,l,r,ne⟩ := tail
          exact ⟨n+1,by omega,act,by simp [same,prev],l,r,ne⟩
    · rename_i ne
      exact ⟨0,rfl,rfl,rfl,rfl,rfl,by simpa using ne⟩

/-- The observations agree up to the reported input. Both outcomes come from the
corresponding position in the actual recordings. -/
theorem diagnose_sound (path : List A) :
    let x := left.record first path
    let y := right.record second path
    match left.diagnose right first second path with
    | none => x = y
    | some (.initial u v) => x.1 = u ∧ y.1 = v ∧ u ≠ v
    | some (.step i a u v) =>
      x.1 = y.1 ∧ ∃ n, i = n+1 ∧ path[n]? = some a ∧ x.2.take n = y.2.take n ∧
        x.2[n]? = u ∧ y.2[n]? = v ∧ u ≠ v := by
  simp only [record,diagnose]
  by_cases same : left.state first.initial = right.state second.initial
  · rw [ite_eq_left same]
    have spec := left.scan_spec right first second first.initial second.initial 0 path
    cases h : left.scan right first second first.initial second.initial 0 path <;> rw [h] at spec
    case none => exact Prod.ext same spec
    case some d =>
      cases d with
      | initial => contradiction
      | step => exact ⟨same,by simpa [StepSpec] using spec⟩
  · rw [ite_eq_right same]; exact ⟨rfl,rfl,same⟩

theorem diagnose_iff (path : List A) :
    left.diagnose right first second path = none ↔
      left.record first path = right.record second path := by
  have cert := left.diagnose_sound right first second path
  cases h : left.diagnose right first second path <;> rw [h] at cert
  case none => exact iff_of_true rfl cert
  case some d =>
    apply iff_of_false (by simp)
    intro eq
    cases d with
    | initial =>
      obtain ⟨l,r,ne⟩ := cert
      exact ne (l.symm.trans ((congrArg Prod.fst eq).trans r))
    | step =>
      obtain ⟨_,n,_,_,_,l,r,ne⟩ := cert
      exact ne (l.symm.trans ((congrArg (fun p => p.2[n]?) eq).trans r))

omit [DecidableEq V] [DecidableEq W] in
theorem steps_take (s : S) (path : List A) (n : Nat) :
    left.steps first s (path.take n) = (left.steps first s path).take n := by
  induction path generalizing s n with
  | nil => simp [steps]
  | cons a rest ih =>
    cases n with
    | zero => simp [steps]
    | succ n => cases h : first.step s a <;> simp [steps,h,ih]

/-- A prefix distinguishes the games exactly when it reaches the reported position. -/
theorem diagnose_first {path : List A} {d : Difference A V W}
    (hit : left.diagnose right first second path = some d) :
    d.index ≤ path.length ∧ ∀ k,
      left.record first (path.take k) ≠ right.record second (path.take k) ↔ d.index ≤ k := by
  have cert := left.diagnose_sound right first second path
  rw [hit] at cert
  cases d with
  | initial =>
    obtain ⟨l,r,ne⟩ := cert
    have diff : left.state first.initial ≠ right.state second.initial :=
      fun eq => ne (l.symm.trans (eq.trans r))
    simp [Difference.index,record,diff]
  | step i a u v =>
    obtain ⟨same,n,rfl,act,prev,l,r,ne⟩ := cert
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp act
    refine ⟨lt,fun k => ?_⟩
    dsimp only [record] at same prev l r
    simp only [record,steps_take,Prod.mk.injEq,same,true_and,Difference.index,ne_eq]
    by_cases hk : n < k
    · refine iff_of_true ?_ hk
      intro eq
      have g := congrArg (fun (xs : List (V × List W)) => xs[n]?) eq
      simp only [List.getElem?_take_of_lt hk,l,r] at g
      exact ne g
    · have eq := congrArg (List.take k) prev
      simp only [List.take_take,Nat.min_eq_left (Nat.le_of_not_lt hk)] at eq
      exact iff_of_false (fun neq => neq eq) hk

-- None marks a disagreement. Keep it through every suffix so a later rejection
-- cannot hide an earlier difference.
private def comparison : System (Option (S × T)) A Empty where
  initial := if left.state first.initial = right.state second.initial then
    some (first.initial,second.initial) else none
  step p a :=
    match p with
    | none => some ⟨none,[]⟩
    | some (s,t) =>
      match first.step s a, second.step t a with
      | none, none => none
      | some x, some y =>
        if left.read x = right.read y then some ⟨some (x.state,y.state),[]⟩
        else some ⟨none,[]⟩
      | _, _ => some ⟨none,[]⟩

private theorem mismatch (path : List A) :
    (left.comparison right first second).endpoint none path = some none := by
  induction path with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem detects (s : S) (t : T) (path : List A) :
    (left.comparison right first second).endpoint (some (s,t)) path = some none ↔
      left.steps first s path ≠ right.steps second t path := by
  induction path generalizing s t with
  | nil => simp [System.endpoint,steps]
  | cons a rest ih =>
    have miss := left.mismatch right first second rest
    rw [System.endpoint,steps,steps]
    cases l : first.step s a <;> cases r : second.step t a <;>
      simp [comparison,l,r] at miss ih ⊢
    all_goals try exact miss
    rename_i x y
    by_cases eq : left.read x = right.read y
    · simpa [eq] using ih x.state y.state
    · simpa [eq] using miss

private theorem detects_record (path : List A) :
    (left.comparison right first second).endpoint
      (left.comparison right first second).initial path = some none ↔
      left.record first path ≠ right.record second path := by
  unfold record
  by_cases same : left.state first.initial = right.state second.initial
  · have h := left.detects right first second first.initial second.initial path
    simpa [comparison,same] using h
  · have h := left.mismatch right first second path
    simpa [comparison,same] using h

variable [DecidableEq S] [Hashable S] [DecidableEq T] [Hashable T] [DecidableEq A]

/-- Return a shortest input distinguishing two games, including empty input when initial
observations differ. Explore pairs of underlying states even if their projections agree. -/
def findDifference (actions : List A) (limit : Nat) :=
  (left.comparison right first second).findRoute actions limit Option.isNone

theorem findDifference_sound {actions : List A} {limit : Nat} {result : RouteResult A}
    (hit : left.findDifference right first second actions limit = result) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      left.record first path ≠ right.record second path) limit result := by
  have cert := (left.comparison right first second).findRoute_sound (actions := actions)
    (goal := Option.isNone) (limit := limit) hit
  apply RouteResult.Spec.transfer cert
  intro path
  unfold System.Reaches
  rw [← left.detects_record right first second path,System.endpoint_eq]
  simp [System.replay,Option.map_eq_some_iff]

/-- A shortest witness ends at its first difference. -/
theorem findDifference_diagnose {actions : List A} {limit : Nat} {path : List A}
    (hit : left.findDifference right first second actions limit = .found path) :
    ∃ d, left.diagnose right first second path = some d ∧ d.index = path.length := by
  obtain ⟨⟨allowed,diff⟩,_,shortest⟩ := left.findDifference_sound right first second hit
  cases h : left.diagnose right first second path with
  | none => exact (diff ((left.diagnose_iff right first second path).mp h)).elim
  | some d =>
    obtain ⟨bound,prefixes⟩ := left.diagnose_first right first second h
    have le := shortest (path.take d.index)
      ⟨fun a mem => allowed a (List.mem_of_mem_take mem),(prefixes _).mpr (Nat.le_refl _)⟩
    exact ⟨d,rfl,Nat.le_antisymm bound (Nat.le_trans le (List.length_take_le _ _))⟩

/-- Exhaustive agreement covers recordings of every length over the supplied inputs. -/
theorem equal_of_unreachable {actions : List A} {limit : Nat}
    (hit : left.findDifference right first second actions limit = .unreachable)
    {path : List A} (allowed : ∀ a ∈ path, a ∈ actions) :
    left.record first path = right.record second path := by
  have cert := left.findDifference_sound right first second hit
  exact Classical.byContradiction fun diff => cert path ⟨allowed,diff⟩

end Observation

/-- A shortest failing attempt. The setup contains only accepted inputs that
passed the check. The final input contributes one more step to the search depth.
An accepted failure carries only that step's signals. -/
inductive InputReport (S A E D : Type) where
  | rejected (setup : List A) (before : S) (action : A) (issue : D)
  | failed (setup : List A) (before : S) (action : A) (after : S) (signals : List E) (issue : D)
  | unreachable
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

/-- Recover the original search result, including the failing attempt. -/
def InputReport.route {S A E D : Type} : InputReport S A E D → RouteResult A
  | .rejected setup _ a _ | .failed setup _ a _ _ _ => .found (setup ++ [a])
  | .unreachable => .unreachable
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

end Gamelib

namespace Gamelib.System
variable {S A E D : Type} (m : System S A E)
  (issue : S → A → Option (Change S E) → Option D)

/-- Inspect each attempted input, including the first rejection. A rejection
ends the recording even when the rule allows it. -/
def firstInputIssue (s : S) : List A → Option D
  | [] => none
  | a :: rest =>
    let result := m.step s a
    match issue s a result with
    | some d => some d
    | none => result.bind fun out => firstInputIssue out.state rest

-- None records a detected issue. Keep it absorbing so a suffix cannot hide
-- an earlier failure. A rejection without an issue stops the search branch.
private def monitorInputs : System (Option S) A Unit :=
  ⟨some m.initial,fun current a =>
    match current with
    | none => some ⟨none,[]⟩
    | some s =>
      let result := m.step s a
      if (issue s a result).isSome then some ⟨none,[]⟩
      else result.map fun out => ⟨some out.state,[]⟩⟩

private theorem monitor_failed (path : List A) :
    (m.monitorInputs issue).endpoint none path = some none := by
  induction path with
  | nil => rfl
  | cons a rest ih => exact ih

private theorem monitor_iff (s : S) (path : List A) :
    (m.monitorInputs issue).endpoint (some s) path = some none ↔
      (m.firstInputIssue issue s path).isSome := by
  induction path generalizing s with
  | nil => simp [endpoint,firstInputIssue]
  | cons a rest ih =>
    rw [endpoint,firstInputIssue]
    cases h : issue s a (m.step s a) with
    | some d =>
      have step : (m.monitorInputs issue).step (some s) a = some ⟨none,[]⟩ := by
        simp [monitorInputs,h]
      simp [step,monitor_failed]
    | none =>
      cases run : m.step s a with
      | none =>
        have step : (m.monitorInputs issue).step (some s) a = none := by
          rw [run] at h
          simp [monitorInputs,run,h]
        simp [step]
      | some out =>
        have step : (m.monitorInputs issue).step (some s) a = some ⟨some out.state,[]⟩ := by
          rw [run] at h
          simp [monitorInputs,run,h]
        simp [step,ih]

/-- Find a shortest failing input sequence. The limit includes the last input,
which may be rejected. Diagnostics need no equality or hashing instance. -/
def findInputIssue [DecidableEq S] [Hashable S] [DecidableEq A]
    (actions : List A) (limit : Nat) : RouteResult A :=
  (m.monitorInputs issue).findRoute actions limit Option.isNone

/-- Changing diagnostic payloads preserves the exact search result, including
tie order, when every attempted input has the same failure status. -/
theorem findInputIssue_congr [DecidableEq S] [Hashable S] [DecidableEq A]
    {F : Type} (other : S → A → Option (Change S E) → Option F)
    (agree : ∀ s a, (issue s a (m.step s a)).isSome = (other s a (m.step s a)).isSome)
    (actions : List A) (limit : Nat) :
    m.findInputIssue issue actions limit = m.findInputIssue other actions limit := by
  have same : m.monitorInputs issue = m.monitorInputs other := by
    unfold monitorInputs
    congr 1
    funext x a
    cases x <;> simp [agree]
  simp only [findInputIssue,same]

theorem findInputIssue_sound [DecidableEq S] [Hashable S] [DecidableEq A]
    (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      (m.firstInputIssue issue m.initial path).isSome)
      limit (m.findInputIssue issue actions limit) := by
  apply RouteResult.Spec.transfer ((m.monitorInputs issue).findRoute_sound rfl)
  intro path
  unfold Reaches
  rw [← m.monitor_iff issue m.initial path,endpoint_eq]
  simp [replay,Option.map_eq_some_iff,show (m.monitorInputs issue).initial = some m.initial from rfl]

section LocalAttempts
variable (choices : S → List A)

private def attempts : Option S → List A
  | some s => choices s
  | none => []

-- The monitor has no choices after a fault, so its permitted paths cannot
-- contain inputs after the first fault. A clean rejection stops both runs.
private theorem monitor_permitted (s : S) (setup : List A) (a : A) :
    (m.monitorInputs issue).Permitted (attempts choices) (some s) (setup ++ [a]) ↔
      m.Permitted choices s (setup ++ [a]) ∧ m.firstInputIssue issue s setup = none := by
  induction setup generalizing s with
  | nil => simp [Permitted,attempts,firstInputIssue]
  | cons b rest ih =>
    simp only [List.cons_append,Permitted,firstInputIssue,attempts]
    cases st : m.step s b with
    | none =>
      cases chk : issue s b none with
      | none => simp [monitorInputs,st,chk]
      | some d =>
        cases rest <;> simp [monitorInputs,st,chk,Permitted,attempts]
    | some c =>
      cases chk : issue s b (some c) with
      | none =>
        have step : (m.monitorInputs issue).step (some s) b = some ⟨some c.state,[]⟩ := by
          simp [monitorInputs,st,chk]
        simp [step,ih,and_assoc]
      | some d =>
        cases rest <;> simp [monitorInputs,st,chk,Permitted,attempts]

/-- Search inputs offered at each state. Include disallowed attempts in the
choice list when checking how the game responds to them. A rejection ends the
branch. The depth counts the failing attempt. -/
def findInputIssueBy [DecidableEq S] [Hashable S] [DecidableEq A] (limit : Nat) : RouteResult A :=
  (m.monitorInputs issue).findRouteBy (attempts choices) limit Option.isNone

/-- The last attempt is the first fault, and every attempted input belongs to
the list for its source state. Exclusion bounds concern only those paths. -/
theorem findInputIssueBy_sound [DecidableEq S] [Hashable S] [DecidableEq A] (limit : Nat) :
    RouteResult.Spec (fun path => m.Permitted choices m.initial path ∧
      m.firstInputIssue issue m.initial path.dropLast = none ∧
      (m.firstInputIssue issue m.initial path).isSome)
      limit (m.findInputIssueBy issue choices limit) := by
  apply RouteResult.Spec.transfer ((m.monitorInputs issue).findRouteBy_sound rfl)
  intro path
  unfold ReachesBy
  rw [← m.monitor_iff issue m.initial path,endpoint_eq]
  have start : (m.monitorInputs issue).initial = some m.initial := rfl
  rw [← List.reverse_reverse path]
  cases path.reverse with
  | nil => simp [replay,start,runFrom]
  | cons a setup =>
    simp [List.reverse_cons,start,m.monitor_permitted,replay,Option.map_eq_some_iff,and_assoc]

end LocalAttempts

private theorem issue_prefix {s : S} {path : List A} {d : D}
    (hit : m.firstInputIssue issue s path = some d) :
    ∃ setup a rest out, path = setup ++ a :: rest ∧ m.runFrom s setup = some out ∧
      issue out.state a (m.step out.state a) = some d ∧
      m.firstInputIssue issue s (setup ++ [a]) = some d := by
  induction path generalizing s with
  | nil => contradiction
  | cons a rest ih =>
    rw [firstInputIssue] at hit
    cases check : issue s a (m.step s a) with
    | some found =>
      simp [check] at hit
      subst found
      exact ⟨[],a,rest,⟨s,[]⟩,rfl,rfl,check,by simp [firstInputIssue,check]⟩
    | none =>
      rw [check] at hit
      cases step : m.step s a with
      | none => simp [step] at hit
      | some c =>
        obtain ⟨setup,key,tail,out,rfl,run,reason,short⟩ := ih (s := c.state) (by simpa [step] using hit)
        rw [step] at check
        exact ⟨a::setup,key,tail,⟨out.state,c.signals ++ out.signals⟩,rfl,
          by simp [runFrom,step,run],reason,by simp [firstInputIssue,step,check,short]⟩

/-- The last input explains the diagnostic. Every earlier input replays. -/
theorem findInputIssue_last [DecidableEq S] [Hashable S] [DecidableEq A]
    {actions : List A} {limit : Nat} {path : List A}
    (found : m.findInputIssue issue actions limit = .found path) :
    ∃ setup a out d, path = setup ++ [a] ∧ m.replay setup = some out ∧
      issue out.state a (m.step out.state a) = some d ∧
      m.firstInputIssue issue m.initial path = some d := by
  have cert := m.findInputIssue_sound issue actions limit
  rw [found] at cert
  obtain ⟨⟨allowed,hit⟩,_,shortest⟩ := cert
  obtain ⟨d,diag⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨setup,a,rest,out,rfl,run,reason,short⟩ := m.issue_prefix issue diag
  have bound := shortest (setup ++ [a]) ⟨by
    intro k mem
    apply allowed
    simp at mem ⊢
    grind,by simp [short]⟩
  have empty : rest = [] := by simpa using bound
  subst rest
  exact ⟨setup,a,out,d,rfl,run,reason,diag⟩

/-- A clean prefix lets the final attempted input determine the diagnosis.
An earlier rejection leaves no endpoint and prevents the final attempt. -/
theorem firstInputIssue_append {s : S} {setup : List A}
    (clean : m.firstInputIssue issue s setup = none) (a : A) :
    m.firstInputIssue issue s (setup ++ [a]) =
      (m.endpoint s setup).bind fun t => issue t a (m.step t a) := by
  induction setup generalizing s with
  | nil =>
    simp [endpoint,firstInputIssue]
    cases issue s a (m.step s a) <;> simp
  | cons b rest ih =>
    cases step : m.step s b with
    | none =>
      cases h : issue s b none <;> simp [firstInputIssue,endpoint,step,h] at clean ⊢
    | some c =>
      cases h : issue s b (some c) <;> simp [firstInputIssue,endpoint,step,h] at clean ⊢
      exact ih clean

private def inputReport : RouteResult A → InputReport S A E D
  | .found path =>
    let setup := path.dropLast
    match path.getLast?, m.endpoint m.initial setup with
    | some a, some s =>
      let out := m.step s a
      match issue s a out with
      | some d =>
        match out with
        | none => .rejected setup s a d
        | some c => .failed setup s a c.state c.signals d
      | none => .invalidCertificate
    | _, _ => .invalidCertificate
  | .unreachable => .unreachable
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

section InputDiagnosis
variable [DecidableEq S] [Hashable S] [DecidableEq A] (actions : List A) (limit : Nat)

/-- Search for a shortest faulty attempt and recover the state immediately before
it. A rejected input is a failure only when the check returns a diagnostic. -/
def diagnoseInputIssue : InputReport S A E D :=
  m.inputReport issue (m.findInputIssue issue actions limit)

/-- The setup reaches the reported state without an earlier fault. The last
attempt produces the reported response and the first diagnostic on the trace. -/
def InputEvidence (setup : List A) (before : S) (a : A) (out : Option (Change S E)) (d : D) :
    Prop :=
  m.endpoint m.initial setup = some before ∧
    m.firstInputIssue issue m.initial setup = none ∧ m.step before a = out ∧
    issue before a out = some d ∧ m.firstInputIssue issue m.initial (setup ++ [a]) = some d

omit [DecidableEq S] [Hashable S] [DecidableEq A] in
private theorem inputReport_sound (result : RouteResult A)
    (valid : ∀ path, result = .found path →
      m.firstInputIssue issue m.initial path.dropLast = none ∧
      (m.firstInputIssue issue m.initial path).isSome) :
    let report := m.inputReport issue result
    report.route = result ∧
      match report with
      | .rejected setup s a d => m.InputEvidence issue setup s a none d
      | .failed setup s a t events d => m.InputEvidence issue setup s a (some ⟨t,events⟩) d
      | _ => True := by
  cases result with
  | found path =>
    obtain ⟨clean,hit⟩ := valid path rfl
    rw [← List.reverse_reverse path] at clean hit ⊢
    generalize path.reverse = xs at clean hit ⊢
    cases xs with
    | nil => simp [firstInputIssue] at hit
    | cons a rest =>
      simp only [List.reverse_cons,List.dropLast_concat] at clean hit ⊢
      obtain ⟨d,first⟩ := Option.isSome_iff_exists.mp hit
      have check := first
      rw [m.firstInputIssue_append issue clean] at check
      obtain ⟨s,reached,reason⟩ := Option.bind_eq_some_iff.mp check
      cases step : m.step s a <;> rw [step] at reason <;>
        simp [inputReport,List.getLast?_append,reached,step,reason,InputReport.route,
          InputEvidence,first,clean]
  | unreachable | cutoff | invalidCertificate => exact ⟨rfl,trivial⟩

/-- The report preserves the original path or exclusion status. Both failure
variants give exact evidence for the last attempt. -/
theorem diagnoseInputIssue_sound :
    let report := m.diagnoseInputIssue issue actions limit
    report.route = m.findInputIssue issue actions limit ∧
      match report with
      | .rejected setup s a d => m.InputEvidence issue setup s a none d
      | .failed setup s a t events d => m.InputEvidence issue setup s a (some ⟨t,events⟩) d
      | _ => True := by
  apply m.inputReport_sound
  intro path found
  obtain ⟨setup,a,_,_,rfl,_⟩ := m.findInputIssue_last issue found
  have spec := m.findInputIssue_sound issue actions limit
  rw [found] at spec
  obtain ⟨⟨listed,hit⟩,_,shortest⟩ := spec
  refine ⟨?_,hit⟩
  rw [List.dropLast_concat]
  cases h : m.firstInputIssue issue m.initial setup with
  | none => rfl
  | some earlier =>
    have le := shortest setup ⟨fun b hb => listed b (List.mem_append_left _ hb),by simp [h]⟩
    simp at le
    omega

theorem diagnoseInputIssue_route :
    (m.diagnoseInputIssue issue actions limit).route = m.findInputIssue issue actions limit :=
  (m.diagnoseInputIssue_sound issue actions limit).1

/-- Recover the last attempted input and its actual response under state-dependent
choices. Rejected attempts can carry diagnostics without emitting game signals. -/
def diagnoseInputIssueBy (choices : S → List A) (depth : Nat) : InputReport S A E D :=
  m.inputReport issue (m.findInputIssueBy issue choices depth)

theorem diagnoseInputIssueBy_sound (choices : S → List A) (depth : Nat) :
    let report := m.diagnoseInputIssueBy issue choices depth
    report.route = m.findInputIssueBy issue choices depth ∧
      match report with
      | .rejected setup s a d => m.InputEvidence issue setup s a none d
      | .failed setup s a t events d => m.InputEvidence issue setup s a (some ⟨t,events⟩) d
      | _ => True := by
  apply m.inputReport_sound
  intro path found
  have cert := m.findInputIssueBy_sound issue choices depth
  rw [found] at cert
  exact cert.1.2

theorem diagnoseInputIssueBy_route (choices : S → List A) (depth : Nat) :
    (m.diagnoseInputIssueBy issue choices depth).route = m.findInputIssueBy issue choices depth :=
  (m.diagnoseInputIssueBy_sound issue choices depth).1

end InputDiagnosis

section LocalCoverage
variable {choices : S → List A} {limit : Nat}

private theorem permitted_extend {path : List A} {s t : S}
    (permitted : m.Permitted choices s path) (run : m.endpoint s path = some t)
    {a : A} (listed : a ∈ choices t) : m.Permitted choices s (path ++ [a]) := by
  induction path generalizing s with
  | nil =>
    simp [endpoint] at run
    subst t
    simp [Permitted,listed]
  | cons b rest ih =>
    refine ⟨permitted.1,fun c st => ih (permitted.2 c st) ?_⟩
    simpa [endpoint,st] using run

variable [DecidableEq S] [Hashable S] [DecidableEq A]

/-- No listed trace within the certified bound reports an issue. A rejection
without an issue can still end the trace before all inputs have run. -/
theorem findInputIssueBy_clean {path : List A}
    (bound : (m.findInputIssueBy issue choices limit).ExcludesThrough limit path.length)
    (allowed : m.Permitted choices m.initial path) :
    m.firstInputIssue issue m.initial path = none := by
  cases h : m.firstInputIssue issue m.initial path with
  | none => rfl
  | some d =>
    have prev : m.firstInputIssue issue m.initial path.dropLast = none := by
      have shorter : path.dropLast.length < path.length := by
        cases path <;> simp [firstInputIssue] at h ⊢
      have cut : ∀ (xs ys : List A) s, m.Permitted choices s (xs ++ ys) →
          m.Permitted choices s xs := by
        intro xs ys
        induction xs with
        | nil => intros; trivial
        | cons b rest ih =>
          intro s ok
          exact ⟨ok.1,fun c st => ih _ (ok.2 c st)⟩
      have prefixOk : m.Permitted choices m.initial path.dropLast := by
        obtain ⟨tail,eq⟩ := List.dropLast_prefix path
        exact cut _ tail _ (eq.symm ▸ allowed)
      exact findInputIssueBy_clean (bound.mono (Nat.le_of_lt shorter)) prefixOk
    exact ((m.findInputIssueBy_sound issue choices limit).excludes bound
      (Nat.le_refl _) ⟨allowed,prev,by simp [h]⟩).elim
termination_by path.length

/-- A listed attempt after an accepted setup is clear if the search excludes
faults through the length of the setup plus one. -/
theorem findInputIssueBy_clear_after {path : List A} {s : S} {a : A}
    (bound : (m.findInputIssueBy issue choices limit).ExcludesThrough limit (path.length + 1))
    (allowed : m.Permitted choices m.initial path)
    (setup : m.endpoint m.initial path = some s) (listed : a ∈ choices s) :
    issue s a (m.step s a) = none := by
  have clear := m.findInputIssueBy_clean issue (bound.mono (Nat.le_succ _)) allowed
  have last := m.findInputIssueBy_clean issue (limit := limit) (by simpa using bound)
    (m.permitted_extend allowed setup listed)
  simpa [m.firstInputIssue_append issue clear,setup] using last

/-- Once the search covers every enabled transition, each listed attempt is
clear at each reachable state, including listed attempts that the game rejects. -/
theorem findInputIssueBy_clear
    (clear : m.findInputIssueBy issue choices limit = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ choices s)
    {s : S} (seen : m.Reachable s) {a : A} (listed : a ∈ choices s) :
    issue s a (m.step s a) = none := by
  have trace : ∃ path, m.Permitted choices m.initial path ∧ m.endpoint m.initial path = some s := by
    clear listed
    induction seen with
    | start => exact ⟨[],trivial,rfl⟩
    | @next t b c prev step ih =>
      obtain ⟨path,allowed,setup⟩ := ih
      exact ⟨path ++ [b],m.permitted_extend allowed setup (covers t prev b c step),
        by simp [endpoint_append,setup,endpoint,step]⟩
  obtain ⟨path,allowed,setup⟩ := trace
  apply m.findInputIssueBy_clear_after issue (limit := limit) _ allowed setup listed
  rw [clear]
  trivial

end LocalCoverage

/-- A fault on the final attempt makes the trace fail, whether the game accepts
that attempt or rejects it. An earlier fault may be reported first. -/
theorem input_issue_at_attempt {s : S} {path : List A} {out : Change S E} {a : A}
    (run : m.runFrom s path = some out)
    (failed : (issue out.state a (m.step out.state a)).isSome) :
    (m.firstInputIssue issue s (path ++ [a])).isSome := by
  induction path generalizing s out with
  | nil =>
    simp [runFrom] at run
    subst out
    obtain ⟨d,h⟩ := Option.isSome_iff_exists.mp failed
    simp [firstInputIssue,h]
  | cons b rest ih =>
    cases first : m.step s b with
    | none => simp [runFrom,first] at run
    | some next =>
      cases tail : m.runFrom next.state rest with
      | none => simp [runFrom,first,tail] at run
      | some last =>
        simp [runFrom,first,tail] at run
        subst out
        have hit := ih tail failed
        cases check : issue s b (some next) <;>
          simp [firstInputIssue,first,check,hit]

theorem input_issue_at_end {s : S} {path : List A} {out c : Change S E} {a : A}
    (run : m.runFrom s path = some out)
    (step : m.step out.state a = some c)
    (failed : (issue out.state a (some c)).isSome) :
    (m.firstInputIssue issue s (path ++ [a])).isSome :=
  m.input_issue_at_attempt issue run (by rwa [step])

/-- Check any listed attempt after an accepted prefix. The bound counts the
attempt, including one that the game rejects. -/
theorem findInputIssue_clear_after [DecidableEq S] [Hashable S] [DecidableEq A]
    {actions path : List A} {limit : Nat}
    (bound : (m.findInputIssue issue actions limit).ExcludesThrough limit (path.length + 1))
    (allowed : ∀ b ∈ path, b ∈ actions) {out : Change S E} (run : m.replay path = some out)
    {a : A} (listed : a ∈ actions) : issue out.state a (m.step out.state a) = none := by
  cases h : issue out.state a (m.step out.state a) with
  | none => rfl
  | some d =>
    have hit := m.input_issue_at_attempt issue run (a := a) (by simp [h])
    apply False.elim
    apply (m.findInputIssue_sound issue actions limit).excludes bound
      (xs := path ++ [a]) (by simp)
    exact ⟨List.forall_mem_append.mpr ⟨allowed,by simpa using listed⟩,hit⟩

/-- With all enabled inputs covered, an exhaustive search clears each listed
attempt at every reachable state. Rejected attempts must also be listed to qualify. -/
theorem findInputIssue_clear [DecidableEq S] [Hashable S] [DecidableEq A]
    {actions : List A} {limit : Nat}
    (clear : m.findInputIssue issue actions limit = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (seen : m.Reachable s) {a : A} (listed : a ∈ actions) :
    issue s a (m.step s a) = none := by
  obtain ⟨xs,allowed,events,run⟩ := m.covered_trace covers seen
  apply m.findInputIssue_clear_after issue (limit := limit) _ allowed run listed
  rw [clear]
  trivial

/-- With complete input coverage, an exhaustive input check accepts every
successful transition from a reachable state. -/
theorem findInputIssue_unreachable [DecidableEq S] [Hashable S] [DecidableEq A]
    {actions : List A} {limit : Nat}
    (clear : m.findInputIssue issue actions limit = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a c, m.step s a = some c → a ∈ actions)
    {s : S} (seen : m.Reachable s) {a : A} {c : Change S E}
    (step : m.step s a = some c) : issue s a (some c) = none := by
  have checked := m.findInputIssue_clear issue clear covers seen (covers s seen a c step)
  rwa [step] at checked

/-- The input policy and the game disagree on whether an attempt should succeed. -/
inductive AvailabilityIssue (A : Type) where
  | unexpectedRejection (action : A)
  | unexpectedAcceptance (action : A)
  deriving DecidableEq, Repr

/-- Compare an independent input policy, such as a button's enabled flag, with
the game's actual response. Pass this check to `findInputIssue`. -/
def availabilityIssue (enabled : S → A → Bool) (s : S) (a : A)
    (out : Option (Change S E)) : Option (AvailabilityIssue A) :=
  match enabled s a, out with
  | true, none => some (.unexpectedRejection a)
  | false, some _ => some (.unexpectedAcceptance a)
  | _, _ => none

theorem availabilityIssue_eq_none (enabled : S → A → Bool) (s : S) (a : A)
    (out : Option (Change S E)) :
    availabilityIssue enabled s a out = none ↔ enabled s a = out.isSome := by
  cases h : enabled s a <;> cases out <;> simp [availabilityIssue,h]

/-- Exhaustive agreement extends to every input when the search lists every
action enabled by either side at reachable states. Inputs disabled by both sides
need no representative in the search. -/
theorem availability_eq [DecidableEq S] [Hashable S] [DecidableEq A]
    (enabled : S → A → Bool) {actions : List A} {limit : Nat}
    (clear : m.findInputIssue (availabilityIssue enabled) actions limit = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a,
      enabled s a = true ∨ (m.step s a).isSome → a ∈ actions)
    {s : S} (seen : m.Reachable s) (a : A) :
    enabled s a = (m.step s a).isSome := by
  by_cases listed : a ∈ actions
  · apply (availabilityIssue_eq_none enabled s a _).mp
    exact m.findInputIssue_clear _ clear
      (fun t rt b c step => covers t rt b (.inr (by simp [step]))) seen listed
  · have neither := mt (covers s seen a) listed
    simp at neither
    simp [neither]

/-- Exhaustive agreement extends to every input when the local choices include every
action enabled by either side at reachable states. Inputs disabled by both sides
need no representative in the search. -/
theorem availabilityBy_eq [DecidableEq S] [Hashable S] [DecidableEq A]
    (enabled : S → A → Bool) {choices : S → List A} {limit : Nat}
    (clear : m.findInputIssueBy (availabilityIssue enabled) choices limit = .unreachable)
    (covers : ∀ s, m.Reachable s → ∀ a,
      enabled s a = true ∨ (m.step s a).isSome → a ∈ choices s)
    {s : S} (seen : m.Reachable s) (a : A) :
    enabled s a = (m.step s a).isSome := by
  by_cases listed : a ∈ choices s
  · apply (availabilityIssue_eq_none enabled s a _).mp
    exact m.findInputIssueBy_clear _ clear
      (fun t rt b c step => covers t rt b (.inr (by simp [step]))) seen listed
  · have neither := mt (covers s seen a) listed
    simp at neither
    simp [neither]

end Gamelib.System
