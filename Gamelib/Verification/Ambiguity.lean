import Gamelib.Simulation.Dynamics.Reachability
import Gamelib.Verification.Reachability.Search
import Gamelib.Verification.Observation.Reconstruction

namespace Gamelib.Observation

inductive Ambiguity (A : Type) where
  | found (setup : List A) (first second : A)
  | unreachable
  | cutoff
  | invalidCertificate
  deriving DecidableEq, Repr

variable {S A E V W : Type} (view : Observation S E V W) (game : System S A E)
  (actions : List A)

/-- Both paths must succeed. Rejected inputs do not count as observations. -/
def Indistinguishable (xs ys : List A) : Prop :=
  xs ≠ ys ∧ ∃ target, view.Reproduces game actions target xs ∧ view.Reproduces game actions target ys

def AmbiguitySpec (limit : Nat) : Ambiguity A → Prop
  | .found setup a b =>
    view.Indistinguishable game actions (setup ++ [a]) (setup ++ [b]) ∧
    setup.length < limit ∧
    ∀ xs ys, view.Indistinguishable game actions xs ys → setup.length < xs.length
  | .unreachable => ∀ xs ys, ¬ view.Indistinguishable game actions xs ys
  | .cutoff => ∀ xs ys, view.Indistinguishable game actions xs ys → limit < xs.length
  | .invalidCertificate => True

private def outputs (s : S) :=
  actions.filterMap fun a => (game.step s a).map fun c => (a,view.read c)

private theorem mem_outputs (s : S) (a : A) (f : V × List W) :
    (a,f) ∈ view.outputs game actions s ↔
      a ∈ actions ∧ ∃ c, game.step s a = some c ∧ view.read c = f := by
  simp [outputs,List.mem_filterMap]
  grind

variable [DecidableEq A] [DecidableEq V] [DecidableEq W]

/-- Compare successful outcomes from the same exact game state. -/
def ambiguity? (s : S) : Option (A × A) :=
  let rows := view.outputs game actions s
  rows.findSome? fun x =>
    (rows.find? fun y => x.1 != y.1 && x.2 == y.2).map fun y => (x.1,y.1)

theorem ambiguity_some {s : S} {a b : A} (hit : view.ambiguity? game actions s = some (a,b)) :
    a ≠ b ∧ a ∈ actions ∧ b ∈ actions ∧
    ∃ c d, game.step s a = some c ∧ game.step s b = some d ∧ view.read c = view.read d := by
  obtain ⟨before,⟨x,f⟩,after,rows,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  obtain ⟨⟨y,g⟩,ok,eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  have same := List.find?_some ok
  simp at same
  obtain ⟨hx,c,sc,fc⟩ := (view.mem_outputs game actions s x f).mp (by rw [rows]; simp)
  obtain ⟨hy,d,sd,gd⟩ := (view.mem_outputs game actions s y g).mp (List.mem_of_find?_eq_some ok)
  exact ⟨same.1,hx,hy,c,d,sc,sd,fc.trans (same.2.trans gd.symm)⟩

private theorem detect {s : S} {a b : A} {c d : Change S E}
    (ha : a ∈ actions) (hb : b ∈ actions) (diff : a ≠ b)
    (ca : game.step s a = some c) (db : game.step s b = some d) (eq : view.read c = view.read d) :
    (view.ambiguity? game actions s).isSome := by
  have x := (view.mem_outputs game actions s a _).mpr ⟨ha,c,ca,rfl⟩
  have y := (view.mem_outputs game actions s b _).mpr ⟨hb,d,db,rfl⟩
  cases h : view.ambiguity? game actions s with
  | some => rfl
  | none =>
    have clear := List.findSome?_eq_none_iff.mp h _ x
    simp only [Option.map_eq_none_iff,List.find?_eq_none] at clear
    exact (clear _ y (by simp [diff,eq])).elim

private theorem diverge (s : S) (xs ys : List A) (t u : S)
    (allowed : ∀ a ∈ xs, a ∈ actions) (other : ∀ a ∈ ys, a ∈ actions)
    (diff : xs ≠ ys) (run : game.endpoint s xs = some t)
    (alt : game.endpoint s ys = some u) (same : view.steps game s xs = view.steps game s ys) :
    ∃ setup : List A, setup.length < xs.length ∧ (∀ a ∈ setup, a ∈ actions) ∧
      ∃ v, game.endpoint s setup = some v ∧ (view.ambiguity? game actions v).isSome := by
  induction xs generalizing s ys with
  | nil =>
    cases ys with
    | nil => contradiction
    | cons b bs => cases step : game.step s b <;> simp [System.endpoint,step,steps] at alt same
  | cons a rest ih =>
    cases ca : game.step s a with
    | none => simp [System.endpoint,ca] at run
    | some first =>
      cases ys with
      | nil => simp [steps,ca] at same
      | cons b bs =>
        cases db : game.step s b with
        | none => simp [System.endpoint,db] at alt
        | some second =>
          simp [steps,ca,db] at same
          rw [List.forall_mem_cons] at allowed other
          by_cases eq : a = b
          · subst b
            rw [ca] at db
            cases db
            simp [System.endpoint,ca] at run alt
            obtain ⟨setup,len,ok,v,h,found⟩ := ih _ _ allowed.2 other.2
              (fun he => diff (by rw [he])) run alt same.2
            exact ⟨a::setup,by simpa using len,List.forall_mem_cons.mpr ⟨allowed.1,ok⟩,
              v,by simp [System.endpoint,ca,h],found⟩
          · exact ⟨[],by simp,by simp,s,rfl,
              view.detect game actions allowed.1 other.1 eq ca db same.1⟩

private theorem witness {setup : List A} {out : Change S E} {a b : A}
    (allowed : ∀ i ∈ setup, i ∈ actions) (run : game.replay setup = some out)
    (hit : view.ambiguity? game actions out.state = some (a,b)) :
    view.Indistinguishable game actions (setup ++ [a]) (setup ++ [b]) := by
  obtain ⟨diff,ha,hb,c,d,ca,db,same⟩ := view.ambiguity_some game actions hit
  have record (i : A) (r : Change S E) (ok : game.step out.state i = some r) :
      view.capture game (setup ++ [i]) =
        some (view.state game.initial,view.steps game game.initial setup ++ [view.read r]) := by
    unfold capture System.replay
    unfold System.replay at run
    have h := view.frames_runFrom game game.initial setup
    rw [run] at h
    have step : (view.frames game).step out.state i = some ⟨r.state,[view.read r]⟩ := by
      simp [frames,ok]
    rw [show (view.frames game).initial = game.initial from rfl,System.run_append,h]
    simp [System.runFrom,step]
  refine ⟨by simp [diff],_,⟨List.forall_mem_append.mpr ⟨allowed,by simpa using ha⟩,record a c ca⟩,
    List.forall_mem_append.mpr ⟨allowed,by simpa using hb⟩,?_⟩
  rw [same]
  exact record b d db

variable [BEq S] [Hashable S]

/-- Find two shortest indistinguishable input lists. The limit counts
the final pair of alternatives as one input in each list. -/
def findAmbiguity (limit : Nat) : Ambiguity A :=
  if limit = 0 then .cutoff
  else
    match game.findRoute actions (limit-1) (fun s => (view.ambiguity? game actions s).isSome) with
    | .found setup =>
      match game.replay setup with
      | none => .invalidCertificate
      | some out =>
        match view.ambiguity? game actions out.state with
        | some (a,b) => .found setup a b
        | none => .invalidCertificate
    | .unreachable => .unreachable
    | .cutoff => .cutoff
    | .invalidCertificate => .invalidCertificate

omit [BEq S] [Hashable S] in
private theorem reduce {xs ys : List A} (hit : view.Indistinguishable game actions xs ys) :
    ∃ setup, setup.length < xs.length ∧
      game.Reaches actions (fun s => (view.ambiguity? game actions s).isSome) setup := by
  obtain ⟨diff,target,⟨left,one⟩,right,two⟩ := hit
  rw [capture_eq] at one two
  obtain ⟨c,run,rfl⟩ := Option.map_eq_some_iff.mp one
  obtain ⟨d,alt,same⟩ := Option.map_eq_some_iff.mp two
  unfold System.replay at run alt
  obtain ⟨setup,len,allowed,v,h,bad⟩ := view.diverge game actions game.initial xs ys c.state d.state
    left right diff (by simp [System.endpoint_eq,run]) (by simp [System.endpoint_eq,alt])
      (congrArg Prod.snd same.symm)
  rw [System.endpoint_eq] at h
  obtain ⟨out,played,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨setup,len,allowed,out,played,bad⟩

theorem findAmbiguity_spec [LawfulBEq S] (limit : Nat) :
    view.AmbiguitySpec game actions limit (view.findAmbiguity game actions limit) := by
  unfold findAmbiguity
  split
  · intro xs ys hit
    obtain ⟨setup,len,_⟩ := view.reduce game actions hit
    omega
  · have cert := game.findRoute_sound (actions := actions) (limit := limit-1)
      (goal := fun s => (view.ambiguity? game actions s).isSome) rfl
    cases h : game.findRoute actions (limit-1) (fun s => (view.ambiguity? game actions s).isSome)
      <;> rw [h] at cert
    case invalidCertificate => trivial
    case unreachable =>
      intro xs ys hit
      obtain ⟨setup,_,ok⟩ := view.reduce game actions hit
      exact cert setup ok
    case cutoff =>
      intro xs ys hit
      obtain ⟨setup,len,ok⟩ := view.reduce game actions hit
      have bound := cert setup ok
      omega
    case found setup =>
      obtain ⟨⟨allowed,out,run,bad⟩,le,best⟩ := cert
      obtain ⟨⟨a,b⟩,issue⟩ := Option.isSome_iff_exists.mp bad
      simp only [run,issue]
      refine ⟨view.witness game actions allowed run issue,by omega,?_⟩
      intro xs ys hit
      obtain ⟨other,len,ok⟩ := view.reduce game actions hit
      exact Nat.lt_of_le_of_lt (best other ok) len

/-- Exhausting the search makes every successful recording injective
on paths over the supplied inputs, with no length restriction. -/
theorem capture_injective [LawfulBEq S] {limit : Nat}
    (clear : view.findAmbiguity game actions limit = .unreachable)
    {xs ys : List A} {target : V × List (V × List W)}
    (first : view.Reproduces game actions target xs)
    (second : view.Reproduces game actions target ys) : xs = ys := by
  have cert := view.findAmbiguity_spec game actions limit
  rw [clear] at cert
  exact Classical.byContradiction fun diff => cert xs ys ⟨diff,target,first,second⟩

/-- Covering every enabled input extends uniqueness to arbitrary successful
replays without separate membership proofs for the two paths. -/
theorem capture_injective_of_coverage [LawfulBEq S] {limit : Nat}
    (clear : view.findAmbiguity game actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a c, game.step s a = some c → a ∈ actions)
    {xs ys : List A} {target : V × List (V × List W)}
    (first : view.capture game xs = some target)
    (second : view.capture game ys = some target) : xs = ys := by
  have valid (path) (ok : view.capture game path = some target) :
      view.Reproduces game actions target path := by
    refine ⟨?_,ok⟩
    rw [capture_eq] at ok
    obtain ⟨_,run,_⟩ := Option.map_eq_some_iff.mp ok
    exact game.run_covered covers .start run
  exact view.capture_injective game actions clear (valid xs first) (valid ys second)

end Gamelib.Observation
