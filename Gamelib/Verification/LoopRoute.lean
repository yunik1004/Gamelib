import Gamelib.Verification.Reachability

namespace Gamelib

inductive LoopResult (A : Type) where
  | found (setup loop : List A)
  | unreachable
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

def LoopResult.Spec {A : Type} (valid : List A → List A → Prop) (limit : Nat) :
    LoopResult A → Prop
  | .found setup loop => valid setup loop ∧ setup.length + loop.length ≤ limit ∧
      ∀ xs ys, valid xs ys → setup.length + loop.length ≤ xs.length + ys.length
  | .unreachable => ∀ xs ys, ¬valid xs ys
  | .cutoff => ∀ xs ys, valid xs ys → limit < xs.length + ys.length
  | .invalidCertificate => True

namespace System
variable {S A E : Type} (m : System S A E) (keep : S → A → Change S E → Bool)

/-- Restrict the steps allowed during the repeated part of a replay. -/
def loopSteps : System S A E :=
  {m with step := fun s a => (m.step s a).filter (keep s a)}

def Loops (actions setup loop : List A) : Prop :=
  (∀ a ∈ setup ++ loop, a ∈ actions) ∧ loop ≠ [] ∧
    ∃ s, m.endpoint m.initial setup = some s ∧ (m.loopSteps keep).endpoint s loop = some s

theorem endpoint_append (s : S) (xs ys : List A) :
    m.endpoint s (xs ++ ys) = (m.endpoint s xs).bind (fun t => m.endpoint t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih => cases h : m.step s a <;> simp [endpoint,h,ih]

private theorem loop_endpoint (s t : S) (xs : List A)
    (ok : (m.loopSteps keep).endpoint s xs = some t) : m.endpoint s xs = some t := by
  induction xs generalizing s with
  | nil => exact ok
  | cons a rest ih =>
    cases h : m.step s a with
    | none => simp [endpoint,loopSteps,h] at ok
    | some c =>
      cases k : keep s a c <;> simp [endpoint,loopSteps,h,Option.filter,k] at ok ⊢
      exact ih _ ok

theorem Loops.repeatable {actions setup loop : List A} (h : m.Loops keep actions setup loop)
    (n : Nat) :
    m.endpoint m.initial (setup ++ (List.replicate n loop).flatten) = m.endpoint m.initial setup := by
  obtain ⟨s,start,cycle⟩ := h.2.2
  rw [endpoint_append,start]
  change m.endpoint s _ = some s
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,endpoint_append,m.loop_endpoint keep _ _ _ cycle]
    exact ih

-- Tag each input with its phase. The first loop step saves the state
-- before moving, so a goal always requires at least one loop input.
private def phases : System (S × Option S) (Bool × A) Unit where
  initial := (m.initial,none)
  step
    | (s,none),(false,a) => (m.step s a).map fun c => ⟨(c.state,none),[]⟩
    | (_,some _),(false,_) => none
    | (s,start),(true,a) => ((m.loopSteps keep).step s a).map fun c =>
        ⟨(c.state,some (start.getD s)),[]⟩

private def tag (b : Bool) (xs : List A) := xs.map (fun a => (b,a))

variable [DecidableEq S]
private def back (x : S × Option S) := x.2 == some x.1

private theorem loop_phase (s t : S) (path : List (Bool × A)) :
    ((m.phases keep).endpoint (s,some t) path).any back ↔
      ∃ ys, path = tag true ys ∧ (m.loopSteps keep).endpoint s ys = some t := by
  induction path generalizing s with
  | nil => simp [endpoint,back,tag]; exact eq_comm
  | cons p rest ih =>
    obtain ⟨b,a⟩ := p
    have reduce : (∃ ys, (b,a) :: rest = tag true ys ∧
        (m.loopSteps keep).endpoint s ys = some t) ↔
        b = true ∧ ∃ ys, rest = tag true ys ∧ (m.loopSteps keep).endpoint s (a::ys) = some t := by
      constructor
      · rintro ⟨_|⟨x,xs⟩,eq,run⟩
        · contradiction
        simp [tag] at eq
        obtain ⟨⟨rfl,rfl⟩,eq⟩ := eq
        exact ⟨rfl,xs,eq,run⟩
      · rintro ⟨rfl,ys,rfl,run⟩
        exact ⟨a::ys,rfl,run⟩
    rw [reduce]
    cases b
    · simp [endpoint,phases]
    · cases h : (m.loopSteps keep).step s a <;> simp [endpoint,phases,h]
      exact ih _

private theorem split_phase (s : S) (path : List (Bool × A))
    (hit : ((m.phases keep).endpoint (s,none) path).any back) :
    ∃ xs ys, path = tag false xs ++ tag true ys ∧ ys ≠ [] ∧
      ∃ t, m.endpoint s xs = some t ∧ (m.loopSteps keep).endpoint t ys = some t := by
  induction path generalizing s with
  | nil => simp [endpoint,back] at hit
  | cons p rest ih =>
    obtain ⟨b,a⟩ := p
    cases b
    · cases h : m.step s a with
      | none => simp [endpoint,phases,h] at hit
      | some c =>
        simp [endpoint,phases,h] at hit
        obtain ⟨xs,ys,rfl,ne,t,run,cycle⟩ := ih c.state hit
        exact ⟨a::xs,ys,rfl,ne,t,by simp [endpoint,h,run],cycle⟩
    · cases h : (m.loopSteps keep).step s a with
      | none => simp [endpoint,phases,h] at hit
      | some c =>
        simp [endpoint,phases,h] at hit
        obtain ⟨ys,rfl,run⟩ := (m.loop_phase keep c.state s rest).mp hit
        exact ⟨[],a::ys,rfl,by simp,s,rfl,by simp [endpoint,h,run]⟩

private theorem join_phase (s t : S) (xs ys : List A) (ne : ys ≠ [])
    (run : m.endpoint s xs = some t) (cycle : (m.loopSteps keep).endpoint t ys = some t) :
    ((m.phases keep).endpoint (s,none) (tag false xs ++ tag true ys)).any back := by
  induction xs generalizing s with
  | nil =>
    cases ys with
    | nil => contradiction
    | cons a rest =>
      simp [endpoint] at run
      subst s
      cases h : (m.loopSteps keep).step t a with
      | none => simp [endpoint,h] at cycle
      | some c =>
        simp [endpoint,h] at cycle
        simp [tag,endpoint,phases,h]
        exact (m.loop_phase keep c.state t (tag true rest)).mpr ⟨rest,rfl,cycle⟩
  | cons a rest ih =>
    cases h : m.step s a with
    | none => simp [endpoint,h] at run
    | some c =>
      simp [endpoint,h] at run
      simp [tag,endpoint,phases,h]
      exact ih _ run

private theorem tagged_allowed (actions xs ys : List A) :
    (∀ x ∈ tag false xs ++ tag true ys, x ∈ tag false actions ++ tag true actions) ↔
      ∀ a ∈ xs ++ ys, a ∈ actions := by
  simp [tag]
  grind

private def decode (b : Bool) (path : List (Bool × A)) :=
  (path.filter (fun x => x.1 == b)).map Prod.snd

private theorem decoded (xs ys : List A) :
    decode false (tag false xs ++ tag true ys) = xs ∧
    decode true (tag false xs ++ tag true ys) = ys := by
  simp [decode,tag,List.filter_append,List.filter_map,Function.comp_def]
  have yes (zs : List A) : zs.filter (fun _ => true) = zs := List.filter_eq_self.mpr (by simp)
  have no (zs : List A) : zs.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
  simp [yes,no]

variable [Hashable S] [DecidableEq A]

/-- Find a shortest setup and nonempty loop by combined input count.
The predicate restricts only the loop. -/
def findLoop (actions : List A) (limit : Nat) : LoopResult A :=
  match (m.phases keep).findRoute (tag false actions ++ tag true actions) limit back with
  | .found path => .found (decode false path) (decode true path)
  | .cutoff => .cutoff
  | .unreachable => .unreachable
  | .invalidCertificate => .invalidCertificate

theorem findLoop_sound (actions : List A) (limit : Nat) :
    LoopResult.Spec (m.Loops keep actions) limit (m.findLoop keep actions limit) := by
  let machine := m.phases keep
  let keys := tag false actions ++ tag true actions
  have encode (xs ys : List A) (ok : m.Loops keep actions xs ys) :
      machine.Reaches keys back (tag false xs ++ tag true ys) := by
    obtain ⟨allowed,ne,t,run,cycle⟩ := ok
    refine ⟨(tagged_allowed ..).mpr allowed,?_⟩
    have hit := m.join_phase keep m.initial t xs ys ne run cycle
    rw [endpoint_eq] at hit
    cases r : (m.phases keep).runFrom (m.initial,none) (tag false xs ++ tag true ys) with
    | none => simp [r] at hit
    | some out => exact ⟨out,r,by rw [r] at hit; exact hit⟩
  have spec : RouteResult.Spec (machine.Reaches keys back) limit
      (machine.findRoute keys limit back) := machine.findRoute_sound rfl
  unfold findLoop
  cases h : machine.findRoute keys limit back <;> rw [h] at spec
  · rename_i path
    obtain ⟨⟨allowed,out,run,yes⟩,le,best⟩ := spec
    have hit : (machine.endpoint machine.initial path).any back = true := by
      rw [endpoint_eq,show machine.runFrom machine.initial path = some out from run]
      exact yes
    obtain ⟨xs,ys,rfl,ne,witness⟩ := m.split_phase keep m.initial _ hit
    obtain ⟨left,right⟩ := decoded xs ys
    simp only [LoopResult.Spec,left,right]
    refine ⟨⟨(tagged_allowed ..).mp allowed,ne,witness⟩,by simpa [tag] using le,?_⟩
    intro a b ok
    simpa [tag] using best _ (encode a b ok)
  · exact fun xs ys ok => spec _ (encode xs ys ok)
  · intro xs ys ok
    simpa [tag] using spec _ (encode xs ys ok)
  · trivial

end System

inductive RunResult (A : Type) where
  | longest (setup run : List A)
  | unbounded (setup loop : List A)
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

namespace System
variable {S A E : Type} (m : System S A E) (keep : S → A → Change S E → Bool)

/-- An unrestricted setup followed by consecutive steps satisfying keep. -/
def HasRun (actions setup run : List A) : Prop :=
  (∀ a ∈ setup ++ run, a ∈ actions) ∧
    ∃ s t, m.endpoint m.initial setup = some s ∧ (m.loopSteps keep).endpoint s run = some t

/-- The replay ends with more than the permitted number of consecutive
qualifying inputs. Earlier nonqualifying steps reset the counter. -/
def ExceedsRun (actions : List A) (cap : Nat) (path : List A) : Prop :=
  ∃ setup run, path = setup ++ run ∧ cap < run.length ∧ m.HasRun keep actions setup run

private def consecutive : System (S × Nat) A Unit where
  initial := (m.initial,0)
  step current a := do
    let c ← m.step current.1 a
    return ⟨(c.state,if keep current.1 a c then current.2 + 1 else 0),[]⟩

private theorem count_setup (s t : S) (xs : List A) (n : Nat)
    (run : m.endpoint s xs = some t) :
    ∃ k, (m.consecutive keep).endpoint (s,n) xs = some (t,k) := by
  induction xs generalizing s n with
  | nil => simp [endpoint] at run; subst t; exact ⟨n,rfl⟩
  | cons a rest ih =>
    cases h : m.step s a with
    | none => simp [endpoint,h] at run
    | some c =>
      simp [endpoint,h] at run
      simp [endpoint,consecutive,h]
      exact ih _ _ run

private theorem count_run (s t : S) (xs : List A) (n : Nat)
    (run : (m.loopSteps keep).endpoint s xs = some t) :
    (m.consecutive keep).endpoint (s,n) xs = some (t,n + xs.length) := by
  induction xs generalizing s n with
  | nil => simp [endpoint] at run; subst t; rfl
  | cons a rest ih =>
    cases h : m.step s a with
    | none => simp [endpoint,loopSteps,h] at run
    | some c =>
      cases k : keep s a c with
      | false => simp [endpoint,loopSteps,h,Option.filter,k] at run
      | true =>
        have tail := ih c.state (n+1) (by simpa [endpoint,loopSteps,h,Option.filter,k] using run)
        simpa [endpoint,consecutive,h,k,Nat.add_assoc,Nat.add_comm 1] using tail

private theorem count_split (path : List A) (t : S) (n : Nat)
    (endAt : (m.consecutive keep).endpoint (m.initial,0) path = some (t,n)) :
    ∃ xs ys s, path = xs ++ ys ∧ n = ys.length ∧
      m.endpoint m.initial xs = some s ∧ (m.loopSteps keep).endpoint s ys = some t := by
  rw [← List.reverse_reverse path] at endAt ⊢
  generalize path.reverse = rev at endAt ⊢
  induction rev generalizing t n with
  | nil =>
    simp [endpoint] at endAt
    exact ⟨[],[],m.initial,rfl,endAt.2.symm,rfl,by simp [endpoint,endAt.1]⟩
  | cons a rev ih =>
    rw [List.reverse_cons] at endAt ⊢
    generalize rev.reverse = path at endAt ih ⊢
    rw [endpoint_append] at endAt
    cases prev : (m.consecutive keep).endpoint (m.initial,0) path with
    | none => simp [prev] at endAt
    | some p =>
      obtain ⟨u,d⟩ := p
      obtain ⟨xs,ys,s,rfl,rfl,start,run⟩ := ih _ _ prev
      rw [prev] at endAt
      cases h : m.step u a with
      | none => simp [endpoint,consecutive,h] at endAt
      | some c =>
        cases test : keep u a c <;> simp [endpoint,consecutive,h,test] at endAt
        · obtain ⟨rfl,rfl⟩ := endAt
          refine ⟨_,[],c.state,by rw [List.append_nil],rfl,?_,rfl⟩
          rw [endpoint_append,endpoint_append,start]
          simp [m.loop_endpoint keep _ _ _ run,endpoint,h]
        · obtain ⟨rfl,rfl⟩ := endAt
          refine ⟨xs,ys ++ [a],s,List.append_assoc ..,by simp,start,?_⟩
          rw [endpoint_append,run]
          simp [endpoint,loopSteps,h,Option.filter,test]

theorem Loops.arbitrarilyLong {actions setup loop : List A}
    (h : m.Loops keep actions setup loop) (n : Nat) :
    ∃ run, m.HasRun keep actions setup run ∧ n ≤ run.length := by
  obtain ⟨allowed,ne,s,start,cycle⟩ := h
  have more (k : Nat) : ∃ xs : List A, (∀ a ∈ xs, a ∈ actions) ∧
      (m.loopSteps keep).endpoint s xs = some s ∧ k ≤ xs.length := by
    induction k with
    | zero => exact ⟨[],by simp,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨xs,keys,run,le⟩ := ih
      refine ⟨loop ++ xs,?_,by rw [endpoint_append,cycle]; exact run,?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with l | r
        · exact allowed _ (List.mem_append_right _ l)
        · exact keys _ r
      · have : loop.length ≠ 0 := by simpa using ne
        simp; omega
  obtain ⟨xs,keys,run,le⟩ := more n
  refine ⟨xs,⟨?_,s,s,start,run⟩,le⟩
  intro a ha
  rcases List.mem_append.mp ha with l | r
  · exact allowed _ (List.mem_append_left _ l)
  · exact keys _ r

def RunSpec (actions : List A) : RunResult A → Prop
  | .longest setup run => m.HasRun keep actions setup run ∧
      ∀ xs ys, m.HasRun keep actions xs ys → ys.length ≤ run.length
  | .unbounded setup loop => m.Loops keep actions setup loop
  | .cutoff | .invalidCertificate => True

variable [DecidableEq S] [Hashable S] (actions : List A)

private def checkRanks (rank : Std.HashMap S Nat) (bound : Nat) :=
  rank[m.initial]?.isSome && rank.toList.all fun (s,d) =>
    d ≤ bound && actions.all fun a => (m.step s a).all fun c =>
      rank[c.state]?.any fun k => !keep s a c || k < d

private theorem ranks_bound {rank : Std.HashMap S Nat} {bound : Nat}
    (ok : m.checkRanks keep actions rank bound) {xs ys : List A}
    (hit : m.HasRun keep actions xs ys) : ys.length ≤ bound := by
  obtain ⟨allowed,s,t,start,finish⟩ := hit
  obtain ⟨initial,rows⟩ := Bool.and_eq_true_iff.mp ok
  have row (u : S) (d : Nat) (h : rank[u]? = some d) :
      d ≤ bound ∧ ∀ a ∈ actions, ∀ c, m.step u a = some c →
        ∃ k, rank[c.state]? = some k ∧ (keep u a c → k < d) := by
    have line := List.all_eq_true.mp rows (u,d) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h)
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at line
    refine ⟨line.1,?_⟩
    intro a mem c step
    have := line.2 a mem
    cases r : rank[c.state]? <;> cases test : keep u a c <;> simp [step,test,r] at this ⊢ <;> assumption
  have covered (u : S) (d : Nat) (h : rank[u]? = some d) (path : List A)
      (keys : ∀ a ∈ path, a ∈ actions) (run : m.endpoint u path = some s) :
      ∃ n, rank[s]? = some n := by
    induction path generalizing u d with
    | nil => simp [endpoint] at run; subst u; exact ⟨_,h⟩
    | cons a rest ih =>
      cases step : m.step u a with
      | none => simp [endpoint,step] at run
      | some c =>
        obtain ⟨k,next,_⟩ := (row u d h).2 a (keys _ (by simp)) c step
        exact ih _ k next (fun b hb => keys _ (by simp [hb])) (by simpa [endpoint,step] using run)
  have desc (u : S) (d : Nat) (h : rank[u]? = some d) (path : List A)
      (keys : ∀ a ∈ path, a ∈ actions) (run : (m.loopSteps keep).endpoint u path = some t) :
      path.length ≤ d := by
    induction path generalizing u d with
    | nil => simp
    | cons a rest ih =>
      cases step : m.step u a with
      | none => simp [endpoint,loopSteps,step] at run
      | some c =>
        obtain ⟨k,next,lt⟩ := (row u d h).2 a (keys _ (by simp)) c step
        cases test : keep u a c with
        | false => simp [endpoint,loopSteps,step,Option.filter,test] at run
        | true =>
          have le := ih _ k next (fun b hb => keys _ (by simp [hb]))
            (by simpa [endpoint,loopSteps,step,Option.filter,test] using run)
          exact Nat.le_trans (Nat.succ_le_succ le) (lt test)
  obtain ⟨d,first⟩ := Option.isSome_iff_exists.mp initial
  obtain ⟨n,seen⟩ := covered _ d first xs (fun a ha => allowed _ (by simp [ha])) start
  exact Nat.le_trans (desc _ n seen ys (fun a ha => allowed _ (by simp [ha])) finish) (row s n seen).1

-- Rank sinks first. The last successor removed gives a longest suffix.
private def rankRuns (states : List S) :
    Std.HashMap S Nat × Std.HashMap S (List A) × S := Id.run do
  let mut incoming : Std.HashMap S (List (S × A)) := ∅
  let mut pending : Std.HashMap S Nat := ∅
  let mut rank : Std.HashMap S Nat := ∅
  let mut paths : Std.HashMap S (List A) := ∅
  let mut queue := #[]
  let mut best := m.initial
  for s in states do
    let mut count := 0
    for a in actions do
      if let some c := (m.loopSteps keep).step s a then
        incoming := incoming.insert c.state ((s,a) :: incoming.getD c.state [])
        count := count + 1
    if count == 0 then
      queue := queue.push s
      rank := rank.insert s 0
    else pending := pending.insert s count
  for i in [:states.length] do
    let some t := queue[i]? | break
    for (s,a) in incoming.getD t [] do
      let left := pending.getD s 0 - 1
      pending := pending.insert s left
      if left == 0 then
        best := s
        rank := rank.insert s (rank.getD t 0 + 1)
        paths := paths.insert s (a :: paths.getD t [])
        queue := queue.push s
  return (rank,paths,best)

-- An unranked state has an unranked successor. Follow those steps until
-- a state repeats, then replay the candidate independently.
private def traceCycle (rank : Std.HashMap S Nat) (start : S) (limit : Nat) :
    Option (List A × List A) := Id.run do
  let mut seen : Std.HashMap S Nat := ∅
  let mut path := #[]
  let mut s := start
  for _ in [:limit+1] do
    if let some i := seen[s]? then return some (path.toList.take i,path.toList.drop i)
    seen := seen.insert s path.size
    for a in actions do
      if let some c := (m.loopSteps keep).step s a then
        if !rank.contains c.state then
          path := path.push a
          s := c.state
          break
  return none

variable [DecidableEq A]

/-- Find a shortest replay ending in more than cap consecutive qualifying
steps. The limit counts all inputs, including setup. -/
def findRunOver (cap limit : Nat) :=
  (m.consecutive keep).findRoute actions limit (fun p => cap < p.2)

theorem findRunOver_sound (cap limit : Nat) :
    RouteResult.Spec (m.ExceedsRun keep actions cap) limit
      (m.findRunOver keep actions cap limit) := by
  let tracker := m.consecutive keep
  have spec : RouteResult.Spec (tracker.Reaches actions (fun p => cap < p.2)) limit
      (m.findRunOver keep actions cap limit) := tracker.findRoute_sound rfl
  apply spec.transfer
  intro path
  constructor
  · rintro ⟨keys,out,run,over⟩
    have reached : tracker.endpoint tracker.initial path = some out.state := by
      rw [endpoint_eq,show tracker.runFrom tracker.initial path = some out from run]
      rfl
    obtain ⟨xs,ys,s,rfl,len,start,finish⟩ :=
      m.count_split keep path out.state.1 out.state.2 reached
    exact ⟨xs,ys,rfl,len ▸ of_decide_eq_true over,keys,s,_,start,finish⟩
  · rintro ⟨xs,ys,rfl,over,keys,s,t,start,finish⟩
    obtain ⟨n,first⟩ := m.count_setup keep _ _ _ 0 start
    have reached : tracker.endpoint tracker.initial (xs ++ ys) = some (t,n + ys.length) := by
      rw [endpoint_append,show tracker.endpoint tracker.initial xs = some (s,n) from first]
      exact m.count_run keep _ _ _ _ finish
    rw [endpoint_eq] at reached
    obtain ⟨out,replay,eq⟩ := Option.map_eq_some_iff.mp reached
    exact ⟨keys,out,replay,by simp [eq]; omega⟩

/-- A shortest witness ends on the first excess input. Its last cap + 1
inputs all qualify, and no shorter replay exceeds the cap. -/
theorem findRunOver_found {cap limit : Nat} {path : List A}
    (hit : m.findRunOver keep actions cap limit = .found path) :
    (∃ setup run, path = setup ++ run ∧ run.length = cap + 1 ∧ m.HasRun keep actions setup run) ∧
      ∀ shorter : List A, shorter.length < path.length → ¬m.ExceedsRun keep actions cap shorter := by
  have spec := m.findRunOver_sound keep actions cap limit
  rw [hit] at spec
  obtain ⟨⟨xs,ys,rfl,over,valid⟩,_,best⟩ := spec
  refine ⟨?_,fun shorter lt bad => Nat.not_le_of_lt lt (best shorter bad)⟩
  have bound : ys.length ≤ cap + 1 := by
    obtain ⟨keys,s,t,start,finish⟩ := valid
    rw [← List.take_append_drop (cap + 1) ys,endpoint_append] at finish
    obtain ⟨u,sub,_⟩ := Option.bind_eq_some_iff.mp finish
    have shorter : m.ExceedsRun keep actions cap (xs ++ ys.take (cap+1)) := by
      refine ⟨xs,_,rfl,by simp; omega,?_,s,u,start,sub⟩
      intro a mem
      apply keys
      rcases List.mem_append.mp mem with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_of_mem_take h)
    have le := best _ shorter
    simp at le
    omega
  exact ⟨xs,ys,rfl,by omega,valid⟩

theorem findRunOver_unreachable {cap limit : Nat}
    (clear : m.findRunOver keep actions cap limit = .unreachable)
    {setup run : List A} (ok : m.HasRun keep actions setup run) : run.length ≤ cap := by
  have spec := m.findRunOver_sound keep actions cap limit
  rw [clear] at spec
  exact Nat.le_of_not_gt fun over => spec _ ⟨setup,run,rfl,over,ok⟩

theorem findRunOver_cutoff {cap limit : Nat}
    (stop : m.findRunOver keep actions cap limit = .cutoff)
    {setup run : List A} (ok : m.HasRun keep actions setup run)
    (short : setup.length + run.length ≤ limit) : run.length ≤ cap := by
  have spec := m.findRunOver_sound keep actions cap limit
  rw [stop] at spec
  apply Nat.le_of_not_gt
  intro over
  have long := spec _ ⟨setup,run,rfl,over,ok⟩
  simp at long
  omega

private def verifyRun (rank : Std.HashMap S Nat) (setup run : List A) (cycle : Bool) :
    RunResult A :=
  if (setup ++ run).all (actions.contains ·) then
    match m.endpoint m.initial setup with
    | none => .invalidCertificate
    | some s =>
      match (m.loopSteps keep).endpoint s run with
      | none => .invalidCertificate
      | some t =>
        if cycle then
          if !run.isEmpty && s == t then .unbounded setup run else .invalidCertificate
        else if m.checkRanks keep actions rank run.length then .longest setup run
        else .invalidCertificate
  else .invalidCertificate

private theorem verifyRun_sound (rank : Std.HashMap S Nat) (setup run : List A) (cycle : Bool) :
    m.RunSpec keep actions (m.verifyRun keep actions rank setup run cycle) := by
  unfold verifyRun
  split
  · rename_i keys
    simp [List.all_eq_true] at keys
    split
    · trivial
    · rename_i s start
      split
      · trivial
      · rename_i t finish
        split
        · split
          · rename_i good
            simp at good
            exact ⟨by simp; grind,good.1,s,start,finish.trans (congrArg some good.2.symm)⟩
          · trivial
        · split
          · rename_i checked
            exact ⟨⟨by simp; grind,s,t,start,finish⟩,fun _ _ => m.ranks_bound keep actions checked⟩
          · trivial
  · trivial

/-- Maximize the number of consecutive qualifying inputs after any setup.
The depth limit applies to state discovery. A cycle inside the discovered
region proves unboundedness even when other branches remain unexplored. -/
def longestRun (limit : Nat) : RunResult A :=
  let reached := m.explore actions limit
  let states := reached.paths.keys
  -- Ignore exits only while locating cycles. Verify every candidate
  -- against the original system and predicate.
  let inside := fun s a c => (reached.complete || reached.paths.contains c.state) && keep s a c
  let (rank,paths,best) := m.rankRuns inside actions states
  match states.find? (fun s => !rank.contains s) with
  | none =>
    if reached.complete then
      m.verifyRun keep actions rank (reached.paths.getD best []).reverse (paths.getD best []) false
    else .cutoff
  | some s =>
    match m.traceCycle inside actions rank s states.length with
    | none => .invalidCertificate
    | some (prefixPath,loop) => m.verifyRun keep actions rank
        ((reached.paths.getD s []).reverse ++ prefixPath) loop true

theorem longestRun_sound (limit : Nat) :
    m.RunSpec keep actions (m.longestRun keep actions limit) := by
  simp only [longestRun]
  split
  · split
    · apply verifyRun_sound
    · trivial
  · split
    · trivial
    · apply verifyRun_sound

end System
end Gamelib
