import Gamelib.Verification.Observation
import Gamelib.Verification.Migration

namespace Gamelib

/-- The caller supplies the stored representation and both sides of the format. -/
structure SaveCodec (S Data : Type) where
  encode : S → Data
  decode : Data → Option S

namespace SaveCodec
variable {S D A E : Type} (codec : SaveCodec S D) (game : System S A E)
  (canSave : S → Bool)

inductive Issue (S D : Type) where
  | unreadable (data : D)
  | changed (data : D) (restored : S)
  deriving Repr, DecidableEq

def Lossless : Prop :=
  ∀ s, game.Reachable s → canSave s → codec.decode (codec.encode s) = some s

theorem injective (ok : codec.Lossless game canSave) {s t : S}
    (rs : game.Reachable s) (rt : game.Reachable t) (hs : canSave s) (ht : canSave t)
    (same : codec.encode s = codec.encode t) : s = t := by
  have eq := ok s rs hs
  rw [same,ok t rt ht] at eq
  exact (Option.some.inj eq).symm

variable [DecidableEq S]

def diagnose (s : S) : Option (Issue S D) :=
  let data := codec.encode s
  match codec.decode data with
  | none => some (.unreadable data)
  | some t => if s = t then none else some (.changed data t)

theorem diagnose_iff (s : S) :
    codec.diagnose s = none ↔ codec.decode (codec.encode s) = some s := by
  unfold diagnose
  cases h : codec.decode (codec.encode s) <;> simp [h,eq_comm]

variable [Hashable S] [DecidableEq A]

/-- Find the shortest route to a permitted save that fails to restore exactly. -/
def findLoss (actions : List A) (limit : Nat) :=
  game.findRoute actions limit fun s => canSave s && (codec.diagnose s).isSome

theorem findLoss_sound {actions : List A} {limit : Nat} {result : RouteResult A}
    (hit : codec.findLoss game canSave actions limit = result) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      ∃ out, game.replay path = some out ∧ canSave out.state ∧
        codec.decode (codec.encode out.state) ≠ some out.state) limit result := by
  have cert := game.findRoute_sound (actions := actions) (limit := limit)
    (goal := fun s => canSave s && (codec.diagnose s).isSome) hit
  apply RouteResult.Spec.transfer cert
  intro path
  simp [System.Reaches,Option.isSome_iff_ne_none,codec.diagnose_iff]

theorem lossless_of_unreachable {actions : List A} {limit : Nat}
    (hit : codec.findLoss game canSave actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions) :
    codec.Lossless game canSave := by
  intro s reach save
  have clear := game.findRoute_unreachable
    (goal := fun s => canSave s && (codec.diagnose s).isSome) hit covers reach
  simpa [save,codec.diagnose_iff] using clear

inductive CollisionResult (A : Type) where
  | found (left right : List A)
  | unreachable
  | cutoff
  | invalidCertificate
  deriving Repr, DecidableEq

private def pair : System (S × S) (A ⊕ A) Empty where
  initial := (game.initial,game.initial)
  step p input := match input with
    | .inl a => (game.step p.1 a).map fun c => ⟨(c.state,p.2),[]⟩
    | .inr a => (game.step p.2 a).map fun c => ⟨(p.1,c.state),[]⟩

omit [DecidableEq S] [Hashable S] [DecidableEq A] in
private theorem pair_endpoint (s t : S) (path : List (A ⊕ A)) :
    (pair game).endpoint (s,t) path = (do
      let x ← game.endpoint s (path.filterMap Sum.getLeft?)
      let y ← game.endpoint t (path.filterMap Sum.getRight?)
      return (x,y)) := by
  induction path generalizing s t with
  | nil => rfl
  | cons input rest ih =>
    cases input with
    | inl a => cases step : game.step s a <;> simp [System.endpoint,pair,step] at ih ⊢ <;> apply ih
    | inr a =>
      cases step : game.step t a with
      | none =>
        simp [System.endpoint,pair,step]
      | some out => simp [System.endpoint,pair,step] at ih ⊢; apply ih

variable [DecidableEq D]

private def aliases (states : S × S) :=
  canSave states.1 && canSave states.2 && states.1 != states.2 &&
    codec.encode states.1 == codec.encode states.2

/-- Search two independent runs. The limit counts inputs on both paths together. -/
def findCollision (actions : List A) (limit : Nat) : CollisionResult A :=
  match (pair game).findRoute (actions.map Sum.inl ++ actions.map Sum.inr) limit
      (codec.aliases canSave) with
  | .found path => .found (path.filterMap Sum.getLeft?) (path.filterMap Sum.getRight?)
  | .unreachable => .unreachable
  | .cutoff => .cutoff
  | .invalidCertificate => .invalidCertificate

def Collision (actions xs ys : List A) : Prop :=
  (∀ a ∈ xs ++ ys, a ∈ actions) ∧ ∃ s t,
    game.endpoint game.initial xs = some s ∧ game.endpoint game.initial ys = some t ∧
    canSave s ∧ canSave t ∧ s ≠ t ∧ codec.encode s = codec.encode t

def CollisionSpec (actions : List A) (limit : Nat) : CollisionResult A → Prop
  | .found xs ys => codec.Collision game canSave actions xs ys ∧
    xs.length + ys.length ≤ limit ∧ ∀ us vs, codec.Collision game canSave actions us vs →
      xs.length + ys.length ≤ us.length + vs.length
  | .unreachable => ∀ xs ys, ¬ codec.Collision game canSave actions xs ys
  | .cutoff => ∀ xs ys, codec.Collision game canSave actions xs ys →
    limit < xs.length + ys.length
  | .invalidCertificate => True

omit [DecidableEq S] [Hashable S] [DecidableEq A] [DecidableEq D] in
private theorem path_length (path : List (A ⊕ A)) :
    (path.filterMap Sum.getLeft?).length + (path.filterMap Sum.getRight?).length = path.length := by
  induction path with
  | nil => rfl
  | cons input rest ih => cases input <;> simp [List.filterMap_cons,Sum.getLeft?,Sum.getRight?] <;> omega

omit [Hashable S] [DecidableEq A] in
private theorem pair_iff (actions : List A) (path : List (A ⊕ A)) :
    (pair game).Reaches (actions.map Sum.inl ++ actions.map Sum.inr)
      (codec.aliases canSave) path ↔ codec.Collision game canSave actions
        (path.filterMap Sum.getLeft?) (path.filterMap Sum.getRight?) := by
  unfold System.Reaches Collision
  apply and_congr
  · simp only [List.mem_append,List.mem_filterMap,List.mem_map]
    constructor
    · intro allowed a mem
      rcases mem with ⟨x,hx,eq⟩ | ⟨x,hx,eq⟩ <;>
        specialize allowed x hx <;> cases x <;> simp_all
    · intro allowed x mem
      cases x with
      | inl a => exact Or.inl ⟨a,allowed a (.inl ⟨_,mem,rfl⟩),rfl⟩
      | inr a => exact Or.inr ⟨a,allowed a (.inr ⟨_,mem,rfl⟩),rfl⟩
  · have eq : (pair game).endpoint (game.initial,game.initial) path =
        ((pair game).replay path).map Change.state := System.endpoint_eq ..
    rw [pair_endpoint] at eq
    cases left : game.endpoint game.initial (path.filterMap Sum.getLeft?) <;>
      cases right : game.endpoint game.initial (path.filterMap Sum.getRight?) <;>
      cases run : (pair game).replay path <;> simp [left,right,run] at eq ⊢ <;>
      simp [← eq,aliases,and_assoc]

omit [Hashable S] [DecidableEq A] in
private theorem combined {actions xs ys : List A} (ok : codec.Collision game canSave actions xs ys) :
    (pair game).Reaches (actions.map Sum.inl ++ actions.map Sum.inr)
      (codec.aliases canSave) (xs.map Sum.inl ++ ys.map Sum.inr) := by
  rw [pair_iff]
  have empty (zs : List A) : zs.filterMap (fun _ => (none : Option A)) = [] := by
    induction zs <;> simp_all
  simpa [List.filterMap_append,List.filterMap_map,Function.comp_def,empty] using ok

theorem findCollision_sound (actions : List A) (limit : Nat) :
    codec.CollisionSpec game canSave actions limit (codec.findCollision game canSave actions limit) := by
  unfold findCollision
  cases h : (pair game).findRoute (actions.map Sum.inl ++ actions.map Sum.inr)
      limit (codec.aliases canSave) <;>
    have cert := (pair game).findRoute_sound (actions := actions.map Sum.inl ++ actions.map Sum.inr)
      (goal := codec.aliases canSave) (limit := limit) h
  case found path =>
    refine ⟨(codec.pair_iff game canSave actions path).mp cert.1,?_,?_⟩
    · rw [path_length]
      exact cert.2.1
    · intro xs ys ok
      rw [path_length]
      simpa using cert.2.2 _ (codec.combined game canSave ok)
  case unreachable =>
    intro xs ys ok
    exact cert _ (codec.combined game canSave ok)
  case cutoff =>
    intro xs ys ok
    simpa using cert _ (codec.combined game canSave ok)
  case invalidCertificate => trivial

omit [DecidableEq S] [Hashable S] [DecidableEq A] [DecidableEq D] in
private theorem injective_of_no_collision {actions : List A}
    (cert : ∀ xs ys, ¬ codec.Collision game canSave actions xs ys)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions)
    {s t : S} (rs : game.Reachable s) (rt : game.Reachable t) (hs : canSave s) (ht : canSave t)
    (same : codec.encode s = codec.encode t) : s = t := by
  obtain ⟨xs,left,_,runLeft⟩ := game.covered_trace covers rs
  obtain ⟨ys,right,_,runRight⟩ := game.covered_trace covers rt
  apply Classical.byContradiction
  intro ne
  apply cert xs ys
  refine ⟨?_,s,t,by simp [System.endpoint_eq,runLeft],by simp [System.endpoint_eq,runRight],
    hs,ht,ne,same⟩
  intro a mem
  exact (List.mem_append.mp mem).elim (left a) (right a)

/-- Exhaustive collision search can establish injectivity even before a decoder is ready. -/
theorem injective_of_unreachable {actions : List A} {limit : Nat}
    (hit : codec.findCollision game canSave actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions)
    {s t : S} (rs : game.Reachable s) (rt : game.Reachable t) (hs : canSave s) (ht : canSave t)
    (same : codec.encode s = codec.encode t) : s = t := by
  have cert := codec.findCollision_sound game canSave actions limit
  rw [hit] at cert
  exact codec.injective_of_no_collision game canSave (actions := actions) cert covers rs rt hs ht same

section Indexed
variable [Hashable D]

private structure Index (S D : Type) [DecidableEq D] [Hashable D] where
  nearest : Std.HashMap D (S × Nat) := ∅
  best : Option (S × S × Nat) := none

-- When a new representative is closer, compare it with the old one before replacing it.
private def index (depth : Std.HashMap S Nat) : Index S D :=
  depth.fold (fun acc s d =>
    if !canSave s then acc else
    let key := codec.encode s
    match acc.nearest[key]? with
    | none => {acc with nearest := acc.nearest.insert key (s,d)}
    | some (t,n) =>
      let nearest := if d < n then acc.nearest.insert key (s,d) else acc.nearest
      let best := if acc.best.all (fun p => d+n < p.2.2) then some (s,t,d+n) else acc.best
      ⟨nearest,best⟩) {}

-- Every eligible state has a representative at least as close. A different state
-- in the same bucket must be far enough from the start to respect the bound.
private def checkBound (actions : List A) (depth : Std.HashMap S Nat)
    (nearest : Std.HashMap D (S × Nat)) (bound : Option Nat) :=
  game.excludes actions (fun _ => false) bound depth &&
    depth.toList.all fun (s,d) =>
      !canSave s || nearest[codec.encode s]?.any fun (t,n) =>
        n ≤ d && (s == t || bound.any (· ≤ d+n))

omit [DecidableEq A] in
private theorem bound_sound {actions : List A} {depth : Std.HashMap S Nat}
    {nearest : Std.HashMap D (S × Nat)} {bound : Option Nat}
    (ok : codec.checkBound game canSave actions depth nearest bound)
    {xs ys : List A} (hit : codec.Collision game canSave actions xs ys) :
    ∃ b, bound = some b ∧ b ≤ xs.length + ys.length := by
  obtain ⟨allowed,s,t,left,right,saveS,saveT,diff,same⟩ := hit
  obtain ⟨cert,rows⟩ := Bool.and_eq_true_iff.mp ok
  apply Classical.byContradiction
  intro no
  have short (b : Nat) (eq : bound = some b) : xs.length + ys.length < b :=
    Nat.lt_of_not_ge fun le => no ⟨b,eq,le⟩
  obtain ⟨d,ds,le⟩ := game.excludes_depth cert (fun a h => allowed a (List.mem_append_left _ h))
    (fun b eq => by have := short b eq; omega) left
  obtain ⟨n,dt,lt⟩ := game.excludes_depth cert (fun a h => allowed a (List.mem_append_right _ h))
    (fun b eq => by have := short b eq; omega) right
  have one := List.all_eq_true.mp rows (s,d) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ds)
  have two := List.all_eq_true.mp rows (t,n) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr dt)
  cases rep : nearest[codec.encode t]? with
  | none => simp [saveT,rep] at two
  | some p =>
    obtain ⟨u,k⟩ := p
    cases bound with
    | none => simp [saveS,saveT,same,rep] at one two; grind
    | some b => simp [saveS,saveT,same,rep] at one two; grind

private def confirm (actions xs ys : List A) :=
  (xs ++ ys).all actions.contains &&
    match game.endpoint game.initial xs, game.endpoint game.initial ys with
    | some s, some t => codec.aliases canSave (s,t)
    | _,_ => false

omit [Hashable S] [Hashable D] in
private theorem confirm_sound {actions xs ys : List A}
    (hit : codec.confirm game canSave actions xs ys) :
    codec.Collision game canSave actions xs ys := by
  obtain ⟨allowed,ok⟩ := Bool.and_eq_true_iff.mp hit
  refine ⟨by simpa only [List.all_eq_true,List.contains_iff_mem] using allowed,?_⟩
  cases left : game.endpoint game.initial xs <;>
    cases right : game.endpoint game.initial ys <;>
    simp [left,right,aliases,and_assoc] at ok ⊢
  exact ok

/-- Index eligible states by encoded data after one traversal of the game.
Use the same combined length limit as findCollision. Tied paths can differ. -/
def findCollisionIndexed (actions : List A) (limit : Nat) : CollisionResult A :=
  let (reached,depth) := game.exploreDepths actions limit
  let table := codec.index canSave depth
  let check := codec.checkBound game canSave actions depth table.nearest
  if let some (s,t,_) := table.best.filter (fun p => p.2.2 ≤ limit) then
    let xs := (reached.paths.getD s []).reverse
    let ys := (reached.paths.getD t []).reverse
    let length := xs.length + ys.length
    if length ≤ limit && codec.confirm game canSave actions xs ys && check (some length)
    then .found xs ys else .invalidCertificate
  else if reached.complete && table.best.isNone then
    if check none then .unreachable else .invalidCertificate
  else if check (some (limit+1)) then .cutoff else .invalidCertificate

theorem findCollisionIndexed_sound (actions : List A) (limit : Nat) :
    codec.CollisionSpec game canSave actions limit
      (codec.findCollisionIndexed game canSave actions limit) := by
  unfold findCollisionIndexed
  dsimp only
  split
  · split
    · rename_i pass
      obtain ⟨⟨len,valid⟩,bound⟩ := Bool.and_eq_true_iff.mp pass |>.imp_left Bool.and_eq_true_iff.mp
      refine ⟨codec.confirm_sound game canSave valid,of_decide_eq_true len,?_⟩
      intro xs ys hit
      simpa using codec.bound_sound game canSave bound hit
    · trivial
  · split
    · split
      · rename_i bound
        intro xs ys hit
        obtain ⟨_,eq,_⟩ := codec.bound_sound game canSave bound hit
        contradiction
      · trivial
    · split
      · rename_i bound
        intro xs ys hit
        simpa [Nat.succ_le_iff] using codec.bound_sound game canSave bound hit
      · trivial

/-- Exhaustive collision search can establish injectivity even before a decoder is ready. -/
theorem injective_of_indexed_unreachable {actions : List A} {limit : Nat}
    (hit : codec.findCollisionIndexed game canSave actions limit = .unreachable)
    (covers : ∀ s, game.Reachable s → ∀ a out, game.step s a = some out → a ∈ actions)
    {s t : S} (rs : game.Reachable s) (rt : game.Reachable t) (hs : canSave s) (ht : canSave t)
    (same : codec.encode s = codec.encode t) : s = t := by
  have cert := codec.findCollisionIndexed_sound game canSave actions limit
  rw [hit] at cert
  exact codec.injective_of_no_collision game canSave (actions := actions) cert covers rs rt hs ht same

end Indexed

section Reload
variable {V W : Type} (view : Observation S E V W)

/-- Interleave gameplay inputs with attempts to save and immediately reload. -/
inductive Command (Action : Type) where
  | input (action : Action)
  | reload
  deriving Repr, DecidableEq

def withReload : System S (Command A) E where
  initial := game.initial
  step s cmd :=
    match cmd with
    | .input a => game.step s a
    | .reload =>
      if canSave s then (codec.decode (codec.encode s)).map fun t => ⟨t,[]⟩
      else none

/-- A permitted save leaves the reference run untouched. -/
def reference : System S (Command A) E :=
  (SaveCodec.mk id some).withReload game canSave

omit [DecidableEq S] [Hashable S] [DecidableEq A] [DecidableEq D] in
theorem lossless_steps (ok : codec.Lossless game canSave) {s : S} (reach : game.Reachable s)
    (commands : List (Command A)) :
    (codec.withReload game canSave).runFrom s commands =
      (reference game canSave).runFrom s commands := by
  induction commands generalizing s with
  | nil => rfl
  | cons cmd rest ih =>
    rw [System.runFrom,System.runFrom]
    cases cmd with
    | input a =>
      cases step : game.step s a with
      | none => simp [reference,withReload,step]
      | some out =>
        have same := ih (s := out.state) (.next reach step)
        simp [reference,withReload,step] at same ⊢
        rw [same]
    | reload =>
      cases save : canSave s with
      | false => simp [reference,withReload,save]
      | true =>
        have same := ih reach
        simp [reference,withReload,save,ok s reach save] at same ⊢
        rw [same]

/-- The first permitted reload that fails to restore the exact state. Positions start at one. -/
structure ReloadLoss (S D : Type) where
  index : Nat
  state : S
  issue : Issue S D
  deriving Repr, DecidableEq

private def scanReloads (s : S) (offset : Nat) : List (Command A) → Option (ReloadLoss S D)
  | [] => none
  | .input a :: rest =>
    match game.step s a with
    | none => none
    | some out => scanReloads out.state (offset+1) rest
  | .reload :: rest =>
    if canSave s then
      match codec.diagnose s with
      | some issue => some ⟨offset+1,s,issue⟩
      | none => scanReloads s (offset+1) rest
    else none

/-- Inspect a supplied command log up to the first rejection or failed round trip. -/
def firstLoss (commands : List (Command A)) :=
  codec.scanReloads game canSave game.initial 0 commands

private def ReloadSpec (s : S) (offset : Nat) (commands : List (Command A))
    (result : Option (ReloadLoss S D)) : Prop :=
    let ref := reference game canSave
    let actual := codec.withReload game canSave
    match result with
    | none => view.steps ref s commands = view.steps actual s commands
    | some loss => ∃ n, loss.index = offset+n+1 ∧ commands[n]? = some .reload ∧
        ref.endpoint s (commands.take n) = some loss.state ∧
        actual.endpoint s (commands.take n) = some loss.state ∧
        canSave loss.state ∧ codec.diagnose loss.state = some loss.issue ∧
        view.steps ref s (commands.take n) = view.steps actual s (commands.take n)

omit [Hashable S] [DecidableEq A] [DecidableEq D] in
private theorem scanReloads_spec (s : S) (offset : Nat) (commands : List (Command A)) :
    codec.ReloadSpec game canSave view s offset commands
      (codec.scanReloads game canSave s offset commands) := by
  induction commands generalizing s offset with
  | nil => rfl
  | cons cmd rest ih =>
    have advance (out : Change S E)
        (l : (reference game canSave).step s cmd = some out)
        (r : (codec.withReload game canSave).step s cmd = some out) :
        codec.scanReloads game canSave s offset (cmd :: rest) =
        codec.scanReloads game canSave out.state (offset+1) rest →
        codec.ReloadSpec game canSave view s offset (cmd :: rest)
          (codec.scanReloads game canSave s offset (cmd :: rest)) := by
      intro eq
      rw [eq]
      have tail := ih out.state (offset+1)
      unfold ReloadSpec at tail ⊢
      cases h : codec.scanReloads game canSave out.state (offset+1) rest <;> rw [h] at tail
      case none => simp only [Observation.steps,l,r,tail]
      case some loss =>
        obtain ⟨n,idx,act,x,y,ok,issue,same⟩ := tail
        exact ⟨n+1,by omega,act,by simp [System.endpoint,l,x],by simp [System.endpoint,r,y],
          ok,issue,by simp [Observation.steps,l,r,same]⟩
    cases cmd with
    | input a =>
      cases h : game.step s a with
      | none => simp [ReloadSpec,scanReloads,h,Observation.steps,reference,withReload]
      | some out => exact advance out h h (by simp [scanReloads,h])
    | reload =>
      cases h : canSave s with
      | false => simp [ReloadSpec,scanReloads,h,Observation.steps,reference,withReload]
      | true =>
        cases issue : codec.diagnose s with
        | none =>
          exact advance ⟨s,[]⟩ (by simp [reference,withReload,h])
            (by simp [withReload,h,(codec.diagnose_iff s).mp issue])
            (by simp [scanReloads,h,issue])
        | some error =>
          unfold ReloadSpec
          rw [scanReloads]
          simp only [h,ite_true,issue]
          exact ⟨0,rfl,rfl,rfl,rfl,trivial,trivial,rfl⟩

omit [Hashable S] [DecidableEq A] [DecidableEq D] in
theorem firstLoss_sound {commands : List (Command A)} {loss : ReloadLoss S D}
    (hit : codec.firstLoss game canSave commands = some loss) :
    ∃ n, loss.index = n+1 ∧ commands[n]? = some .reload ∧
      (reference game canSave).endpoint game.initial (commands.take n) = some loss.state ∧
      (codec.withReload game canSave).endpoint game.initial (commands.take n) = some loss.state ∧
      canSave loss.state ∧ codec.diagnose loss.state = some loss.issue ∧
      view.record (reference game canSave) (commands.take n) =
        view.record (codec.withReload game canSave) (commands.take n) := by
  have cert := codec.scanReloads_spec game canSave view game.initial 0 commands
  unfold ReloadSpec at cert
  unfold firstLoss at hit
  rw [hit] at cert
  obtain ⟨n,idx,act,x,y,ok,issue,same⟩ := cert
  exact ⟨n,by simpa using idx,act,x,y,ok,issue,Prod.ext rfl same⟩

omit [Hashable S] [DecidableEq A] [DecidableEq D] in
theorem record_eq_of_no_loss {commands : List (Command A)}
    (hit : codec.firstLoss game canSave commands = none) :
    view.record (reference game canSave) commands =
      view.record (codec.withReload game canSave) commands := by
  have cert := codec.scanReloads_spec game canSave view game.initial 0 commands
  unfold ReloadSpec at cert
  unfold firstLoss at hit
  rw [hit] at cert
  exact Prod.ext rfl cert

variable [DecidableEq V] [DecidableEq W]

omit [Hashable S] [DecidableEq A] [DecidableEq D] in
/-- Visible drift requires an exact restoration failure at or before the first visible change. -/
theorem loss_of_drift {commands : List (Command A)}
    {d : Observation.Difference (Command A) V W}
    (hit : view.diagnose view (reference game canSave) (codec.withReload game canSave)
      commands = some d) :
    ∃ loss, codec.firstLoss game canSave commands = some loss ∧ loss.index ≤ d.index := by
  let ref := reference game canSave
  let actual := codec.withReload game canSave
  cases h : codec.firstLoss game canSave commands with
  | none =>
    have same := codec.record_eq_of_no_loss game canSave view h
    have no := (view.diagnose_iff view ref actual commands).mpr same
    cases hit.symm.trans no
  | some loss =>
    obtain ⟨n,idx,_,_,_,_,_,same⟩ := codec.firstLoss_sound game canSave view h
    have before := (view.diagnose_first view ref actual hit).2 n
    have lt : ¬ d.index ≤ n := fun le => (before.mpr le) same
    exact ⟨loss,rfl,by omega⟩

/-- Detect a change in observed gameplay, including failures that occur after later inputs
or multiple reloads. Each reload counts as one command. -/
def findDrift (actions : List A) (limit : Nat) :=
  view.findDifference view (reference game canSave) (codec.withReload game canSave)
    (.reload :: actions.map Command.input) limit

omit [DecidableEq D] in
theorem findDrift_sound {actions : List A} {limit : Nat} {result : RouteResult (Command A)}
    (hit : codec.findDrift game canSave view actions limit = result) :
    RouteResult.Spec (fun path => (∀ cmd ∈ path, cmd ∈ Command.reload :: actions.map Command.input) ∧
      view.record (reference game canSave) path ≠
        view.record (codec.withReload game canSave) path) limit result :=
  view.findDifference_sound view _ _ hit

section Intervention
omit [DecidableEq S] [Hashable S] [DecidableEq A] [DecidableEq D]

private def indexed (repair : Nat → Bool) : System S (Command A × Nat) E where
  initial := game.initial
  step s item :=
    if repair (item.2+1) then (reference game canSave).step s item.1
    else (codec.withReload game canSave).step s item.1

/-- Replay with exact restoration at selected one-based command positions. Inputs and
checkpoint permissions stay unchanged. -/
def repairRecord (repair : Nat → Bool) (commands : List (Command A)) :=
  view.record (codec.indexed game canSave repair) commands.zipIdx

omit [DecidableEq V] [DecidableEq W] in
private theorem indexed_steps (repair : Nat → Bool) (original : System S (Command A) E)
    (s : S) (commands : List (Command A)) (offset : Nat)
    (same : ∀ i, offset ≤ i → i < offset + commands.length → ∀ t cmd,
      (codec.indexed game canSave repair).step t (cmd,i) = original.step t cmd) :
    view.steps (codec.indexed game canSave repair) s (commands.zipIdx offset) =
      view.steps original s commands := by
  induction commands generalizing offset s with
  | nil => rfl
  | cons cmd rest ih =>
    simp only [List.length_cons] at same
    rw [List.zipIdx_cons,Observation.steps,Observation.steps,same offset (by omega) (by omega)]
    cases original.step s cmd with
    | none => rfl
    | some out =>
      exact congrArg (List.cons _) (ih out.state (offset+1) fun i lo hi =>
        same i (by omega) (by omega))

omit [DecidableEq V] [DecidableEq W] in
theorem repairRecord_all (commands : List (Command A)) :
    codec.repairRecord game canSave view (fun _ => true) commands =
      view.record (reference game canSave) commands := by
  exact Prod.ext rfl (codec.indexed_steps game canSave view _ _ game.initial commands 0
    (by intros; rfl))

omit [DecidableEq V] [DecidableEq W] in
theorem repairRecord_none (commands : List (Command A)) :
    codec.repairRecord game canSave view (fun _ => false) commands =
      view.record (codec.withReload game canSave) commands := by
  exact Prod.ext rfl (codec.indexed_steps game canSave view _ _ game.initial commands 0
    (by intros; rfl))

private def restores (commands : List (Command A)) (index : Nat) :=
  (view.diagnose view (codec.indexed game canSave (· == index))
    (codec.indexed game canSave (fun _ => true)) commands.zipIdx).isNone

/-- All single reloads whose exact restoration eliminates every observed difference
in this log. A matching log has no repairs. -/
def singleRepairs (commands : List (Command A)) : List Nat :=
  match view.diagnose view (reference game canSave) (codec.withReload game canSave) commands with
  | none => []
  | some d =>
    (commands.take d.index).zipIdx.filterMap fun
      | (.input _,_) => none
      | (.reload,i) => if codec.restores game canSave view commands (i+1) then some (i+1) else none

private theorem zip_take (commands : List (Command A)) (n : Nat) :
    (commands.take n).zipIdx = commands.zipIdx.take n := by
  apply List.ext_getElem?
  intro i
  by_cases h : i < n
  · simp [List.getElem?_take_of_lt h]
  · simp [List.getElem?_take, h]

omit [DecidableEq V] [DecidableEq W] in
private theorem unchanged_before {commands : List (Command A)} {index n : Nat}
    (later : n < index)
    (fixed : codec.repairRecord game canSave view (· == index) commands =
      view.record (reference game canSave) commands) :
    view.record (reference game canSave) (commands.take n) =
      view.record (codec.withReload game canSave) (commands.take n) := by
  have earlier := congrArg (fun p => p.2.take n) fixed
  simp only [repairRecord,Observation.record,← Observation.steps_take] at earlier
  rw [← zip_take commands n] at earlier
  refine Prod.ext rfl (earlier.symm.trans ?_)
  apply codec.indexed_steps game canSave view _ (codec.withReload game canSave)
    game.initial (commands.take n) 0
  intro i lo hi t cmd
  have len := List.length_take_le n commands
  have ne : i + 1 ≠ index := by omega
  simp [indexed,ne]

theorem mem_singleRepairs (commands : List (Command A)) (i : Nat) :
    i+1 ∈ codec.singleRepairs game canSave view commands ↔
      commands[i]? = some .reload ∧
      view.record (reference game canSave) commands ≠
        view.record (codec.withReload game canSave) commands ∧
      codec.repairRecord game canSave view (· == i+1) commands =
        view.record (reference game canSave) commands := by
  unfold singleRepairs
  cases hit : view.diagnose view (reference game canSave) (codec.withReload game canSave) commands with
  | none => simp [(view.diagnose_iff view _ _ commands).mp hit]
  | some d =>
    have diff := mt (view.diagnose_iff view (reference game canSave)
      (codec.withReload game canSave) commands).mpr (by simp [hit])
    have check : codec.restores game canSave view commands (i+1) ↔
        codec.repairRecord game canSave view (· == i+1) commands =
          view.record (reference game canSave) commands := by
      rw [← codec.repairRecord_all game canSave view commands]
      simp only [restores,Option.isNone_iff_eq_none,Observation.diagnose_iff,repairRecord]
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨⟨cmd,j⟩,mem,eq⟩
      cases cmd with
      | input => contradiction
      | reload =>
        dsimp only at eq
        split at eq
        case isFalse => contradiction
        rename_i ok
        have ji := Nat.succ.inj (Option.some.inj eq)
        subst j
        have lt := (List.mem_zipIdx mem).2.1
        have act := List.mem_zipIdx_iff_getElem?.mp mem
        simp only [Nat.zero_add,List.length_take] at lt
        rw [List.getElem?_take_of_lt (Nat.lt_of_lt_of_le lt (Nat.min_le_left _ _))] at act
        exact ⟨act,diff,check.mp ok⟩
    · rintro ⟨act,_,fixed⟩
      have lt : i < d.index := by
        apply Nat.lt_of_not_ge
        intro le
        have changed := ((view.diagnose_first view _ _ hit).2 i).mpr le
        exact changed (codec.unchanged_before game canSave view (Nat.lt_succ_self i) fixed)
      refine ⟨(.reload,i),List.mem_zipIdx_iff_getElem?.mpr ?_,?_⟩
      · simpa only [List.getElem?_take_of_lt lt] using act
      · simp [check.mpr fixed]

end Intervention

end Reload

end SaveCodec

namespace Migration
variable {S A E T B F D R : Type} (m : Migration S A E T B F)
  (source : SaveCodec S D) (target : SaveCodec T R)

/-- Read the old representation, convert the state and write the new representation. -/
def convertSave (data : D) : Option R := do
  let s ← source.decode data
  let t ← m.load s
  return target.encode t

/-- A converted save restores progress and supports any accepted old continuation.
Both formats must round-trip at their respective save points. -/
theorem resume_converted (old : System S A E) (updated : System T B F)
    (ok : m.Compatible old updated) {s : S} (reach : old.Reachable s)
    (read : source.decode (source.encode s) = some s)
    (write : ∀ t, m.load s = some t → target.decode (target.encode t) = some t)
    {path : List A} {out : Change S E} (run : old.runFrom s path = some out) :
    ∃ data t final, m.convertSave source target (source.encode s) = some data ∧
      target.decode data = some t ∧ m.preserves s t ∧
      updated.runFrom t (path.flatMap m.action) = some ⟨final,out.signals.flatMap m.event⟩ ∧
      m.load out.state = some final ∧ m.preserves out.state final := by
  obtain ⟨t,load,keep,_⟩ := ok s reach
  obtain ⟨final,finish,progress,replay⟩ := m.resume old updated ok reach load run
  exact ⟨target.encode t,t,final,by simp [convertSave,read,load],write t load,
    keep,replay,finish,progress⟩

end Migration
end Gamelib
