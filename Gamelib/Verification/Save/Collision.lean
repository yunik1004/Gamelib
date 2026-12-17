import Gamelib.Verification.Save.Basic
import Gamelib.Verification.Reachability.Search
import Gamelib.Verification.Reachability.Explore
import Gamelib.Verification.Reachability.Exclusion
import Gamelib.Verification.Reachability.Path
import Std.Data.HashMap

namespace Gamelib.SaveCodec
variable {S D A E : Type} (codec : SaveCodec S D) (game : System S A E)
  (canSave : S → Bool)

variable [DecidableEq S]
variable [Hashable S] [DecidableEq A]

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

omit [DecidableEq S] [Hashable S] [DecidableEq A] [DecidableEq D] in
/-- At least one of two colliding checkpoints must fail exact restoration. -/
theorem collision_loss {actions xs ys : List A}
    (hit : codec.Collision game canSave actions xs ys) :
    ∃ path ∈ [xs,ys], ∃ out, game.replay path = some out ∧ canSave out.state ∧
      codec.decode (codec.encode out.state) ≠ some out.state := by
  obtain ⟨_,s,t,left,right,hs,ht,diff,same⟩ := hit
  rw [System.endpoint_eq] at left right
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp right
  by_cases ok : codec.decode (codec.encode x.state) = some x.state
  · refine ⟨ys,by simp,y,hy,ht,fun other => diff ?_⟩
    rw [same,other] at ok
    exact (Option.some.inj ok).symm
  · exact ⟨xs,by simp,x,hx,hs,ok⟩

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

/-- Successful searches agree on the combined minimum, even at different limits.
The two witnesses can use different paths. -/
theorem collision_length_eq {actions xs ys us vs : List A} {limit bound : Nat}
    (pairHit : codec.findCollision game canSave actions limit = .found xs ys)
    (indexHit : codec.findCollisionIndexed game canSave actions bound = .found us vs) :
    xs.length + ys.length = us.length + vs.length := by
  have left := codec.findCollision_sound game canSave actions limit
  have right := codec.findCollisionIndexed_sound game canSave actions bound
  rw [pairHit,CollisionSpec] at left
  rw [indexHit,CollisionSpec] at right
  exact Nat.le_antisymm (left.2.2 _ _ right.1) (right.2.2 _ _ left.1)

end Indexed

end Gamelib.SaveCodec
