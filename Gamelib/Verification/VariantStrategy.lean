import Gamelib.Verification.VariantPlan
import Gamelib.Verification.Response

namespace Gamelib.VariantPlan

variable {S A E V : Type} (p : VariantPlan S A E V) (game : System S A E)
  (actions : List A) (catalog : List V)

/-- A starting choice and a closed set of responses to every playable action.
The opening choice cannot depend on the player's first move. -/
def Maintainable : Prop :=
  ∃ keep : S → V → Prop,
    (∃ v ∈ catalog, v ∈ p.available game.initial ∧ keep game.initial v) ∧
    ∀ s u, keep s u → ∀ a ∈ actions, ∀ out, game.step s a = some out →
      ∃ v ∈ catalog, v ∈ p.available out.state ∧ p.allows s a out u v ∧ keep out.state v

variable [DecidableEq V]

/-- The extra opening round uses a missing state and a missing action.
Subsequent rounds store the game state and the variant already displayed. -/
def online : ResponseGame (Option (S × V)) (Option A) V where
  inputs := none :: actions.map some
  keys := catalog
  enabled
    | none, none => true
    | some (s,_), some a => (game.step s a).isSome
    | _, _ => false
  step
    | none, none, v =>
      if v ∈ p.available game.initial then some (some (game.initial,v)) else none
    | some (s,u), some a, v => do
      let out ← game.step s a
      if v ∈ p.available out.state ∧ p.allows s a out u v then
        some (some (out.state,v)) else none
    | _, _, _ => none

theorem maintainable_iff :
    p.Maintainable game actions catalog ↔
      ∃ P, (p.online game actions catalog).Safe P ∧ P none := by
  constructor
  · rintro ⟨keep,⟨v,key,mem,init⟩,closed⟩
    let P : Option (S × V) → Prop
      | none => True
      | some (s,u) => keep s u
    refine ⟨P,?_,trivial⟩
    intro state safe input use enabled
    cases state with
    | none =>
      cases input with
      | some => contradiction
      | none => exact ⟨v,key,some (game.initial,v),by simp [online,mem],init⟩
    | some current =>
      obtain ⟨s,u⟩ := current
      cases input with
      | none => contradiction
      | some a =>
        have use' : a ∈ actions := by simpa [online] using use
        obtain ⟨out,step⟩ := Option.isSome_iff_exists.mp
          (show (game.step s a).isSome from enabled)
        obtain ⟨w,k,m,ok,next⟩ := closed s u safe a use' out step
        exact ⟨w,k,some (out.state,w),by simp [online,step,m,ok],next⟩
  · rintro ⟨P,safe,initial⟩
    refine ⟨fun s v => P (some (s,v)),?_,?_⟩
    · obtain ⟨v,key,t,step,mem⟩ := safe none initial none (by simp [online]) rfl
      by_cases h : v ∈ p.available game.initial
      · simp [online,h] at step
        subst t
        exact ⟨v,key,h,mem⟩
      · simp [online,h] at step
    · intro s u keep a use out step
      obtain ⟨v,key,t,move,mem⟩ := safe (some (s,u)) keep (some a)
        (by simp [online,use]) (by simp [online,step])
      simp [online,step] at move
      obtain ⟨⟨m,ok⟩,rfl⟩ := move
      exact ⟨v,key,m,ok,mem⟩

variable [DecidableEq S] [Hashable S] [Hashable V]

/-- The depth counts game actions. The opening round is explored separately. -/
def strategy (limit : Nat) :=
  (p.online game actions catalog).synthesize none (limit+1)

theorem strategy_spec (limit : Nat) :
    let g := p.online game actions catalog
    match p.strategy game actions catalog limit with
    | .ready safe => none ∈ safe ∧ g.Safe (· ∈ safe) ∧ p.Maintainable game actions catalog
    | .impossible => ¬ p.Maintainable game actions catalog
    | .cutoff => ¬ g.closed (g.explored none (limit+1)) := by
  let g := p.online game actions catalog
  have spec := g.synthesize_spec none (limit+1)
  unfold strategy
  dsimp only
  cases h : g.synthesize none (limit+1) with
  | ready safe =>
    rw [h] at spec
    exact ⟨spec.1,spec.2.1,(p.maintainable_iff game actions catalog).mpr
      ⟨_,spec.2.1,spec.1⟩⟩
  | impossible =>
    rw [h] at spec
    exact mt (p.maintainable_iff game actions catalog).mp spec
  | cutoff => exact g.cutoff_not_closed h

variable [DecidableEq A] (safe : List (Option (S × V)))

/-- The first entry is the opening display. Each following entry is the
response to the corresponding action, chosen without access to later actions. -/
def display (path : List A) :=
  ((p.online game actions catalog).respond safe none (none :: path.map some)).map Prod.fst

/-- Check the exact displayed sequence against the game and transition rules. -/
def Tracks (s : S) (v : V) : List A → List V → Prop
  | [], [] => True
  | a :: rest, w :: vs => ∃ out, game.step s a = some out ∧ w ∈ catalog ∧
      w ∈ p.available out.state ∧ p.allows s a out v w ∧ Tracks out.state w rest vs
  | _, _ => False

omit [Hashable S] [Hashable V] in
private theorem continue_display
    (closed : (p.online game actions catalog).Safe (· ∈ safe))
    (s : S) (v : V) (mem : some (s,v) ∈ safe) (path : List A)
    (allowed : ∀ a ∈ path, a ∈ actions) (t : S) (run : game.endpoint s path = some t) :
    ∃ vs last, (p.online game actions catalog).respond safe (some (s,v)) (path.map some) =
        some (vs,some (t,last)) ∧ vs.length = path.length ∧
      p.Tracks game catalog s v path vs ∧ some (t,last) ∈ safe ∧
      (v :: vs).getLast? = some last := by
  induction path generalizing s v with
  | nil =>
    simp [System.endpoint] at run
    subst t
    exact ⟨[],v,rfl,rfl,trivial,mem,rfl⟩
  | cons a rest ih =>
    cases step : game.step s a with
    | none => simp [System.endpoint,step] at run
    | some out =>
      simp [System.endpoint,step] at run
      obtain ⟨w,key,u,reply,move,live⟩ := (p.online game actions catalog).reply_exists
        closed mem (i := some a) (by simp [online,allowed a (by simp)]) (by simp [online,step])
      simp [online,step] at move
      obtain ⟨⟨ok,edge⟩,rfl⟩ := move
      obtain ⟨vs,last,tail,len,follow,done,ending⟩ :=
        ih out.state w live (fun x m => allowed x (by simp [m])) run
      refine ⟨w :: vs,last,?_,by simp [len],⟨out,step,key,ok,edge,follow⟩,done,?_⟩
      · simp [ResponseGame.respond,reply,tail]
      · simpa using ending

theorem display_spec {limit : Nat} (ready : p.strategy game actions catalog limit = .ready safe)
    (path : List A) (allowed : ∀ a ∈ path, a ∈ actions) {out}
    (run : game.replay path = some out) :
    ∃ first vs, p.display game actions catalog safe path = some (first :: vs) ∧
      first ∈ catalog ∧ first ∈ p.available game.initial ∧ vs.length = path.length ∧
      p.Tracks game catalog game.initial first path vs ∧
      ∃ last, (first :: vs).getLast? = some last ∧ some (out.state,last) ∈ safe := by
  have spec := p.strategy_spec game actions catalog limit
  rw [ready] at spec
  obtain ⟨init,closed,_⟩ := spec
  obtain ⟨v,key,u,reply,move,live⟩ := (p.online game actions catalog).reply_exists
    closed init (i := none) (by simp [online]) rfl
  simp [online] at move
  obtain ⟨ok,rfl⟩ := move
  have endpoint : game.endpoint game.initial path = some out.state := by
    rw [System.endpoint_eq,show game.runFrom game.initial path = some out from run]
    rfl
  obtain ⟨vs,last,tail,len,follow,done,ending⟩ :=
    p.continue_display game actions catalog safe closed _ v live path allowed _ endpoint
  exact ⟨v,vs,by simp [display,ResponseGame.respond,reply,tail],key,ok,len,follow,last,ending,done⟩

omit [Hashable S] [Hashable V] in
theorem display_prefix (xs ys : List A) {choices}
    (run : p.display game actions catalog safe (xs ++ ys) = some choices) :
    ∃ earlier, p.display game actions catalog safe xs = some earlier ∧ earlier <+: choices := by
  unfold display at *
  rw [List.map_append,← List.cons_append,ResponseGame.respond_append] at run
  cases h : (p.online game actions catalog).respond safe none (none :: xs.map some) with
  | none => simp [h] at run
  | some pair =>
    obtain ⟨earlier,s⟩ := pair
    cases t : (p.online game actions catalog).respond safe s (ys.map some) with
    | none => simp [h,t] at run
    | some pair =>
      obtain ⟨later,_⟩ := pair
      simp [h,t] at run
      exact ⟨earlier,rfl,later,run⟩

end Gamelib.VariantPlan
