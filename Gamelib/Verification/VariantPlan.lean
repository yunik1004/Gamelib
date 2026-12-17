import Gamelib.Verification.Reachability.Search

namespace Gamelib

/-- Variants visible in each state and allowed changes across a game step. -/
structure VariantPlan (S A E V : Type) where
  available : S → List V
  allows : S → A → Change S E → V → V → Bool

namespace VariantPlan

variable {S A E V : Type} (p : VariantPlan S A E V) (game : System S A E)

/-- Retain each destination that has a predecessor in the current set. -/
def advance (s : S) (live : List V) (a : A) (out : Change S E) :=
  (p.available out.state).filter fun v => live.any fun u => p.allows s a out u v

/-- Keep the surviving variants in the search state, even on a return visit. -/
def monitor : System (S × List V) A E where
  initial := (game.initial,p.available game.initial)
  step current a := (game.step current.1 a).map fun out =>
    ⟨(out.state,p.advance current.1 current.2 a out),out.signals⟩

/-- A witness chooses a variant at every step and ends at the requested one. -/
def Follows (s : S) (v : V) : List A → V → Prop
  | [], last => v = last
  | a :: rest, last => ∃ out, game.step s a = some out ∧
      ∃ next ∈ p.available out.state, p.allows s a out v next ∧
        Follows out.state next rest last

def Possible (path : List A) (last : V) : Prop :=
  ∃ first ∈ p.available game.initial, p.Follows game game.initial first path last

private theorem endpoint_spec (s : S) (live : List V) (path : List A) :
    match (p.monitor game).endpoint (s,live) path with
    | none => game.endpoint s path = none
    | some (t,vs) => game.endpoint s path = some t ∧
        ∀ last, last ∈ vs ↔ ∃ first ∈ live, p.Follows game s first path last := by
  induction path generalizing s live with
  | nil => simp [System.endpoint,Follows]
  | cons a rest ih =>
    cases step : game.step s a with
    | none => simp [System.endpoint,monitor,step]
    | some out =>
      have move : (p.monitor game).step (s,live) a =
          some ⟨(out.state,p.advance s live a out),out.signals⟩ := by simp [monitor,step]
      rw [System.endpoint,move,System.endpoint,step]
      dsimp only
      specialize ih out.state (p.advance s live a out)
      cases h : (p.monitor game).endpoint (out.state,p.advance s live a out) rest with
      | none => rw [h] at ih; exact ih
      | some pair =>
        rw [h] at ih
        refine ⟨ih.1,fun last => ?_⟩
        rw [ih.2]
        simp only [advance,List.mem_filter,List.any_eq_true,Follows,step,Option.some.injEq]
        constructor
        · rintro ⟨next,⟨mem,first,seen,ok⟩,follow⟩
          exact ⟨first,seen,out,rfl,next,mem,ok,follow⟩
        · rintro ⟨first,seen,_,rfl,next,mem,ok,follow⟩
          exact ⟨next,⟨mem,first,seen,ok⟩,follow⟩

/-- A rejected input returns none. An empty list means the game accepted the
recording but no allowed variant sequence explains it. -/
def survivors (path : List A) :=
  ((p.monitor game).endpoint (p.monitor game).initial path).map Prod.snd

theorem survivors_spec (path : List A) :
    match p.survivors game path with
    | none => game.replay path = none
    | some vs => (game.replay path).isSome ∧ ∀ last, last ∈ vs ↔ p.Possible game path last := by
  have spec := p.endpoint_spec game game.initial (p.available game.initial) path
  unfold survivors
  change match ((p.monitor game).endpoint (game.initial,p.available game.initial) path).map Prod.snd with
    | none => _
    | some _ => _
  simp only [game.endpoint_eq] at spec
  unfold System.replay
  cases h : (p.monitor game).endpoint (game.initial,p.available game.initial) path with
  | none => rw [h] at spec; simpa using spec
  | some pair =>
    rw [h] at spec
    refine ⟨?_,spec.2⟩
    obtain ⟨out,ok,_⟩ := Option.map_eq_some_iff.mp spec.1
    exact Option.isSome_iff_exists.mpr ⟨out,ok⟩

theorem conflict_iff (path : List A) :
    p.survivors game path = some [] ↔
      (game.replay path).isSome ∧ ¬ ∃ last, p.Possible game path last := by
  have spec := p.survivors_spec game path
  cases h : p.survivors game path with
  | none =>
    rw [h] at spec
    simp [show game.replay path = none from spec]
  | some vs =>
    rw [h] at spec
    obtain ⟨ok,mem⟩ := spec
    simp only [Option.some.injEq,ok,true_and,← mem]
    cases vs <;> simp

variable [DecidableEq S] [Hashable S] [DecidableEq V] [Hashable V] [DecidableEq A]

/-- Find a shortest playable recording with no consistent choice of variants. -/
def findConflict (actions : List A) (limit : Nat) :=
  (p.monitor game).findRoute actions limit (fun state => state.2.isEmpty)

theorem findConflict_sound (actions : List A) (limit : Nat) :
    RouteResult.Spec (fun path => (∀ a ∈ path, a ∈ actions) ∧
      (game.replay path).isSome ∧ ¬ ∃ last, p.Possible game path last) limit
      (p.findConflict game actions limit) := by
  unfold findConflict
  apply RouteResult.Spec.transfer (System.findRoute_sound _ rfl)
  intro path
  apply and_congr_right
  intro _
  rw [← conflict_iff,survivors,System.endpoint_eq]
  unfold System.replay
  cases (p.monitor game).runFrom (p.monitor game).initial path <;> simp

end VariantPlan
end Gamelib
