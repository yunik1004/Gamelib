import Gamelib.Verification.Reachability.Explore
import Gamelib.Verification.Reachability.Permitted

/-! Resume breadth-first exploration at a state boundary, keeping the discovery queue and paths. -/

namespace Gamelib.System
variable {S A E : Type} [BEq S] [Hashable S] (game : System S A E) (choices : S → List A)

/-- An immutable search cursor for one game and action menu. Keep the latest
cursor to reuse the queue and hash table between batches. -/
structure Exploration (game : System S A E) (choices : S → List A) where
  private mk ::
  /-- States in first-discovery order. The unexpanded suffix is the FIFO queue. -/
  discovered : Array S
  /-- Number of states whose entire action list has been processed. -/
  expanded : Nat
  private paths : Std.HashMap S (List A)
  private valid : ∀ s path, paths[s]? = some path →
    game.Permitted choices game.initial path.reverse ∧
      game.endpoint game.initial path.reverse = some s

variable [LawfulBEq S]

/-- Discover only the initial state. The first expansion consumes one unit
of budget, even when that state has no actions. -/
def beginExploreBy : Exploration game choices :=
  ⟨#[game.initial],0,(∅ : Std.HashMap S (List A)).insert game.initial [],by
    intro s path hit
    simp [Std.HashMap.getElem?_insert] at hit
    obtain ⟨rfl,rfl⟩ := hit
    simp [Permitted,endpoint]⟩

/-- Use the same ordered actions at every state. -/
def beginExplore (actions : List A) := game.beginExploreBy (fun _ => actions)

namespace Exploration
variable {game choices} (cursor : Exploration game choices)

def pending := cursor.discovered.size - cursor.expanded

def complete := decide (cursor.discovered.size ≤ cursor.expanded)

/-- Read paths without consuming the remaining queue. A missing destination
can still be discovered while the queue is nonempty. -/
def snapshot : Reachability S A := ⟨cursor.paths,cursor.complete⟩

def route (target : S) := cursor.snapshot.route target

omit [LawfulBEq S] in
theorem route_sound {target : S} {path : List A} (h : cursor.route target = some path) :
    game.Permitted choices game.initial path ∧ game.endpoint game.initial path = some target := by
  obtain ⟨rev,hit,rfl⟩ := Option.map_eq_some_iff.mp h
  exact cursor.valid target rev hit

private def discover (s : S) (rev : List A)
    (ok : game.Permitted choices game.initial rev.reverse ∧
      game.endpoint game.initial rev.reverse = some s) (a : {a // a ∈ choices s}) :
    Exploration game choices :=
  match step : game.step s a.val with
  | none => cursor
  | some out =>
    if cursor.paths.contains out.state then cursor
    else ⟨cursor.discovered.push out.state,cursor.expanded,
      cursor.paths.insert out.state (a.val :: rev),by
        intro t path found
        rw [Std.HashMap.getElem?_insert] at found
        split at found
        · rename_i same
          cases beq_iff_eq.mp same
          cases found
          rw [List.reverse_cons,game.permitted_append choices ok.2,game.endpoint_append,ok.2]
          exact ⟨⟨ok.1,by simp [Permitted,a.property]⟩,by simp [endpoint,step]⟩
        · exact cursor.valid t path found⟩

private def expand : Exploration game choices :=
  match cursor.discovered[cursor.expanded]? with
  | none => cursor
  | some s =>
    match h : cursor.paths[s]? with
    | none => cursor
    | some rev =>
      (choices s).attach.foldl (fun acc a => acc.discover s rev (cursor.valid s rev h) a)
        {cursor with expanded := cursor.expanded + 1}

/-- Expand at most `budget` states in FIFO order. Within one state, try all
actions in menu order. Rejections and repeated destinations enqueue nothing.
Stop as soon as the queue empties. A budget counts states, not transitions. -/
def resume (cursor : Exploration game choices) : Nat → Exploration game choices
  | 0 => cursor
  | n+1 => if cursor.complete then cursor else resume cursor.expand n

@[simp] theorem resume_zero : cursor.resume 0 = cursor := rfl

theorem resume_complete (h : cursor.complete) (budget : Nat) :
    cursor.resume budget = cursor := by
  cases budget <;> simp [resume,h]

/-- Splitting the budget preserves the entire cursor, including route ties
and the order of states still awaiting expansion. -/
theorem resume_add (a b : Nat) :
    cursor.resume (a+b) = (cursor.resume a).resume b := by
  induction a generalizing cursor with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add,resume,resume]
    by_cases h : cursor.complete
    · simp [h,cursor.resume_complete h b]
    · simp [h,ih]

private def Keeps (old new : Exploration game choices) : Prop :=
  old.discovered.toList <+: new.discovered.toList ∧
    ∀ (s : S) rev, old.paths[s]? = some rev → new.paths[s]? = some rev

omit [LawfulBEq S] in
private theorem Keeps.trans {x y z : Exploration game choices} (a : x.Keeps y) (b : y.Keeps z) :
    x.Keeps z := ⟨a.1.trans b.1,fun s rev hit => b.2 s rev (a.2 s rev hit)⟩

private theorem expand_keeps : cursor.Keeps cursor.expand := by
  unfold expand
  split
  · exact ⟨List.prefix_refl _,fun _ _ => id⟩
  split
  · exact ⟨List.prefix_refl _,fun _ _ => id⟩
  apply List.foldlRecOn (motive := cursor.Keeps)
  · exact ⟨List.prefix_refl _,fun _ _ => id⟩
  intro acc ih a _
  apply ih.trans
  unfold discover
  split
  · exact ⟨List.prefix_refl _,fun _ _ => id⟩
  split
  · exact ⟨List.prefix_refl _,fun _ _ => id⟩
  rename_i fresh
  refine ⟨by simp,?_⟩
  intro s rev hit
  rw [Std.HashMap.getElem?_insert]
  split
  · rename_i eq
    cases beq_iff_eq.mp eq
    simp [Std.HashMap.contains_iff_mem,Std.HashMap.mem_iff_isSome_getElem?,hit] at fresh
  · exact hit

/-- A later batch only appends discoveries. Every existing route stays unchanged. -/
theorem resume_preserves (budget : Nat) :
    cursor.discovered.toList <+: (cursor.resume budget).discovered.toList ∧
    ∀ s path, cursor.route s = some path → (cursor.resume budget).route s = some path := by
  have keep : cursor.Keeps (cursor.resume budget) := by
    induction budget generalizing cursor with
    | zero => exact ⟨List.prefix_refl _,fun _ _ => id⟩
    | succ n ih =>
      rw [resume]
      split
      · exact ⟨List.prefix_refl _,fun _ _ => id⟩
      · exact cursor.expand_keeps.trans (ih _)
  refine ⟨keep.1,?_⟩
  intro s path ok
  obtain ⟨rev,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact Option.map_eq_some_iff.mpr ⟨rev,keep.2 s rev hit,rfl⟩

end Exploration
end Gamelib.System
