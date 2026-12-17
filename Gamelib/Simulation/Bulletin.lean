import Gamelib.Core.Foundation.Lists
import Gamelib.Core.History
import Gamelib.Simulation.Dynamics.Audit
import Gamelib.Simulation.Dynamics.Signals

namespace Gamelib

/-- A fixed display order and the value visible to one audience per key.
Return none for absent or hidden entries. -/
structure Bulletin (S K V : Type) where
  keys : List K
  read : S → K → Option V

namespace Bulletin

structure Notice (K V : Type) where
  key : K
  before : Option V
  after : Option V
  deriving Repr, DecidableEq, Hashable

variable {S K V A E : Type} (board : Bulletin S K V) [DecidableEq K]

def view (s : S) (k : K) : Option V :=
  if k ∈ board.keys then board.read s k else none

variable [DecidableEq V]

private def changes (ids : List K) (old new : K → Option V) : List (Notice K V) :=
  (ids.filter fun k => old k != new k).map fun k => ⟨k,old k,new k⟩

/-- Compare public values once per distinct key in first occurrence order. -/
def diff (before after : S) :=
  changes board.keys.eraseDups (board.read before) (board.read after)

theorem keys_diff (before after : S) :
    (board.diff before after).map Notice.key =
      board.keys.eraseDups.filter fun k => board.read before k != board.read after k := by
  simp [diff,changes,Function.comp_def]

theorem distinct (before after : S) : ((board.diff before after).map Notice.key).Nodup := by
  rw [keys_diff]
  exact List.Nodup.sublist List.filter_sublist (eraseDups_nodup board.keys)

theorem mem_diff (before after : S) (n : Notice K V) :
    n ∈ board.diff before after ↔ n.before = board.view before n.key ∧
      n.after = board.view after n.key ∧ n.before ≠ n.after := by
  obtain ⟨k,b,a⟩ := n
  simp [diff,changes,List.mem_eraseDups,view]
  grind

theorem silent_iff (before after : S) :
    board.diff before after = [] ↔ board.view before = board.view after := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro none
    funext k
    exact Classical.byContradiction fun ne =>
      none ⟨k,board.view before k,board.view after k⟩
        ((board.mem_diff ..).mpr ⟨rfl,rfl,ne⟩)
  · intro eq n mem
    obtain ⟨a,b,ne⟩ := (board.mem_diff ..).mp mem
    exact ne (by rw [a,b,eq])

/-- Internal changes cannot affect notices if both public views agree. -/
theorem diff_congr {s t u v : S} (before : board.view s = board.view u)
    (after : board.view t = board.view v) : board.diff s t = board.diff u v := by
  have eq (a b : S) (h : board.view a = board.view b) (k : K) (mem : k ∈ board.keys.eraseDups) :
      board.read a k = board.read b k := by
    simpa [view,List.mem_eraseDups.mp mem] using congrFun h k
  unfold diff changes
  have same := eq s u before
  have same' := eq t v after
  have f : board.keys.eraseDups.filter (fun k => board.read s k != board.read t k) =
      board.keys.eraseDups.filter (fun k => board.read u k != board.read v k) :=
    List.filter_congr fun k h => by rw [same k h,same' k h]
  rw [f]
  apply List.map_congr_left
  intro k h
  have inside := (List.mem_filter.mp h).1
  rw [same k inside,same' k inside]

/-- Apply one notice only if its old value matches and it changes the entry. -/
def applyNotice (current : K → Option V) (n : Notice K V) : Option (K → Option V) :=
  if current n.key = n.before ∧ n.before ≠ n.after then
    some (fun k => if k = n.key then n.after else current k)
  else none

private theorem apply_changes (ids : List K) (old new current : K → Option V)
    (distinct : ids.Nodup) (agree : ∀ k ∈ ids, current k = old k) :
    (changes ids old new).foldlM applyNotice current =
      some (fun k => if k ∈ ids then new k else current k) := by
  induction ids generalizing current with
  | nil => simp [changes]
  | cons k ks ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    rw [List.forall_mem_cons] at agree
    by_cases same : old k = new k
    · have skip : changes (k::ks) old new = changes ks old new := by simp [changes,same]
      rw [skip,ih current nd agree.2]
      congr 1
      funext a
      simp
      grind
    · have take : changes (k::ks) old new = ⟨k,old k,new k⟩ :: changes ks old new := by
        simp [changes,same]
      let next := fun a => if a = k then new k else current a
      have step : applyNotice current ⟨k,old k,new k⟩ = some next := by
        simp [applyNotice,agree.1,same,next]
      have rest : ∀ a ∈ ks, next a = old a := by
        intro a mem
        have ne : a ≠ k := by grind
        simp [next,ne,agree.2 a mem]
      rw [take,List.foldlM_cons,step]
      change (changes ks old new).foldlM applyNotice next = _
      rw [ih next nd rest]
      congr 1
      funext a
      simp [next]
      grind

theorem apply_diff (before after : S) :
    (board.diff before after).foldlM applyNotice (board.view before) =
      some (board.view after) := by
  unfold diff
  rw [apply_changes _ _ _ _ (eraseDups_nodup _) (by simp [view,List.mem_eraseDups]; grind)]
  congr 1
  funext k
  simp [List.mem_eraseDups,view]
  split <;> simp_all

theorem reject_repeat {current next : K → Option V} {n : Notice K V}
    (ok : applyNotice current n = some next) : applyNotice next n = none := by
  unfold applyNotice at ok
  split at ok
  · rename_i h
    cases ok
    simp [applyNotice,Ne.symm h.2]
  · contradiction

/-- Emit only public notices. The underlying game still owns the state
and decides whether each input succeeds. -/
def system (game : System S A E) : System S A (Notice K V) :=
  ⟨game.initial,fun s a => (game.step s a).map fun c => ⟨c.state,board.diff s c.state⟩⟩

theorem endpoint_eq (game : System S A E) (s : S) (path : List A) :
    (board.system game).endpoint s path = game.endpoint s path := by
  induction path generalizing s with
  | nil => rfl
  | cons a path ih =>
    rw [System.endpoint,System.endpoint]
    have step : (board.system game).step s a =
        (game.step s a).map fun c => ⟨c.state,board.diff s c.state⟩ := rfl
    rw [step]
    cases game.step s a with
    | none => rfl
    | some c => exact ih c.state

/-- Reconstruct the final public view from the initial view and the
ordered notices. No access to intermediate private states is needed. -/
theorem apply_run (game : System S A E) {s : S} {path : List A}
    {out : Change S (Notice K V)} (ok : (board.system game).runFrom s path = some out) :
    out.signals.foldlM applyNotice (board.view s) = some (board.view out.state) := by
  have step : ∀ t a c, (board.system game).step t a = some c →
      c.signals.foldlM applyNotice (board.view t) = some (board.view c.state) := by
    intro t a c h
    obtain ⟨source,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact board.apply_diff t source.state
  exact ((board.system game).audit_runFrom (fun _ => True) board.view applyNotice
    (fun t a c _ h => ⟨trivial,step t a c h⟩) trivial ok).2

/-- Retain each accepted step's game signals and append one batch of
public notices, even when no display key changes. Rejected inputs still fail. -/
def withNotices (game : System S A E) : System S A (E ⊕ List (Notice K V)) where
  initial := game.initial
  step s a := (game.step s a).map fun c =>
    ⟨c.state,c.signals.map Sum.inl ++ [.inr (board.diff s c.state)]⟩

theorem withNotices_game (game : System S A E) (s : S) (path : List A) :
    game.runFrom s path = ((board.withNotices game).runFrom s path).map
      fun c => ⟨c.state,c.signals.filterMap Sum.getLeft?⟩ := by
  apply System.runFrom_filterMap
  intro t a
  cases h : game.step t a <;> simp [withNotices,h,Function.comp_def,List.filterMap_append,
    List.filterMap_map,List.filterMap_cons,Sum.getLeft?]

omit [DecidableEq K] [DecidableEq V] in
private theorem batches (events : List E) (batch : List (Notice K V))
    (tail : List (E ⊕ List (Notice K V))) :
    (events.map Sum.inl ++ Sum.inr batch :: tail).filterMap Sum.getRight? =
      batch :: tail.filterMap Sum.getRight? := by
  have empty : (events.map Sum.inl : List (E ⊕ List (Notice K V))).filterMap Sum.getRight? = [] :=
    List.filterMap_eq_nil_iff.mpr (by simp [Sum.getRight?])
  rw [List.filterMap_append,empty]
  rfl

theorem withNotices_public (game : System S A E) (s : S) (path : List A) :
    (board.system game).runFrom s path = ((board.withNotices game).runFrom s path).map
      fun c => ⟨c.state,(c.signals.filterMap Sum.getRight?).flatten⟩ := by
  induction path generalizing s with
  | nil => rfl
  | cons a path ih =>
    rw [System.runFrom,System.runFrom]
    cases h : game.step s a with
    | none => simp [withNotices,system,h]
    | some c =>
      simp only [system,withNotices,h,Option.map_some,Option.bind_eq_bind,Option.bind_some]
      have eq := ih c.state
      unfold system withNotices at eq
      rw [eq]
      cases tail : (board.withNotices game).runFrom c.state path <;>
        unfold withNotices at tail <;> rw [tail] <;> simp

/-- The UI receives exactly one batch per input on a successful run. It
can reconstruct the final display from these batches and the initial view. -/
theorem withNotices_spec (game : System S A E) {s : S} {path : List A}
    {out : Change S (E ⊕ List (Notice K V))}
    (ok : (board.withNotices game).runFrom s path = some out) :
    let batches := out.signals.filterMap Sum.getRight?
    batches.length = path.length ∧
      batches.flatten.foldlM applyNotice (board.view s) = some (board.view out.state) := by
  constructor
  · induction path generalizing s out with
    | nil => simp [System.runFrom] at ok; cases ok; rfl
    | cons a path ih =>
      cases h : game.step s a with
      | none => simp [System.runFrom,withNotices,h] at ok
      | some c =>
        cases tail : (board.withNotices game).runFrom c.state path with
        | none =>
          simp [withNotices] at tail
          simp [System.runFrom,withNotices,h,tail] at ok
        | some rest =>
          have len := ih tail
          simp [withNotices] at tail
          simp [System.runFrom,withNotices,h,tail] at ok
          subst out
          simp only [batches,List.length_cons,len]
  · have run := board.withNotices_public game s path
    rw [ok] at run
    exact board.apply_run game run

/-- Compare display updates only on accepted traces. A missing batch
differs from an empty batch at a silent step. -/
inductive BatchAudit (K V : Type) where
  | rejected
  | matched
  | mismatch (first : TraceDiff (List (Notice K V)))
  deriving Repr, DecidableEq

/-- Check the ordered public batches against the model, starting at index zero.
Rejection takes precedence over differences in the accepted prefix. -/
def auditBatches (game : System S A E) (s : S) (path : List A)
    (actual : List (List (Notice K V))) : BatchAudit K V :=
  match (board.withNotices game).runFrom s path with
  | none => .rejected
  | some c =>
    match TraceDiff.find (c.signals.filterMap Sum.getRight?) actual with
    | none => .matched
    | some d => .mismatch d

theorem auditBatches_spec (game : System S A E) (s : S) (path : List A)
    (actual : List (List (Notice K V))) :
    match (board.withNotices game).runFrom s path with
    | none => board.auditBatches game s path actual = .rejected ∧ game.runFrom s path = none
    | some c =>
      let expected := c.signals.filterMap Sum.getRight?
      match board.auditBatches game s path actual with
      | .rejected => False
      | .matched => expected = actual ∧ actual.length = path.length ∧
          actual.flatten.foldlM applyNotice (board.view s) = some (board.view c.state)
      | .mismatch d => expected.take d.index = actual.take d.index ∧
          expected[d.index]? = d.expected ∧ actual[d.index]? = d.actual ∧ d.expected ≠ d.actual := by
  unfold auditBatches
  cases run : (board.withNotices game).runFrom s path with
  | none => simp [board.withNotices_game game s path,run]
  | some c =>
    have spec := TraceDiff.find_spec (c.signals.filterMap Sum.getRight?) actual
    dsimp only
    cases hit : TraceDiff.find (c.signals.filterMap Sum.getRight?) actual <;> rw [hit] at spec <;> dsimp only at spec ⊢
    · exact ⟨spec,by rw [← spec]; exact board.withNotices_spec game run⟩
    · exact spec

end Bulletin
end Gamelib
