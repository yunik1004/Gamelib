import Gamelib.Simulation.Dynamics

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

end Bulletin
end Gamelib
