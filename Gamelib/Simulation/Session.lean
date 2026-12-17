import Gamelib.Simulation.Submission

namespace Gamelib

structure Snapshot (S : Type) where
  turn : Nat
  state : S
  deriving DecidableEq, Repr

/-- The authenticated player identity comes from the caller, separately from the submission. -/
structure Session (P S A : Type) where
  players : List P
  authorized : S → P → A → Bool
  resolve : S → List (P × A) → Option S

/-- A rejected turn reports the first failing validation stage. -/
inductive RoundIssue (P : Type) where
  | identity (authenticated claimed : P)
  | invalidRoster
  | wrongTurn (sender : P) (actual : Nat)
  | participants (missing duplicate unexpected : List P)
  | unauthorized (player : P)
  | rejected
  deriving Repr, DecidableEq

structure RoundFailure (P S : Type) where
  before : Snapshot S
  issue : RoundIssue P
  deriving Repr, DecidableEq

namespace Session
variable {P S A : Type} [DecidableEq P] (session : Session P S A)

private def mismatch (turn : Nat) (cmds : List (Submission P A)) : RoundIssue P :=
  if session.players.isEmpty || !decide session.players.Nodup then .invalidRoster
  else match cmds.find? (fun c => c.round != turn) with
    | some c => .wrongTurn c.sender c.round
    | none =>
      let ids := cmds.map Submission.sender
      let unique := ids.eraseDups
      .participants (session.players.filter (!ids.contains ·))
        (unique.filter fun p => ids.count p > 1) (unique.filter (!session.players.contains ·))

def checkOrders (base : Snapshot S) (packets : List (P × Submission P A)) :
    Except (RoundIssue P) (List (P × A)) :=
  match packets.find? (fun x => x.1 != x.2.sender) with
  | some (p,c) => .error (.identity p c.sender)
  | none =>
    let cmds := packets.map Prod.snd
    match collectRound session.players base.turn cmds with
    | none => .error (session.mismatch base.turn cmds)
    | some ordered =>
      match ordered.find? (fun x => !session.authorized base.state x.1 x.2) with
      | some (p,_) => .error (.unauthorized p)
      | none => .ok ordered

def orders (base : Snapshot S) (packets : List (P × Submission P A)) :
    Option (List (P × A)) :=
  (session.checkOrders base packets).toOption

def advance (base : Snapshot S) (packets : List (P × Submission P A)) :
    Option (Snapshot S) := do
  let ordered ← session.orders base packets
  let next ← session.resolve base.state ordered
  return ⟨base.turn+1,next⟩

theorem advance_eq (base : Snapshot S) (xs ys : List (P × Submission P A))
    (same : session.orders base xs = session.orders base ys) :
    session.advance base xs = session.advance base ys := by
  unfold advance
  rw [same]

def replay (base : Snapshot S) (rounds : List (List (P × Submission P A))) :=
  rounds.foldlM session.advance base

theorem orders_iff (base : Snapshot S) (packets : List (P × Submission P A))
    (ordered : List (P × A)) :
    session.orders base packets = some ordered ↔
      (∀ packet ∈ packets, packet.1 = packet.2.sender) ∧
      collectRound session.players base.turn (packets.map Prod.snd) = some ordered ∧
      ∀ x ∈ ordered, session.authorized base.state x.1 x.2 = true := by
  have auth : (packets.find? (fun x => x.1 != x.2.sender)) = none ↔
      ∀ x ∈ packets, x.1 = x.2.sender := by simp [List.find?_eq_none]
  have allowed : (ordered.find? (fun x => !session.authorized base.state x.1 x.2)) = none ↔
      ∀ x ∈ ordered, session.authorized base.state x.1 x.2 = true := by simp [List.find?_eq_none]
  rw [← auth,← allowed]
  unfold orders checkOrders
  split
  · rename_i eq; rw [eq]; simp [Except.toOption]
  · dsimp only
    split
    · rename_i eq; rw [eq]; simp [Except.toOption]
    · split <;> simp_all [Except.toOption] <;> grind

theorem orders_perm (base : Snapshot S) {xs ys : List (P × Submission P A)}
    (perm : xs.Perm ys) : session.orders base xs = session.orders base ys := by
  apply Option.ext
  intro ordered
  rw [orders_iff,orders_iff,collectRound_perm _ _ (perm.map Prod.snd)]
  simp only [perm.mem_iff]

theorem advance_perm (base : Snapshot S) {xs ys : List (P × Submission P A)}
    (perm : xs.Perm ys) : session.advance base xs = session.advance base ys :=
  session.advance_eq base xs ys (session.orders_perm base perm)

theorem advance_turn {base out : Snapshot S} {packets : List (P × Submission P A)}
    (h : session.advance base packets = some out) : out.turn = base.turn+1 := by
  simp [advance,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,rfl⟩ := h
  rfl

/-- Permute packets within each turn while preserving turn order. -/
theorem replay_perm (base : Snapshot S) {xs ys : List (List (P × Submission P A))}
    (len : xs.length = ys.length) (perm : ∀ pair ∈ xs.zip ys, pair.1.Perm pair.2) :
    session.replay base xs = session.replay base ys := by
  unfold replay
  induction xs generalizing ys base with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have head : x.Perm y := perm (x,y) (by simp)
      have tail := fun pair (h : pair ∈ xs.zip ys) => perm pair (by simp [h])
      simp only [List.foldlM_cons,session.advance_perm base head]
      cases session.advance base y with
      | none => rfl
      | some next => exact ih next (by simpa using len) tail

theorem replay_turn {base out : Snapshot S} {rounds : List (List (P × Submission P A))}
    (h : session.replay base rounds = some out) : out.turn = base.turn + rounds.length := by
  unfold replay at h
  induction rounds generalizing base with
  | nil => simp at h; simp [h]
  | cons xs rounds ih =>
    cases step : session.advance base xs with
    | none => simp [step] at h
    | some next =>
      simp [step] at h
      have := ih h
      have := session.advance_turn step
      simp
      omega

/-- Resolve one complete set of orders against the same starting snapshot. -/
def checkRound (base : Snapshot S) (packets : List (P × Submission P A)) :
    Except (RoundIssue P) (Snapshot S) :=
  match session.checkOrders base packets with
  | .error issue => .error issue
  | .ok ordered =>
    match session.resolve base.state ordered with
    | none => .error .rejected
    | some state => .ok ⟨base.turn+1,state⟩

theorem checkRound_eq (base : Snapshot S) (packets : List (P × Submission P A)) :
    (session.checkRound base packets).toOption = session.advance base packets := by
  unfold checkRound advance orders
  cases session.checkOrders base packets with
  | error => rfl
  | ok ordered => cases res : session.resolve base.state ordered <;> simp [Except.toOption,res]

/-- Stop at the first rejected round and retain its unmodified input snapshot. -/
def replayChecked (base : Snapshot S) :
    List (List (P × Submission P A)) → Except (RoundFailure P S) (Snapshot S)
  | [] => .ok base
  | packets::rounds =>
    match session.checkRound base packets with
    | .error issue => .error ⟨base,issue⟩
    | .ok next => replayChecked next rounds

theorem replayChecked_eq (base : Snapshot S) (rounds : List (List (P × Submission P A))) :
    (session.replayChecked base rounds).toOption = session.replay base rounds := by
  induction rounds generalizing base with
  | nil => rfl
  | cons packets rest ih =>
    rw [replayChecked,replay,List.foldlM_cons,← session.checkRound_eq]
    cases session.checkRound base packets with
    | error => rfl
    | ok next => exact ih next

theorem first_rejection {base : Snapshot S} {rounds : List (List (P × Submission P A))}
    {failure : RoundFailure P S} (h : session.replayChecked base rounds = .error failure) :
    ∃ prior packets rest, rounds = prior ++ packets::rest ∧
      session.replay base prior = some failure.before ∧
      session.checkRound failure.before packets = .error failure.issue := by
  induction rounds generalizing base with
  | nil => contradiction
  | cons packets rest ih =>
    rw [replayChecked] at h
    cases step : session.checkRound base packets with
    | error issue =>
      simp [step] at h
      subst failure
      exact ⟨[],packets,rest,rfl,rfl,step⟩
    | ok next =>
      simp [step] at h
      obtain ⟨prior,failed,tail,rfl,good,bad⟩ := ih h
      refine ⟨packets::prior,failed,tail,rfl,?_,bad⟩
      rw [replay,List.foldlM_cons,← session.checkRound_eq,step]
      exact good

/-- Rebuild from an authoritative checkpoint. Reject stale, incomplete or divergent histories. -/
def reconnect [DecidableEq S] (player : P) (base current : Snapshot S)
    (rounds : List (List (P × Submission P A))) : Option (Snapshot S) :=
  if session.players.contains player && session.replay base rounds == some current
  then some current else none

theorem reconnect_iff [DecidableEq S] (p : P) (base current restored : Snapshot S)
    (rounds : List (List (P × Submission P A))) :
    session.reconnect p base current rounds = some restored ↔
      p ∈ session.players ∧ session.replay base rounds = some current ∧ current = restored := by
  simp [reconnect,and_assoc]

/-- Replaying a suffix from the intermediate checkpoint gives the same result
as replaying the whole history, including when either part fails. -/
theorem replay_append (base : Snapshot S) (xs ys : List (List (P × Submission P A))) :
    session.replay base (xs ++ ys) =
      (session.replay base xs).bind fun mid => session.replay mid ys := by
  unfold replay
  induction xs generalizing base with
  | nil => rfl
  | cons packets rest ih =>
    simp only [List.cons_append,List.foldlM_cons]
    cases session.advance base packets with
    | none => rfl
    | some next => exact ih next

theorem reconnect_perm [DecidableEq S] (p : P) (base current : Snapshot S)
    {xs ys : List (List (P × Submission P A))}
    (len : xs.length = ys.length) (perm : ∀ pair ∈ xs.zip ys, pair.1.Perm pair.2) :
    session.reconnect p base current xs = session.reconnect p base current ys := by
  simp only [reconnect,session.replay_perm base len perm]

theorem reconnect_suffix [DecidableEq S] (p : P) {base mid : Snapshot S}
    (current : Snapshot S) {prior : List (List (P × Submission P A))}
    (verified : session.replay base prior = some mid) (rest : List (List (P × Submission P A))) :
    session.reconnect p base current (prior ++ rest) = session.reconnect p mid current rest := by
  simp [reconnect,session.replay_append,verified]

end Session
end Gamelib
