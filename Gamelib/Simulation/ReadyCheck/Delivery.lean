import Gamelib.Simulation.ReadyCheck.Sequenced

/-! Replay ready votes in delivery order, ignoring rejected packets. -/

namespace Gamelib.ReadyCheck.Sequenced

/-- The receiver supplies the authenticated identity separately from the vote. -/
structure Packet (P : Type) where
  authenticated : P
  serial : Nat
  vote : Submission P Bool

variable {P : Type} [DecidableEq P] (s : Sequenced P)

/-- Process a single round without starting the next one. A rejected packet
leaves the state intact and does not block later packets. -/
def deliver (packets : List (Packet P)) : Sequenced P :=
  packets.foldl (fun state packet =>
    (state.submit packet.authenticated packet.serial packet.vote).getD state) s

theorem deliver_append (xs ys : List (Packet P)) :
    s.deliver (xs ++ ys) = (s.deliver xs).deliver ys :=
  List.foldl_append

/-- Even a long delivery log needs at most one serial per roster member. -/
theorem deliver_valid (h : s.Valid) (packets : List (Packet P)) :
    (s.deliver packets).Valid := by
  induction packets generalizing s with
  | nil => exact h
  | cons x xs ih =>
    apply ih ((s.submit x.authenticated x.serial x.vote).getD s)
    cases ok : s.submit x.authenticated x.serial x.vote with
    | none => exact h
    | some t => exact s.submit_valid h ok

/-- Check the sender and round independently of the order of arrival. -/
def Packet.fromPlayer (x : Packet P) (p : P) (round : Nat) : Prop :=
  x.authenticated = p ∧ x.vote.sender = p ∧ x.vote.round = round

private theorem submit_lobby {x : Packet P} {next : Sequenced P}
    (ok : s.submit x.authenticated x.serial x.vote = some next) :
    next.lobby.players = s.lobby.players ∧ next.lobby.round = s.lobby.round ∧
      x.fromPlayer x.vote.sender s.lobby.round := by
  have h := s.lobby.submit_spec (s.submit_spec ok).1
  have a := (s.submit_isSome_iff _ _ _).mp (Option.isSome_of_eq_some ok)
  exact ⟨h.1,h.2.1,a.2.1,rfl,a.2.2.1⟩

/-- A delayed packet cannot undo a decision. Other players may send any
number of votes, including votes with higher serials. -/
theorem deliver_preserves {p : P} {n : Nat} (seen : s.latest p = some n)
    (packets : List (Packet P))
    (bound : ∀ x ∈ packets, x.fromPlayer p s.lobby.round → x.serial ≤ n) :
    (s.deliver packets).latest p = some n ∧
      (p ∈ (s.deliver packets).lobby.ready ↔ p ∈ s.lobby.ready) := by
  induction packets generalizing s with
  | nil => exact ⟨seen,Iff.rfl⟩
  | cons x xs ih =>
    have rest := fun y hy => bound y (List.mem_cons_of_mem x hy)
    change ((s.submit x.authenticated x.serial x.vote).getD s |>.deliver xs).latest p = _ ∧
      (p ∈ ((s.submit x.authenticated x.serial x.vote).getD s |>.deliver xs).lobby.ready ↔ _)
    cases h : s.submit x.authenticated x.serial x.vote with
    | none => exact ih s seen rest
    | some next =>
      obtain ⟨_,round,auth⟩ := s.submit_lobby (x := x) h
      have other : p ≠ x.vote.sender := by
        intro eq
        have stale := s.submit_stale x.authenticated x.serial x.vote (eq ▸ seen)
          (bound x (by simp) (eq.symm ▸ auth))
        simp [h] at stale
      obtain ⟨ok,_,same⟩ := s.submit_spec h
      obtain ⟨last,ready⟩ := ih next ((same p other).trans seen) (by rw [round]; exact rest)
      exact ⟨last,ready.trans (by simpa [other] using (s.lobby.submit_spec ok).2.2 p)⟩

private theorem before_winner (p : P) (n : Nat) (xs : List (Packet P))
    (initial : ∀ k, s.latest p = some k → k < n)
    (bound : ∀ x ∈ xs, x.fromPlayer p s.lobby.round → x.serial < n) :
    (s.deliver xs).lobby.players = s.lobby.players ∧
    (s.deliver xs).lobby.round = s.lobby.round ∧
    ∀ k, (s.deliver xs).latest p = some k → k < n := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,initial⟩
  | cons x xs ih =>
    have rest := fun y hy => bound y (List.mem_cons_of_mem x hy)
    let next := (s.submit x.authenticated x.serial x.vote).getD s
    rw [show s.deliver (x :: xs) = next.deliver xs from rfl]
    unfold next
    cases h : s.submit x.authenticated x.serial x.vote with
    | none => exact ih s initial rest
    | some t =>
      obtain ⟨players,round,auth⟩ := s.submit_lobby (x := x) h
      have lt : ∀ k, t.latest p = some k → k < n := by
        intro k seen
        obtain ⟨_,last,same⟩ := s.submit_spec h
        by_cases eq : p = x.vote.sender
        · subst p
          rw [last] at seen
          cases seen
          exact bound x (by simp) auth
        · exact initial k ((same p eq).symm.trans seen)
      obtain ⟨pl,r,le⟩ := ih t lt (by rw [round]; exact rest)
      exact ⟨pl.trans players,r.trans round,le⟩

/-- The first packet with the highest valid serial decides this player's vote.
The prefix and suffix may include unrelated votes and invalid submissions. -/
theorem deliver_winner (xs : List (Packet P)) (x : Packet P) (ys : List (Packet P))
    (eligible : (s.submit x.authenticated x.serial x.vote).isSome)
    (earlier : ∀ y ∈ xs, y.fromPlayer x.vote.sender s.lobby.round → y.serial < x.serial)
    (later : ∀ y ∈ ys, y.fromPlayer x.vote.sender s.lobby.round → y.serial ≤ x.serial) :
    (s.deliver (xs ++ x :: ys)).latest x.vote.sender = some x.serial ∧
    (x.vote.sender ∈ (s.deliver (xs ++ x :: ys)).lobby.ready ↔ x.vote.choice = true) := by
  obtain ⟨valid,id,turn,mem,initial⟩ := (s.submit_isSome_iff _ _ _).mp eligible
  obtain ⟨pl,r,lt⟩ := s.before_winner _ _ xs initial earlier
  have ok := ((s.deliver xs).submit_isSome_iff x.authenticated x.serial x.vote).mpr
    ⟨by simpa [validRoster,pl] using valid,id,turn.trans r.symm,pl.symm ▸ mem,lt⟩
  obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp ok
  rw [deliver_append,show (s.deliver xs).deliver (x :: ys) = t.deliver ys by
    simp [deliver,List.foldl_cons] at hit ⊢; rw [hit]; rfl]
  obtain ⟨accepted,last,_⟩ := (s.deliver xs).submit_spec hit
  have round := ((s.deliver xs).submit_lobby (x := x) hit).2.1.trans r
  have vote := ((s.deliver xs).lobby.submit_spec accepted).2.2 x.vote.sender
  have stable := t.deliver_preserves last ys (by rw [round]; exact later)
  exact ⟨stable.1,stable.2.trans (by simpa using vote)⟩

end Gamelib.ReadyCheck.Sequenced
