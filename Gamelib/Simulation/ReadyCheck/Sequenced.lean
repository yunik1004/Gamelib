import Gamelib.Simulation.ReadyCheck

/-! Prevent delayed votes from undoing a later decision by the same player. -/

namespace Gamelib.ReadyCheck

/-- Track each sender's most recent accepted serial in this round. -/
structure Sequenced (P : Type) where
  lobby : ReadyCheck P
  private serials : List (P × Nat) := []

namespace Sequenced

variable {P : Type} (s : Sequenced P)

/-- Senders with an accepted vote this round, most recent first. -/
def tracked := s.serials.map Prod.fst

/-- The serial table contains at most one entry per roster member. -/
def Valid : Prop := s.tracked.Nodup ∧ s.tracked ⊆ s.lobby.players

theorem valid_start (lobby : ReadyCheck P) : ({lobby} : Sequenced P).Valid := by
  simp [Valid,tracked]

theorem tracked_length (h : s.Valid) : s.tracked.length ≤ s.lobby.players.length :=
  h.1.length_le_of_subset h.2

variable [DecidableEq P]

/-- The last accepted serial for this player in the current round. -/
def latest (p : P) := (s.serials.find? (fun row => row.1 == p)).map Prod.snd

/-- Accept any first serial, including zero. Later serials from the same sender
must increase strictly. Withdrawals also consume a serial.
Starting from an empty table, each lookup and update of the serial table
scans at most one entry per roster member. -/
def submit (authenticated : P) (serial : Nat) (vote : Submission P Bool) :
    Option (Sequenced P) :=
  if (s.latest vote.sender).all (· < serial) then
    (s.lobby.submit authenticated vote).map fun lobby =>
      {lobby, serials := (vote.sender,serial) :: s.serials.filter (fun row => row.1 != vote.sender)}
  else none

theorem submit_isSome_iff (authenticated : P) (serial : Nat) (vote : Submission P Bool) :
    (s.submit authenticated serial vote).isSome ↔
      s.lobby.validRoster ∧ authenticated = vote.sender ∧ vote.round = s.lobby.round ∧
        vote.sender ∈ s.lobby.players ∧
        ∀ prior, s.latest vote.sender = some prior → prior < serial := by
  cases h : s.latest vote.sender with
  | none => simp [submit,h,ReadyCheck.submit_isSome_iff]
  | some prior =>
    by_cases lt : prior < serial <;> simp [submit,h,lt,ReadyCheck.submit_isSome_iff]

theorem submit_spec {authenticated : P} {serial : Nat} {vote : Submission P Bool}
    {next : Sequenced P} (ok : s.submit authenticated serial vote = some next) :
    s.lobby.submit authenticated vote = some next.lobby ∧
      next.latest vote.sender = some serial ∧
      ∀ p, p ≠ vote.sender → next.latest p = s.latest p := by
  unfold submit at ok
  split at ok
  · obtain ⟨lobby,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
    refine ⟨hit,by simp [latest],fun p ne => ?_⟩
    have eq : (fun row : P × Nat => decide ((row.1 != vote.sender) = true ∧
        (row.1 == p) = true)) = (fun row => row.1 == p) := by
      funext row
      by_cases hp : row.1 = p <;> simp [hp,ne]
    simp only [latest,List.find?_cons,List.find?_filter,eq]
    grind
  · contradiction

theorem submit_valid {authenticated : P} {serial : Nat} {vote : Submission P Bool}
    {next : Sequenced P} (h : s.Valid) (ok : s.submit authenticated serial vote = some next) :
    next.Valid := by
  obtain ⟨hit,_⟩ := s.submit_spec ok
  have member := ((s.lobby.submit_isSome_iff authenticated vote).mp
    (Option.isSome_iff_exists.mpr ⟨_,hit⟩)).2.2.2
  have same := (s.lobby.submit_spec hit).1
  have rows : next.tracked = vote.sender :: s.tracked.filter (· != vote.sender) := by
    unfold submit at ok
    split at ok
    · obtain ⟨lobby,_,rfl⟩ := Option.map_eq_some_iff.mp ok
      simp [tracked,List.filter_map,Function.comp_def]
    · contradiction
  rw [Valid,rows,same]
  refine ⟨List.nodup_cons.mpr ⟨by simp,h.1.sublist List.filter_sublist⟩,?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | tail
  · exact member
  · exact h.2 (List.mem_filter.mp tail).1

theorem submit_stale (authenticated : P) (serial : Nat) (vote : Submission P Bool)
    {prior : Nat} (last : s.latest vote.sender = some prior) (stale : serial ≤ prior) :
    s.submit authenticated serial vote = none := by
  simp [submit,last,Nat.not_lt.mpr stale]

/-- Check the lobby at the supplied availability snapshot. A successful
advance starts a fresh round with no votes or serials. -/
def advance (available : P → Bool) : Option (Sequenced P) :=
  (s.lobby.advance available).map fun lobby => {lobby}

theorem advance_iff (available : P → Bool) :
    (s.advance available).isSome ↔
      s.lobby.validRoster ∧ ∀ p ∈ s.lobby.players, p ∈ s.lobby.ready ∧ available p := by
  simp [advance,ReadyCheck.advance_iff]

theorem advance_spec {available : P → Bool} {next : Sequenced P}
    (ok : s.advance available = some next) :
    next.lobby.players = s.lobby.players ∧ next.lobby.round = s.lobby.round + 1 ∧
      next.lobby.ready = [] ∧ ∀ p, next.latest p = none := by
  obtain ⟨lobby,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [((s.lobby.advance_eq_some_iff available lobby).mp hit).2.2]
  exact ⟨rfl,rfl,rfl,fun _ => rfl⟩

theorem advance_valid {available : P → Bool} {next : Sequenced P}
    (ok : s.advance available = some next) : next.Valid := by
  obtain ⟨lobby,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact valid_start lobby

end Sequenced
end Gamelib.ReadyCheck
