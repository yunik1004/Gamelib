import Gamelib.Core.Minimum

/-! Choose an opponent from one queue using ratings, waiting time and measured latency. -/

namespace Gamelib

/-- Each player's allowed rating gap grows by `growth` per tick, up to `maxGap`.
The cap also applies to `initialGap`. Measure both pings in the same unit as `maxPing`. -/
structure Matchmaking where
  initialGap : Nat
  growth : Nat
  maxGap : Nat
  maxPing : Nat
  deriving Repr, DecidableEq

namespace Matchmaking

/-- A solo player in the queue for one mode and server. -/
structure Ticket (P : Type) where
  player : P
  rating : Nat
  joined : Nat
  ping : Nat
  deriving Repr, DecidableEq

variable {P : Type}

/-- Absolute rating difference, independent of which player entered first. -/
def Ticket.gap (a b : Ticket P) := a.rating - b.rating + (b.rating - a.rating)

variable (m : Matchmaking)

/-- Allowed rating difference after waiting from `joined` through `now`. -/
def tolerance (now joined : Nat) := min m.maxGap (m.initialGap + (now - joined) * m.growth)

theorem tolerance_mono {now later : Nat} (h : now ≤ later) (joined : Nat) :
    m.tolerance now joined ≤ m.tolerance later joined := by
  have := Nat.mul_le_mul_right m.growth (Nat.sub_le_sub_right h joined)
  unfold tolerance
  omega

variable [DecidableEq P]

/-- Both tickets must have arrived, pass the ping cap and allow the rating
difference. All limits are inclusive. Two tickets for the same player never match. -/
def eligible (now : Nat) (a b : Ticket P) : Bool :=
  a.player != b.player && a.joined ≤ now && b.joined ≤ now &&
    a.ping ≤ m.maxPing && b.ping ≤ m.maxPing &&
    a.gap b ≤ m.tolerance now a.joined && a.gap b ≤ m.tolerance now b.joined

theorem eligible_comm (now : Nat) (a b : Ticket P) :
    m.eligible now a b = m.eligible now b a := by
  apply Bool.eq_iff_iff.mpr
  simp only [eligible, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  unfold Ticket.gap
  rw [Nat.add_comm (a.rating - b.rating),ne_comm (a := a.player)]
  grind

/-- With unchanged tickets and policy, waiting longer cannot disqualify a pair. -/
theorem eligible_later {now later : Nat} {a b : Ticket P}
    (ok : m.eligible now a b) (h : now ≤ later) : m.eligible later a b := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  obtain ⟨⟨⟨⟨⟨⟨ne,ha⟩,hb⟩,pa⟩,pb⟩,ta⟩,tb⟩ := ok
  exact ⟨⟨⟨⟨⟨⟨ne,Nat.le_trans ha h⟩,Nat.le_trans hb h⟩,pa⟩,pb⟩,
    Nat.le_trans ta (m.tolerance_mono h _)⟩, Nat.le_trans tb (m.tolerance_mono h _)⟩

/-- Select the closest eligible opponent for one ticket. Queue order breaks ties.
The caller removes both players before making another match. -/
def choose (now : Nat) (a : Ticket P) (queue : List (Ticket P)) :=
  (queue.filter (m.eligible now a)).minOn? a.gap

theorem choose_spec (now : Nat) (a : Ticket P) (queue : List (Ticket P)) :
    match m.choose now a queue with
    | none => ∀ b ∈ queue, m.eligible now a b = false
    | some b => b ∈ queue ∧ m.eligible now a b ∧
        ∀ c ∈ queue, m.eligible now a c → a.gap b ≤ a.gap c := by
  have spec := minOn?_filter_spec a.gap (m.eligible now a) queue
  unfold choose
  cases h : (queue.filter (m.eligible now a)).minOn? a.gap <;> rw [h] at spec <;> exact spec

theorem choose_first {now : Nat} {a b : Ticket P} {queue : List (Ticket P)}
    (hit : m.choose now a queue = some b) :
    (queue.filter (m.eligible now a)).find? (fun c => a.gap c == a.gap b) = some b :=
  minOn?_first hit

end Matchmaking
end Gamelib
