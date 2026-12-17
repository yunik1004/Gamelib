import Gamelib.Core.Ramp

namespace Gamelib

/-- A cursor in local ticks. Advance by elapsed deltas, including while stopped. -/
structure Cursor where
  ticks : Nat := 0
  paused : Bool := false
  deriving DecidableEq, Repr

namespace Cursor

def advance (c : Cursor) (delta : Nat) : Cursor :=
  if c.paused then c else { c with ticks := c.ticks + delta }

def pause (c : Cursor) := { c with paused := true }
def resume (c : Cursor) := { c with paused := false }

def phase (c : Cursor) (period : Nat) (positive : 0 < period := by decide) : Fin period :=
  ⟨c.ticks % period,Nat.mod_lt _ positive⟩

def sample (c : Cursor) (fade : Ramp) (since : Nat) :=
  fade.sample ((c.ticks - since : Nat) : Rat)

/-- A ramp with an integral duration uses the cursor's local elapsed ticks.
Ticks before `since` sample the starting value. -/
theorem sample_ticks (c : Cursor) (fade : Ramp) (since : Nat) {duration : Nat}
    (h : fade.duration = duration) :
    c.sample fade since =
      fade.start + (fade.finish - fade.start) * Ramp.fraction duration (c.ticks - since) :=
  fade.sample_ticks h _

@[simp] theorem frozen (c : Cursor) (d : Nat) : c.pause.advance d = c.pause := rfl

theorem resume_ticks (c : Cursor) (during after : Nat) :
    ((c.pause.advance during).resume.advance after).ticks = c.ticks + after := rfl

theorem advance_add (c : Cursor) (a b : Nat) :
    (c.advance a).advance b = c.advance (a+b) := by
  cases c with
  | mk t p => cases p <;> simp [advance,Nat.add_assoc]

end Cursor

abbrev Clocks (Domain : Type) := Domain → Cursor

namespace Clocks
variable {D : Type} (cs : Clocks D)

def advance (delta : Nat) : Clocks D := fun d => (cs d).advance delta

def setPaused (select : D → Bool) (paused : Bool) : Clocks D := fun d =>
  if select d then { cs d with paused } else cs d

theorem unaffected (select : D → Bool) (p : Bool) (d : D) (h : select d = false) :
    cs.setPaused select p d = cs d := by simp [setPaused,h]

end Clocks
end Gamelib
