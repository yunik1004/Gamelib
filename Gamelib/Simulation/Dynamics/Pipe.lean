import Gamelib.Simulation.Dynamics.Basic

namespace Gamelib.System
variable {S A E : Type} (m : System S A E)

/-- Feed every signal into the next system in order. A rejected input in either
system rejects the whole step, including earlier signals from that step. -/
def pipe {T F : Type} (next : System T E F) : System (S × T) A F where
  initial := (m.initial,next.initial)
  step s a := do
    let first ← m.step s.1 a
    let second ← next.runFrom s.2 first.signals
    return ⟨(first.state,second.state),second.signals⟩

theorem pipe_runFrom {T F : Type} (next : System T E F) (s : S) (t : T) (xs : List A) :
    (m.pipe next).runFrom (s,t) xs = (do
      let first ← m.runFrom s xs
      let second ← next.runFrom t first.signals
      return ⟨(first.state,second.state),second.signals⟩) := by
  induction xs generalizing s t with
  | nil => rfl
  | cons x xs ih =>
    have step (st : S × T) : (m.pipe next).step st x = (do
      let u ← m.step st.1 x
      let v ← next.runFrom st.2 u.signals
      return ⟨(u.state,v.state),v.signals⟩) := rfl
    cases h : m.step s x with
    | none => simp [runFrom,step,h]
    | some out =>
      cases ht : m.runFrom out.state xs <;>
        cases hn : next.runFrom t out.signals <;>
        simp [runFrom,step,h,ih,ht,run_append,hn,Option.bind_assoc]

theorem pipe_replay {T F : Type} (next : System T E F) (xs : List A) :
    (m.pipe next).replay xs = (do
      let first ← m.replay xs
      let second ← next.replay first.signals
      return ⟨(first.state,second.state),second.signals⟩) :=
  m.pipe_runFrom next _ _ xs

end Gamelib.System
