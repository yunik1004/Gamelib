import Gamelib.Simulation.Prediction.Confirm
import Gamelib.Simulation.Prediction.Extend

/-! Check that packet boundaries and the order of appending future inputs
do not change the confirmed events delivered to a client. -/

namespace Gamelib.System.Prediction
variable {S A E : Type} {game : System S A E}

/-- The log and confirmed boundary determine both cached changes, including signal order. -/
theorem eq_of_inputs {p q : Prediction game} (same : p.inputs = q.inputs)
    (size : p.confirmed.size = q.confirmed.size) : p = q := by
  have start := congrArg (List.take p.confirmed.size) same
  have finish := congrArg (List.drop p.confirmed.size) same
  have confirmed : p.confirmed = q.confirmed := by
    apply Array.toList_inj.mp
    calc
      _ = p.inputs.take p.confirmed.size := by simp [inputs]
      _ = q.inputs.take q.confirmed.size := by rw [start, size]
      _ = _ := by simp [inputs]
  have provisional : p.provisional = q.provisional := by
    simpa [inputs,confirmed] using finish
  cases p with | mk pc pk pt pp pf ps =>
    cases q with | mk qc qk qt qp qf qs =>
      simp only at confirmed provisional
      subst qc qp
      have ck := Option.some.inj (pt.symm.trans qt)
      subst qk
      have fc := Option.some.inj (ps.symm.trans qs)
      subst qf
      rfl

variable {p q r : Prediction game} {mid stop : Nat} {first second : List E}

private theorem size_le (p : Prediction game) : p.confirmed.size ≤ p.inputs.length := by
  simp [inputs]

private theorem confirm_of_valid (lo : p.confirmed.size ≤ stop) (hi : stop ≤ p.inputs.length) :
    ∃ next signals, p.confirmBefore stop = .ok (next,signals) := by
  cases result : p.confirmBefore stop with
  | ok pair => exact ⟨pair.1,pair.2,rfl⟩
  | error e =>
    rcases (p.confirmBefore_error_iff stop e).mp result with err | err <;> omega

/-- Two consecutive acknowledgements deliver exactly the same ordered signals
and prediction as acknowledging through the second boundary in one packet. -/
theorem confirmBefore_trans (a : p.confirmBefore mid = .ok (q,first))
    (b : q.confirmBefore stop = .ok (r,second)) :
    p.confirmBefore stop = .ok (r,first ++ second) := by
  obtain ⟨lo,sz,inp,_,_,events,_⟩ := p.confirmBefore_ok a
  obtain ⟨lo',sz',inp',_,_,events',_⟩ := q.confirmBefore_ok b
  have hi := size_le r
  rw [sz',inp',inp] at hi
  obtain ⟨direct,x,h⟩ := confirm_of_valid (by omega) hi
  obtain ⟨_,sz'',inp'',_,_,events'',_⟩ := p.confirmBefore_ok h
  have eq := eq_of_inputs (inp''.trans (inp'.trans inp).symm) (sz''.trans sz'.symm)
  subst direct
  rw [events',events,List.append_assoc] at events''
  rw [← List.append_cancel_left events''] at h
  exact h

/-- Appending accepted future inputs before acknowledging an existing prefix
preserves both the newly confirmed signals and the resulting prediction. -/
theorem extend_confirmBefore {extra : List A}
    (a : p.confirmBefore stop = .ok (q,first)) (b : q.extend extra = .ok r) :
    ∃ next, p.extend extra = .ok next ∧ next.confirmBefore stop = .ok (r,first) := by
  obtain ⟨lo,sz,inp,_,_,events,_⟩ := p.confirmBefore_ok a
  obtain ⟨rc,rk,_,ri,replayed⟩ := q.extend_ok b
  rw [inp] at ri replayed
  cases ext : p.extend extra with
  | error e =>
    rw [(p.extend_error ext).replay_none] at replayed
    contradiction
  | ok next =>
    obtain ⟨nc,nk,_,ni,_⟩ := p.extend_ok ext
    have hi := size_le q
    rw [sz,inp] at hi
    have lower : next.confirmed.size ≤ stop := nc ▸ lo
    have upper : stop ≤ next.inputs.length := by rw [ni,List.length_append]; omega
    obtain ⟨direct,x,h⟩ := confirm_of_valid lower upper
    obtain ⟨_,sz',inp',_,_,events',_⟩ := next.confirmBefore_ok h
    have eq : direct = r := eq_of_inputs (inp'.trans (ni.trans ri.symm)) (by rw [sz',rc,sz])
    subst direct
    rw [nk,rk,events] at events'
    rw [← List.append_cancel_left events'] at h
    exact ⟨next,rfl,h⟩

end Gamelib.System.Prediction
