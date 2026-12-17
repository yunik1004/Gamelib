import Gamelib.Verification.Save.Migration

/-! Compare direct save conversion with writing and reloading an intermediate format. -/

namespace Gamelib.Migration

variable {S A E T B F U C G D R W : Type}
  (m : Migration S A E T B F) (next : Migration T B F U C G)
  (source : SaveCodec S D) (middle : SaveCodec T R) (target : SaveCodec U W)

/-- Both conversion routes return the same data or both fail. Only the intermediate
state loaded from this record must survive encoding and decoding. -/
theorem convertSave_chain (data : D)
    (roundtrip : ∀ s t, source.decode data = some s → m.load s = some t →
      middle.decode (middle.encode t) = some t) :
    (m.thenUpgrade next).convertSave source target data =
      (m.convertSave source middle data).bind (next.convertSave middle target) := by
  cases read : source.decode data with
  | none => simp [convertSave,thenUpgrade,read]
  | some s =>
    cases load : m.load s with
    | none => simp [convertSave,thenUpgrade,read,load]
    | some t => simp [convertSave,thenUpgrade,read,load,roundtrip s t read load]

/-- Two compatible upgrades preserve an accepted continuation through both save
formats. The first loader must map the initial state to the intermediate game's
initial state. Only the save points used in this conversion need to round-trip. -/
theorem resume_converted_chain (old : System S A E) (updated : System T B F)
    (latest : System U C G) (first : m.Compatible old updated)
    (second : next.Compatible updated latest) (start : m.load old.initial = some updated.initial)
    {s : S} (reach : old.Reachable s) (read : source.decode (source.encode s) = some s)
    (bridge : ∀ t, m.load s = some t → middle.decode (middle.encode t) = some t)
    (write : ∀ u, (m.thenUpgrade next).load s = some u → target.decode (target.encode u) = some u)
    {path : List A} {out : Change S E} (run : old.runFrom s path = some out) :
    ∃ intermediate data u final,
      m.convertSave source middle (source.encode s) = some intermediate ∧
      next.convertSave middle target intermediate = some data ∧
      (m.thenUpgrade next).convertSave source target (source.encode s) = some data ∧
      target.decode data = some u ∧ (m.thenUpgrade next).preserves s u ∧
      latest.runFrom u ((path.flatMap m.action).flatMap next.action) =
        some ⟨final,(out.signals.flatMap m.event).flatMap next.event⟩ ∧
      (m.thenUpgrade next).load out.state = some final ∧
      (m.thenUpgrade next).preserves out.state final := by
  have ok := m.compatible_chain_initial old updated next latest first second start
  obtain ⟨data,u,final,direct,decoded,keep,replay,finish,progress⟩ :=
    (m.thenUpgrade next).resume_converted source target old latest ok reach read write run
  have both := m.convertSave_chain next source middle target (source.encode s) (by
    intro a t input
    rw [read] at input
    cases input
    exact bridge t)
  obtain ⟨intermediate,left,right⟩ := Option.bind_eq_some_iff.mp (both.symm.trans direct)
  refine ⟨intermediate,data,u,final,left,right,direct,decoded,keep,?_,finish,progress⟩
  simpa only [List.flatMap_assoc,thenUpgrade] using replay

end Gamelib.Migration
