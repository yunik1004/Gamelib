import Gamelib.Verification.Save.Basic
import Gamelib.Verification.Migration.Basic

namespace Gamelib
namespace Migration
variable {S A E T B F D R : Type} (m : Migration S A E T B F)
  (source : SaveCodec S D) (target : SaveCodec T R)

/-- Read the old representation, convert the state and write the new representation. -/
def convertSave (data : D) : Option R := do
  let s ← source.decode data
  let t ← m.load s
  return target.encode t

/-- A converted save restores progress and supports any accepted old continuation.
Both formats must round-trip at their respective save points. -/
theorem resume_converted (old : System S A E) (updated : System T B F)
    (ok : m.Compatible old updated) {s : S} (reach : old.Reachable s)
    (read : source.decode (source.encode s) = some s)
    (write : ∀ t, m.load s = some t → target.decode (target.encode t) = some t)
    {path : List A} {out : Change S E} (run : old.runFrom s path = some out) :
    ∃ data t final, m.convertSave source target (source.encode s) = some data ∧
      target.decode data = some t ∧ m.preserves s t ∧
      updated.runFrom t (path.flatMap m.action) = some ⟨final,out.signals.flatMap m.event⟩ ∧
      m.load out.state = some final ∧ m.preserves out.state final := by
  obtain ⟨t,load,keep,_⟩ := ok s reach
  obtain ⟨final,finish,progress,replay⟩ := m.resume old updated ok reach load run
  exact ⟨target.encode t,t,final,by simp [convertSave,read,load],write t load,
    keep,replay,finish,progress⟩

end Migration
end Gamelib
