import Gamelib.Presentation.Assembly.Audit
import Gamelib.Presentation.ContentRepair.Rules
import Gamelib.Presentation.ContentRepair.Repair
import Gamelib.Presentation.ContentRepair.Waivers

namespace Gamelib
namespace Assembly
variable {I S D R : Type} [DecidableEq I] [DecidableEq S] [DecidableEq R]
  (parts : Assembly I S D) (test : R → Asset I D → Bool)
  (options : I → D → List D) (specs : List (MountSpec I S R))
  (waivers : List (MountWaiver I S R))

/-- Repair payloads under explicit exceptions. Recompute the scope of each
exception on every call so replacing a mounted ID restores its checks. -/
def repairWithWaivers :=
  parts.repairContent test options (parts.filterRules (requiresMountRule waivers) specs)

private theorem waived_edit (edit : I → D → D) :
    (parts.mapContent edit).audit test (parts.filterRules (requiresMountRule waivers) specs) =
      (parts.mapContent edit).auditWithWaivers test specs waivers := by
  rw [← parts.filterRules_mapContent _ specs edit,audit_filterRules]
  rfl

theorem repairWithWaivers_sound {updated : Assembly I S D}
    (ok : parts.repairWithWaivers test options specs waivers = .ok updated) :
    updated.auditWithWaivers test specs waivers = [] ∧
      ∃ edit : I → D → D, updated = parts.mapContent edit ∧
        ∀ i old, edit i old = old ∨ edit i old ∈ options i old := by
  obtain ⟨valid,edit,rfl,allowed⟩ := parts.repairContent_sound test options
    (parts.filterRules (requiresMountRule waivers) specs) ok
  rw [waived_edit] at valid
  exact ⟨valid,edit,rfl,allowed⟩

theorem repairWithWaivers_iff :
    (∃ updated, parts.repairWithWaivers test options specs waivers = .ok updated) ↔
    ∃ edit : I → D → D, (∀ i old, edit i old = old ∨ edit i old ∈ options i old) ∧
      (parts.mapContent edit).auditWithWaivers test specs waivers = [] := by
  simp only [repairWithWaivers,repairContent_iff,waived_edit]

end Assembly
end Gamelib
