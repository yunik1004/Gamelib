import Std
import Lean.Elab.ParseImportsFast

/-! Check explicit imports in library sources, tests and standalone examples. -/

namespace CheckImports

open Lean.ParseImports in
def duplicateImport? (source : String) (imports : Array Lean.Import) : Option Lean.Name := Id.run do
  -- A prelude file can explicitly import the same pair of Init modules that
  -- Lean adds to ordinary headers. Check the keyword before skipping the pair.
  let header := keywordCore "module" skip skip source (whitespace source {})
  let hasPrelude := (keywordCore "prelude" skip skip source header).pos != header.pos
  let start := if hasPrelude then 0 else (Lean.ParseImports.main "" {}).imports.size
  let mut seen : Std.HashSet Lean.Import := ∅
  for imp in imports[start:] do
    if seen.contains imp then return some imp.module
    seen := seen.insert imp
  return none

private def sampleDuplicate (source : String) : Option Lean.Name :=
  duplicateImport? source (Lean.ParseImports.main source (Lean.ParseImports.whitespace source {})).imports

#guard sampleDuplicate "import A /- note -/ import A" == some `A
#guard sampleDuplicate "import A\n/-\nimport A\n-/\nimport B" == none
#guard sampleDuplicate "import Init" == none
#guard sampleDuplicate "import Init\nimport Init" == some `Init
#guard sampleDuplicate "module\nimport A\nmeta import A" == none
#guard sampleDuplicate "module\nmeta import A\nimport A\nmeta import A" == some `A
#guard sampleDuplicate "prelude\nimport Init\nimport Init" == some `Init
#guard sampleDuplicate
  "module /- note -/ prelude\npublic import Init\npublic meta import Init\npublic import Init" == some `Init

end CheckImports
