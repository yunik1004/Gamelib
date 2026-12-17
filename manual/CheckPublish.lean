import Publish

/-! Exercise the manual publisher with temporary renders and interrupted swaps. -/

namespace CheckPublish
open System ManualBuild

private def render (version : String) (stage : FilePath) : IO UInt32 := do
  let site := stage / "html-multi"
  IO.FS.createDirAll site
  IO.FS.writeFile (site / "index.html") version
  IO.FS.writeFile (site / "xref.json") "{}"
  return 0

private def checkFile (path : FilePath) (expected : String) : IO Unit := do
  unless (← IO.FS.readFile path) == expected do
    throw <| IO.userError s!"Expected '{expected}' in {path}"

private def incomplete (root : FilePath) (missing : String) : IO Unit := do
  let rejected ← try
      let code ← publish root fun stage => do
        let site := stage / "html-multi"
        IO.FS.createDirAll site
        if missing != "index.html" then IO.FS.writeFile (site / "index.html") "incomplete"
        if missing != "xref.json" then IO.FS.writeFile (site / "xref.json") "{}"
        return 0
      pure (code != 0)
    catch _ => pure true
  unless rejected do throw <| IO.userError s!"Accepted a render without {missing}"
  checkFile (root / "html-multi" / "index.html") "second"

def check (root : FilePath) : IO Unit := do
  let site := root / "html-multi"
  let index := site / "index.html"
  let sibling := root / "html-single" / "index.html"
  IO.FS.createDirAll (root / "html-single")
  IO.FS.writeFile sibling "single"
  IO.FS.createDir site
  let unknown := site / "unrelated.txt"
  IO.FS.writeFile unknown "keep"
  let protectedSite ← try
      let _ ← publish root (render "unexpected")
      pure false
    catch _ => pure true
  unless protectedSite do throw <| IO.userError "Replaced an unrecognized directory"
  checkFile unknown "keep"
  IO.FS.removeFile unknown
  unless (← publish root (render "first")) == 0 do throw <| IO.userError "First render failed"
  checkFile index "first"
  let stale := site / "old-search.js"
  IO.FS.writeFile stale "stale"
  unless (← publish root (render "second")) == 0 do throw <| IO.userError "Second render failed"
  checkFile index "second"
  if ← stale.pathExists then throw <| IO.userError "Stale search data survived publication"
  checkFile sibling "single"

  let code ← publish root fun stage => do
    let _ ← render "failed" stage
    return 17
  unless code == 17 do throw <| IO.userError s!"Renderer returned 17, publisher returned {code}"
  checkFile index "second"
  let raised ← try
      let _ ← publish root fun stage => do
        let _ ← render "exception" stage
        throw <| IO.userError "renderer stopped"
      pure false
    catch e =>
      if e.toString != "renderer stopped" then throw e
      pure true
  unless raised do throw <| IO.userError "Publisher swallowed the renderer exception"
  checkFile index "second"
  incomplete root "index.html"
  incomplete root "xref.json"

  -- Interrupt the swap after moving the current site to the backup.
  let backup := root / ".previous-html-multi"
  IO.FS.rename site backup
  let retry ← publish root fun _ => do
    checkFile index "second"
    return 19
  unless retry == 19 do throw <| IO.userError "Recovery changed the renderer exit code"
  checkFile index "second"
  if ← backup.pathExists then throw <| IO.userError "Recovered backup still exists"
  checkFile sibling "single"

  -- A second complete tree could be the only copy of an older publication.
  let _ ← render "older" (root / "other")
  IO.FS.rename (root / "other" / "html-multi") backup
  let refused ← try
      let _ ← publish root (render "unexpected")
      pure false
    catch _ => pure true
  unless refused do throw <| IO.userError "Ambiguous backup was overwritten"
  checkFile index "second"
  checkFile (backup / "index.html") "older"

end CheckPublish

def main : IO Unit := IO.FS.withTempDir CheckPublish.check
