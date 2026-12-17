import Std

/-! Publish the default multi-page manual from a fresh Verso render. -/

namespace ManualBuild
open System IO.FS

-- A dangling link is an occupied path. Never follow it during cleanup.
private def existsAs (path : FilePath) (kind : FileType) : IO Bool := do
  let info ← try path.symlinkMetadata catch
    | .noFileOrDirectory .. => return false
    | e => throw e
  unless info.type == kind do
    throw <| IO.userError s!"Unexpected file type at {path}"
  return true

private def checkSite (site : FilePath) : IO Unit := do
  unless (← existsAs site .dir) && (← existsAs (site / "index.html") .file) &&
      (← existsAs (site / "xref.json") .file) do
    throw <| IO.userError s!"Incomplete manual at {site}"

/-- Share one lock across invocations writing the default destination. -/
def withLock (root : FilePath) (run : IO UInt32) : IO UInt32 := do
  unless ← existsAs root .dir do createDirAll root
  let lock := root / ".manual.lock"
  discard <| existsAs lock .file
  withFile lock .append fun h => do
    unless ← h.tryLock do
      throw <| IO.userError s!"Another manual build is writing to {root}"
    try run finally h.unlock

-- An empty destination may have been created before the first render.
private def checkPrevious (site : FilePath) : IO Unit := do
  unless (← site.readDir).isEmpty do checkSite site

private def recover (site backup : FilePath) : IO Unit := do
  if ← existsAs backup .dir then
    checkPrevious backup
    if ← existsAs site .dir then
      throw <| IO.userError s!"Both {site} and {backup} exist. Move the backup before rebuilding."
    rename backup site

/-- Render into a fresh sibling on the same filesystem. A nonzero status or
missing entry point leaves the last published manual in place. -/
def publish (root : FilePath) (render : FilePath → IO UInt32) : IO UInt32 :=
  withLock root do
    let site := root / "html-multi"
    let backup := root / ".previous-html-multi"
    recover site backup
    let prior ← existsAs site .dir
    if prior then checkPrevious site
    let stage := root / s!".render-{← IO.Process.getPID}"
    createDir stage
    try
      let status ← render stage
      if status != 0 then return status
      let fresh := stage / "html-multi"
      checkSite fresh
      if prior then rename site backup
      try rename fresh site
      catch e =>
        if prior then rename backup site
        throw e
      if prior && (← existsAs backup .dir) then removeDirAll backup
      return 0
    finally
      if ← existsAs stage .dir then removeDirAll stage

end ManualBuild
