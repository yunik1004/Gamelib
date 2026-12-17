import Guide

open Verso Genre Manual

private structure Section where
  title : String
  tag : Option String := none
  inIndex : Bool := false
  refs : Array String := #[]
  taskLinks : Array String := #[]
  files : Array String := #[]
  examples : Array (String × Nat × String) := #[]

private abbrev Visit := StateT Section (Except String)

private def repositoryFile (url : String) : Option String := do
  let path ← url.dropPrefix? "https://github.com/yunik1004/gamelib/blob/main/"
  return (path.takeWhile (fun c => c != '#' && c != '?')).toString.replace "%20" " "

#guard repositoryFile "https://github.com/yunik1004/gamelib/blob/main/A%20B.lean?plain=1#L3" ==
  some "A B.lean"
#guard repositoryFile "https://github.com/yunik1004/other/blob/main/README.md" == none

private partial def visitInline (i : Doc.Inline Manual) : Visit Unit := do
  match i with
  | .other ext xs =>
    if ext.name == ``Inline.ref then
      let remote ← ofExcept (ext.data.getObjValAs? (Option String) "remote")
      let domain ← ofExcept (ext.data.getObjValAs? (Option Lean.Name) "domain")
      if remote.isNone && domain.getD sectionDomain == sectionDomain then
        let target ← ofExcept (ext.data.getObjValAs? String "canonicalName")
        modify fun s => { s with refs := s.refs.push target }
    xs.forM visitInline
  | .link xs url =>
    if let some file := repositoryFile url then
      modify fun s => { s with files := s.files.push file }
    xs.forM visitInline
  | .emph xs | .bold xs | .footnote _ xs | .concat xs => xs.forM visitInline
  | _ => pure ()

private partial def visitBlock (b : Doc.Block Manual) : Visit Unit := do
  match b with
  | .other ext xs =>
    if ext.name == ``InlineLean.Block.lean then
      let #[.code body] := xs | throw "Missing Lean block text"
      let .arr #[_, _, file, range] := ext.data | throw "Malformed Lean block metadata"
      let path ← ofExcept (Lean.fromJson? file : Except String String)
      let span ← ofExcept (Lean.fromJson? range : Except String Lean.Lsp.Range)
      -- The zero-based first body line equals the one-based opening fence line.
      modify fun s => { s with examples := s.examples.push (path, span.start.line, body.crlfToLf) }
    if (← get).inIndex && ext.name == ``Block.table then
      -- Verso stores cells in row order in a single list.
      let (columns, header, _, _, _) ← ofExcept (Lean.fromJson? ext.data :
        Except String (Nat × Bool × Option String × Option Tag × Option TableConfig.Alignment))
      let #[.ul cells] := xs | throw "Malformed task table"
      for cell in cells, i in [:cells.size] do
        let start := (← get).refs.size
        cell.contents.forM visitBlock
        if i % columns == 0 && (!header || i ≥ columns) then
          let s ← get
          if s.refs.size == start then
            throw s!"{s.title}: task table row {i / columns + 1} needs a local section link"
          set { s with taskLinks := s.taskLinks ++ s.refs.extract start s.refs.size }
    else xs.forM visitBlock
  | .para xs => xs.forM visitInline
  | .ul items | .ol _ items => for item in items do item.contents.forM visitBlock
  | .dl items =>
    for item in items do
      item.term.forM visitInline
      item.desc.forM visitBlock
  | .blockquote xs | .concat xs => xs.forM visitBlock
  | .code _ => pure ()

private partial def sections (part : Doc.Part Manual) (index := false) : Except String (Array Section) := do
  let tag := part.metadata.bind (·.tag)
  let inIndex := index || tag == some "tasks"
  let visit : Visit Unit := do
    part.title.forM visitInline
    part.content.forM visitBlock
  let (_, s) ← visit.run { title := part.titleString, tag, inIndex }
  let mut result := #[s]
  for sub in part.subParts do result := result ++ (← sections sub inIndex)
  return result

/-- Check both directions. Tasks must lead to examples, and each example
section must have a direct entry in the task index. -/
private def checkLinks (parts : Array Section) : Except String Nat := do
  let mut tags : Std.HashMap String Section := {}
  for part in parts do
    if let some tag := part.tag then
      if tags.contains tag then throw s!"{part.title}: duplicate section tag '{tag}'"
      tags := tags.insert tag part
  let mut indexed : Std.HashSet String := {}
  let mut count := 0
  for part in parts do
    for ref in part.refs do
      unless tags.contains ref do throw s!"{part.title}: unknown section '{ref}'"
    for ref in part.taskLinks do
      let some dest := tags[ref]? | throw s!"{part.title}: unknown task target '{ref}'"
      if dest.inIndex then throw s!"{part.title}: task links back to the index at '{ref}'"
      unless dest.examples.size > 0 || dest.refs.any (fun t => tags[t]?.any (·.examples.size > 0)) do
        throw s!"{part.title}: '{ref}' has no Lean example or direct link to one"
      indexed := indexed.insert ref
      count := count + 1
  if count == 0 then throw "No task links found"
  for part in parts do
    if part.examples.size > 0 then
      let some tag := part.tag | throw s!"{part.title}: example section needs a tag"
      unless indexed.contains tag do
        throw s!"{part.title}: add a task link to '{tag}' in Guide/Tasks.lean"
  return count

private def tasks : Section := { title := "Tasks", inIndex := true, taskLinks := #["a"] }
private def demo : Section := { title := "Demo", tag := some "a", examples := #[("Demo.lean", 1, "demo")] }
#guard (checkLinks #[tasks, demo]).toOption == some 1
private def overview : Section := { demo with examples := #[], refs := #["b"] }
private def second : Section := { demo with tag := some "b" }
#guard (checkLinks #[{ tasks with taskLinks := #["a","b"] }, overview, second]).toOption == some 2
#guard (checkLinks #[tasks, overview, second]).toOption.isNone
#guard (checkLinks #[tasks, demo, second]).toOption.isNone
#guard (checkLinks #[tasks, demo, { second with tag := none }]).toOption.isNone
#guard (checkLinks #[tasks, demo, demo]).toOption.isNone
#guard (checkLinks #[tasks]).toOption.isNone
#guard (checkLinks #[tasks, { demo with examples := #[], refs := #["a"] }]).toOption.isNone
#guard (checkLinks #[demo]).toOption.isNone
#guard (checkLinks #[{ tasks with refs := #["b"] }, demo, second]).toOption.isNone
#guard (checkLinks #[{ tasks with refs := #["unknown"] }, demo]).toOption.isNone
#guard (checkLinks #[tasks, { demo with inIndex := true }]).toOption.isNone

private def taskCell (linked : Bool) : Doc.ListItem (Doc.Block Manual) :=
  if linked then ⟨#[.para #[.other (Inline.ref "a" none none) #[]]]⟩
  else ⟨#[.para #[.text "Task"]]⟩

private def checkTable (linked : Bool) : Except String Nat := do
  let table := Doc.Block.other (Block.table 2 true none none) #[.ul #[
    taskCell false, taskCell false, taskCell true, taskCell false, taskCell linked, taskCell true]]
  let (_, index) ← (visitBlock table).run { title := "Tasks", inIndex := true }
  checkLinks #[index, demo]

#guard (checkTable true).toOption == some 2
#guard (checkTable false).toOption.isNone

/-- Follow Verso document references, including chapters nested under other chapters.
An import alone does not put the imported document in the manual. -/
private partial def includedDocs (env : Lean.Environment) (doc : Lean.Name)
    (seen : Std.HashSet Lean.Name) : Std.HashSet Lean.Name := Id.run do
  if seen.contains doc then return seen
  let mut seen := seen.insert doc
  let some body := (env.find? doc).bind (·.value?) | return seen
  for name in body.getUsedConstants do
    if Doc.unDocName name != name then seen := includedDocs env name seen
  return seen

private def includedModules : List String := by
  run_tac
    let docs := includedDocs (← Lean.getEnv) (%docName Guide) {}
    (← Lean.Elab.Tactic.getMainGoal).assign
      (Lean.toExpr (docs.toList.map fun n => (Doc.unDocName n).toString))

private def checkChapters (modules paths : List String) : Except String Unit := do
  for path in paths do
    let file := System.FilePath.mk path
    let name := String.intercalate "." (file.withExtension "").components
    unless modules.contains name do throw s!"{path}: chapter missing from the assembled guide"

#guard (checkChapters ["Guide.A.B"] ["Guide/A/B.lean"]).toOption.isSome
#guard (checkChapters ["Guide.A"] ["Guide/A.lean", "Guide/B.lean"]).toOption.isNone

private def checkFiles (parts : Array Section) : IO Nat := do
  let mut checked := 0
  for part in parts do
    for file in part.files do
      let path := System.FilePath.mk file
      if path.isAbsolute || path.components.contains ".." then
        throw <| IO.userError s!"{part.title}: invalid repository path '{file}'"
      let target := System.FilePath.mk ".." / path
      if !(← target.pathExists) || (← target.isDir) then
        throw <| IO.userError s!"{part.title}: missing repository file '{file}'"
      checked := checked + 1
  return checked

-- A cached chapter can carry an absolute path from a different checkout.
-- Prefer the longest matching source path when a subdirectory is named Guide.
private def sourceLocation (sources : List String) (file : String) (line : Nat) :
    Except String String := do
  let path := "/" ++ file.replace "\\" "/"
  let mut best := ""
  for source in sources do
    let rel := source.replace "\\" "/"
    if rel.length > best.length && path.endsWith ("/" ++ rel) then best := rel
  if best.isEmpty then throw s!"Unknown Lean block source {file}:{line}"
  return s!"{best}:{line}"

#guard (sourceLocation ["Guide.lean", "Guide/Guide.lean"] "Guide/Guide.lean" 1).toOption ==
  some "Guide/Guide.lean:1"
#guard (sourceLocation ["Guide/A.lean", "Guide/Sub/Guide/A.lean"]
  "C:\\manual\\Guide\\Sub\\Guide\\A.lean" 4).toOption == some "Guide/Sub/Guide/A.lean:4"
#guard (sourceLocation ["Guide/A.lean"] "OtherGuide/A.lean" 1).toOption.isNone

/-- Match the exact blocks sent for isolated compilation, before adding imports
or the earlier statements of a continuation. -/
private def checkBlocks (expected actual : Array (String × String)) : Except String Unit := do
  let mut pending : Std.HashMap String String := {}
  for (location, body) in expected do
    if pending.contains location then throw s!"{location}: duplicate source block"
    pending := pending.insert location body
  for (location, body) in actual do
    let some original := pending[location]?
      | throw s!"{location}: unexpected or repeated Lean block in the assembled guide"
    unless original == body do throw s!"{location}: assembled Lean block differs from source"
    pending := pending.erase location
  if let (location, _) :: _ := pending.toList then
    throw s!"{location}: Lean block missing from the assembled guide"

private def a := ("Guide/A.lean:10", "#check Nat\n")
private def b := ("Guide/B.lean:10", "#check Int\n")
#guard (checkBlocks #[a, b] #[b, a]).toOption.isSome
#guard (checkBlocks #[a, b] #[a, a]).toOption.isNone
#guard (checkBlocks #[a, b] #[(a.1, b.2), (b.1, a.2)]).toOption.isNone
#guard (checkBlocks #[a, a] #[a]).toOption.isNone
#guard (checkBlocks #[a] #[]).toOption.isNone

def main (args : List String) : IO Unit := do
  let path :: chapters := args | throw <| IO.userError "Expected an example file and chapter paths"
  let input ← IO.FS.readFile path
  let blocks ← IO.ofExcept (Lean.Json.parse input >>= Lean.fromJson? :
    Except String (Array (String × String)))
  IO.ofExcept (checkChapters includedModules chapters)
  let parts ← IO.ofExcept (sections (%doc Guide))
  let files ← checkFiles parts
  let count ← IO.ofExcept (checkLinks parts)
  let actual ← (parts.flatMap (·.examples)).mapM fun (file, line, body) => do
    let loc ← IO.ofExcept (sourceLocation ("Guide.lean" :: chapters) file line)
    pure (loc, body)
  IO.ofExcept (checkBlocks blocks actual)
  IO.println s!"Checked {count} task links, {files} repository links and {blocks.size} Lean examples across {parts.size} sections."
