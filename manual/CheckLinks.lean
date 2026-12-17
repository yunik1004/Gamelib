import Verso.Output.Html.Markdown

/-! Check repository links in the Markdown guides with Verso's Markdown parser. -/

namespace CheckLinks
open Verso.Output.Html

private structure Page where
  links : Array String := #[]
  anchors : Std.HashSet String := {}
  deriving Inhabited

-- The Markdown guides use ASCII headings. Repeated headings get numeric suffixes.
private def slug (s : String) : String :=
  (String.ofList (s.toLower.toList.filter fun c => c.isAlphanum || " -_".contains c)).replace " " "-"

private def heading (page : Page) (title : String) : Page := Id.run do
  let base := slug title
  let mut anchor := base
  for i in [1:page.anchors.size+2] do
    unless page.anchors.contains anchor do break
    anchor := s!"{base}-{i}"
  return {page with anchors := page.anchors.insert anchor}

#guard slug "Time, space and input" == "time-space-and-input"
#guard ((heading (heading {} "API") "API").anchors.contains "api-1")

private partial def inlines (xs : Array MD4Lean.Text) : StateM Page Unit := do
  for x in xs do
    match x with
    | .a url _ _ children | .img url _ children =>
      modify fun p => {p with links := p.links.push (Markdown.attrText url)}
      inlines children
    | .em ys | .strong ys | .del ys | .u ys | .wikiLink _ ys => inlines ys
    | _ => pure ()

private partial def blocks (xs : Array MD4Lean.Block) : StateM Page Unit := do
  for x in xs do
    match x with
    | .p ys => inlines ys
    | .header _ ys =>
      modify (heading · (Markdown.plain ys))
      inlines ys
    | .ul _ _ items | .ol _ _ _ items => for item in items do blocks item.contents
    | .blockquote ys => blocks ys
    | .table head rows =>
      head.forM inlines
      for row in rows do row.forM inlines
    | .code .. | .html .. | .hr => pure ()

#guard ((blocks #[.table #[#[.a #[.normal "a"] #[] false #[]]]
    #[#[#[.img #[.normal "b"] #[] #[]]]], .p #[.code #["[x](missing)"]]]).run {}).2.links ==
  #["a","b"]

private def readPage (file : System.FilePath) : IO Page := do
  let some doc := Markdown.parse (← IO.FS.readFile file)
    | throw <| IO.userError s!"{file}: invalid Markdown"
  return ((blocks doc.blocks).run {}).2

-- A leading slash starts at the repository root. Add the manual's parent
-- directory only after checking that no component climbs above the root.
private def target (source : String) (url : String) :
    Except String (Option (System.FilePath × String)) := do
  let parts := url.splitOn "#"
  let raw := ((parts.headD "").splitOn "?").headD ""
  let afterScheme := raw.dropWhile (fun c : Char => c.isAlphanum || "+-.".contains c)
  if raw.startsWith "mailto:" || afterScheme.startsWith "://" ||
      raw.startsWith "//" then return none
  let path := System.Uri.unescapeUri raw
  let anchor := System.Uri.unescapeUri (String.intercalate "#" parts.tail)
  let mut dirs := if path.startsWith "/" || path.isEmpty then [] else
    (source.splitOn "/").reverse.tail
  for part in (if path.isEmpty then source else path).splitOn "/" do
    match part with
    | "" | "." => continue
    | ".." =>
      if dirs.isEmpty then throw "link escapes repository"
      dirs := dirs.tail
    | name =>
      if name.contains '\\' || name.contains '\x00' || (System.FilePath.mk name).isAbsolute then
        throw "invalid repository path"
      dirs := name :: dirs
  return some (System.mkFilePath (".." :: dirs.reverse),anchor)

#guard (target "docs/Modules.md" "#index").toOption ==
  some (some (System.mkFilePath ["..","docs","Modules.md"],"index"))
#guard (target "README.md" "docs/M.md?from=https://example.org/#intro").toOption ==
  some (some (System.mkFilePath ["..","docs","M.md"],"intro"))
#guard (target "GamelibTest/README.md" "/docs/A%20B.md#build%2Ddocs").toOption ==
  some (some (System.mkFilePath ["..","docs","A B.md"],"build-docs"))
#guard (target "docs/Modules.md" ".././README.md").toOption ==
  some (some (System.mkFilePath ["..","README.md"],""))
#guard target "README.md" "https://example.org/" matches .ok none
#guard target "README.md" "//example.org/" matches .ok none
#guard target "README.md" "mailto:author@example.org" matches .ok none
#guard target "README.md" "../path://outside" matches .error _
#guard target "docs/Modules.md" "../../outside" matches .error _
#guard target "docs/Modules.md" "/%2E%2E/outside" matches .error _
#guard target "README.md" "..%5Coutside" matches .error _

def check : IO Unit := do
  let files : Array String :=
    #["README.md", "AGENTS.md", "GamelibTest/README.md", "docs/Modules.md"]
  let mut count := 0
  for source in files do
    let file := System.mkFilePath (".." :: source.splitOn "/")
    let page ← readPage file
    for url in page.links do
      let result ← IO.ofExcept <| (target source url).mapError fun msg => s!"{file}: {msg} '{url}'"
      let some (dest,anchor) := result | continue
      unless ← dest.pathExists do throw <| IO.userError s!"{file}: missing link target '{url}'"
      if !anchor.isEmpty && dest.extension == some "md" then
        let other ← if dest == file then pure page else readPage dest
        unless other.anchors.contains anchor do
          throw <| IO.userError s!"{file}: missing heading for '{url}'"
      count := count + 1
  IO.println s!"Checked {count} local links in {files.size} Markdown files."

end CheckLinks
