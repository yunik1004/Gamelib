import Std

open System

/-! Refresh cached source links and restore missing recursor anchors in doc-gen4 v4.36.0. -/

private def hasSource (html uri : String) : Bool :=
  let escaped := (uri.replace "&" "&amp;").replace "\"" "&quot;"
  html.contains s!"<p class=\"gh_nav_link\"><a href=\"{escaped}\">source</a></p>"

private def sample := "<p class=\"gh_nav_link\"><a href=\"file:///a&amp;b<c/Gamelib.lean\">source</a></p>"
#guard hasSource sample "file:///a&b<c/Gamelib.lean"
#guard !hasSource sample "file:///new/Gamelib.lean"
#guard !hasSource "<a href=\"file:///Gamelib.lean\">source</a>" "file:///Gamelib.lean"

private def buildDir : FilePath := ".lake/build"

-- doc-gen4 v4.36.0 records these recursors under their parent declarations
-- in internal_names but links to the recursor names. Only the referenced
-- missing fragments are listed. Check them again when changing the toolchain.
private def recursors : List (String × List String) := [
  ("Prelude", ["Bool.casesOn", "Bool.rec", "Empty.rec", "Eq.ndrec", "Eq.ndrecOn",
    "Eq.rec", "Eq.recOn", "Except.casesOn", "False.rec", "HEq.rec", "List.rec",
    "Nat.casesOn", "Nat.rec", "Option.casesOn", "PLift.rec"]),
  ("Core", ["Sum.casesOn", "Sum.rec"]),
  ("Data/Int/Basic", ["Int.rec"]),
  ("Data/Int/Linear", ["Int.Internal.Linear.Poly.casesOn", "Int.Internal.Linear.Poly.rec"]),
  ("Data/Ord/Basic", ["Ordering.rec"]),
  ("Data/RArray", ["Lean.RArray.rec"]),
  ("Grind/AC", ["Lean.Grind.AC.Expr.rec", "Lean.Grind.AC.Seq.rec"]),
  ("WF", ["Acc.rec"])]

private def initPage (name : String) := buildDir / "doc" / "Init" / (name ++ ".html")

private def linkRecursor (html name : String) : Except String String := do
  match html.splitOn s!" id=\"{name}\"" with
  | [_] => pure ()
  | [_, _] => return html
  | _ => throw s!"Duplicate anchor for {name}"
  let parent := ".".intercalate (name.splitOn ".").dropLast
  let header := s!"<div class=\"decl\" id=\"{parent}\">"
  let [before, after] := html.splitOn header
    | throw s!"Expected one declaration for {parent} when linking {name}"
  let alias := s!"<span id=\"{name}\" style=\"display:block;scroll-margin-top:var(--fragment-offset)\"></span>"
  return before ++ header ++ alias ++ after

private def decl := "<div class=\"decl\" id=\"Eq\">"
#guard ((linkRecursor decl "Eq.rec").bind (linkRecursor · "Eq.ndrec")).toOption.any fun html =>
  html.contains " id=\"Eq.rec\"" && html.contains " id=\"Eq.ndrec\"" &&
  (linkRecursor html "Eq.ndrec").toOption == some html
#guard (linkRecursor "<div id=\"Eq.ndrec\">" "Eq.ndrec").toOption == some "<div id=\"Eq.ndrec\">"
#guard (linkRecursor (decl ++ decl) "Eq").toOption.isNone
#guard (linkRecursor decl "HEq.rec").toOption.isNone
#guard (linkRecursor (decl ++ decl) "Eq.rec").toOption.isNone

private def linkRecursors (page : FilePath) (names : List String) : IO Unit := do
  let html ← IO.FS.readFile page
  let linked ← IO.ofExcept (names.foldlM linkRecursor html)
  if linked == html then return
  let tmp := page.withExtension s!"{← IO.Process.getPID}.tmp"
  try
    IO.FS.writeFile tmp linked
    IO.FS.rename tmp page
  finally
    if ← tmp.pathExists then IO.FS.removeFile tmp

private def cacheModule? (file : String) : Option String :=
  [("declaration-data-", ".bmp"), ("backrefs-", ".json"), ("", ".doc"),
    ("", ".doc.hash"), ("", ".doc.trace")].findSome? fun (before, after) => do
    let rest ← file.dropPrefix? before
    let name := (← rest.dropSuffix? after).toString
    guard (name.startsWith "Gamelib." && !(name.splitOn ".").contains "")
    return name

#guard cacheModule? "declaration-data-Gamelib.Core.FloorSum.bmp" == some "Gamelib.Core.FloorSum"
#guard cacheModule? "backrefs-Gamelib.Time.json" == some "Gamelib.Time"
#guard cacheModule? "Gamelib.Time.doc" == some "Gamelib.Time"
#guard cacheModule? "Gamelib.Time.doc.trace" == some "Gamelib.Time"
#guard cacheModule? "Gamelib.Time.doc.hash" == some "Gamelib.Time"
#guard cacheModule? "declaration-data-GamelibTest.Time.bmp" == none
#guard cacheModule? "backrefs-Gamelib.json" == none
#guard cacheModule? "Gamelib.Time.doc.tmp" == none
#guard cacheModule? "Gamelib..doc" == none

-- doc-gen4 merges old module data into search and scans all HTML for the navbar.
private def checkCache : IO Unit := do
  let mut sources : Std.HashSet String := {}
  for path in ← FilePath.walkDir "../Gamelib" do
    if path.extension == some "lean" then
      sources := sources.insert (".".intercalate ((path.withExtension "").components.drop 1))
  let check := fun (name : String) (path : FilePath) => do
    unless sources.contains name do
      throw (IO.userError s!"Obsolete module {name} in {path}.\n\
        Move docbuild/.lake/build aside, then rerun the same command for a clean build.")
  let docs := buildDir / "doc"
  let pages := docs / "Gamelib"
  if ← pages.isDir then
    for page in ← pages.walkDir do
      if page.extension == some "html" then
        check (".".intercalate ((page.withExtension "").components.drop docs.components.length)) page
  let data := buildDir / "doc-data"
  if ← data.isDir then
    for entry in ← data.readDir do
      if let some name := cacheModule? entry.fileName then check name entry.path

private def staleModules (base : String) : IO (Array String) := do
  let mut stale := #[]
  for path in (← FilePath.walkDir "../Gamelib").push "../Gamelib.lean" do
    unless path.extension == some "lean" do continue
    let parts := path.components.drop 1
    let page := buildDir / "doc" / (FilePath.mk ("/".intercalate parts)).withExtension "html"
    if ← page.pathExists then
      if hasSource (← IO.FS.readFile page) (base ++ "/" ++ "/".intercalate parts) then continue
    stale := stale.push (String.intercalate "." (path.withExtension "" |>.components.drop 1))
  return stale

private def invalidate (name : String) : IO Unit := do
  let marker := buildDir / "doc-data" / name
  if ← marker.pathExists then IO.FS.removeFile marker

private def sourceBase : IO String := do
  try
    let uri ← IO.Process.run { cmd := "lake", args := #["query", "Gamelib:srcUri"] }
    let base := uri.trimAscii.toString
    if base.isEmpty then throw (IO.userError "Missing Gamelib source URI")
    -- Git can pick up an unrelated parent repository around an unpacked archive.
    if base.startsWith "https://" && !(← (FilePath.mk "../.git").pathExists) then
      let _ ← IO.Process.run {
        cmd := "git", args := #["-C", "..", "cat-file", "-e", "HEAD:./Gamelib.lean"] }
    return base
  catch e =>
    throw (IO.userError s!"{e}\nFor a source archive or a checkout without a Git origin, run\n\
      DOCGEN_SRC=file lean --run BuildDocs.lean")

-- doc-gen4 inserts local paths into URLs without percent-encoding them.
private def unsafeLocalPath (base : String) : Bool :=
  (base.startsWith "file://" || base.startsWith "vscode://file/") &&
    (base.contains '#' || base.contains '?' || base.contains '%')

#guard unsafeLocalPath "file:///work/game#1"
#guard unsafeLocalPath "vscode://file//work/game?draft"
#guard unsafeLocalPath "file:///work/game%20demo"
#guard !unsafeLocalPath "file:///work/game demo"
#guard !unsafeLocalPath "vscode://file//work/game demo"
#guard !unsafeLocalPath "https://github.com/example/game/blob/main/game%20demo"

def main : IO Unit := do
  checkCache
  let base ← sourceBase
  if unsafeLocalPath base then
    throw (IO.userError s!"doc-gen4 cannot reliably link to local sources at {base}.\n\
      Move the project to a path without #, ? or % and rerun the same command.")
  let stale ← staleModules base
  let manifest := buildDir / "doc-manifest.json"
  let present ← recursors.allM fun (name, _) => (initPage name).pathExists
  if !stale.isEmpty || !present || !(← manifest.pathExists) then
    invalidate "Gamelib--library.docs_built"
  if !stale.isEmpty then
    IO.println s!"Refreshing source links for {stale.size} modules."
    for name in stale do invalidate (name ++ ".doc")
  let child ← IO.Process.spawn { cmd := "lake", args := #["build", "Gamelib:docs"] }
  unless (← child.wait) == 0 do throw (IO.userError "Gamelib:docs failed")
  let remaining ← staleModules base
  unless remaining.isEmpty do
    throw (IO.userError s!"Missing or stale source links for {remaining.size} modules, including {remaining.take 3}")
  for (name, names) in recursors do linkRecursors (initPage name) names
