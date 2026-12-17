import Lake.Load.Toml
import Lake.Toml.Load
import Lean.Elab.ParseImportsFast

/-! Check the installation example against the package, documentation and proof toolchains. -/

namespace CheckPackage

private def repository := "https://github.com/yunik1004/gamelib.git"

private def parseToml (file source : String) : IO Lake.Toml.Table := do
  match ← (Lake.Toml.loadToml (Lean.Parser.mkInputContext source file)).toBaseIO with
  | .ok table => return table
  | .error log =>
    let messages ← log.toList.mapM (·.toString)
    throw <| IO.userError s!"{file}: invalid TOML\n{String.join messages}"

private def field {α : Type} [Lake.DecodeToml α] (table : Lake.Toml.Table)
    (key : Lean.Name) : Except String α :=
  match (table.decode key).run #[] with
  | .ok value #[] => .ok value
  | .error _ errors | .ok _ errors =>
    .error s!"Invalid {key}: {String.intercalate ", " (errors.toList.map (·.msg))}"

private def checkTargets (name : String) (targets : Array String) (driver : String) :
    Except String Unit := do
  unless name == "gamelib" do throw "Expected package name gamelib"
  unless targets == #["Gamelib"] do throw "Expected Gamelib as the only default target"
  unless driver == "GamelibTest" do throw "Expected GamelibTest as the test driver"

private def checkCoverage (globs : Array Lake.Glob) (name : Lean.Name) :
    Except String Unit := do
  unless globs.any (·.matches name) do
    throw s!"lake test skips {name}. Check GamelibTest.globs in lakefile.toml"

#guard (checkCoverage #[.submodules `GamelibTest] `GamelibTest.Nested.Case).toOption.isSome
#guard (checkCoverage #[.andSubmodules `GamelibTest] `GamelibTest.Example).toOption.isSome
#guard (checkCoverage #[.one `GamelibTest.Nested] `GamelibTest.Nested.Case).toOption.isNone
#guard (checkCoverage #[.one `GamelibTest.Only] `GamelibTest.Other).toOption.isNone

-- Listing modules and building extra dependencies do not elaborate test files.
open Lake.LeanLib in
private def buildsTests (facets : Array Lean.Name) : Bool :=
  facets.any fun f =>
    #[leanArtsFacet, elabArtsFacet, irArtsFacet, staticFacet, staticExportFacet, sharedFacet].contains f

#guard buildsTests #[Lake.LeanLib.leanArtsFacet]
#guard buildsTests #[Lake.LeanLib.modulesFacet, Lake.LeanLib.elabArtsFacet]
#guard !buildsTests #[]
#guard !buildsTests #[Lake.LeanLib.modulesFacet, Lake.LeanLib.extraDepFacet]

private def checkRoot (table : Lake.Toml.Table) : IO Nat := do
  let tests ← IO.ofExcept do
    checkTargets (← field table `name) (← field table `defaultTargets) (← field table `testDriver)
    let libraries : Array Lake.Toml.Table ← field table `lean_lib
    let names : Array String ← libraries.mapM (field · `name)
    unless names.contains "Gamelib" do throw "Missing lean_lib declaration for Gamelib"
    let some tests := libraries.find? (fun lib => (field lib `name).toOption == some "GamelibTest")
      | throw "Missing lean_lib declaration for GamelibTest"
    return tests
  let package : Lake.Toml.DecodeM (Lake.PackageConfig `gamelib `gamelib) :=
    Lake.PackageConfig.decodeToml table
  let library : Lake.Toml.DecodeM (Lake.LeanLibConfig `GamelibTest) :=
    Lake.LeanLibConfig.decodeToml tests
  let .ok pkg #[] := package.run #[] | throw <| IO.userError "Invalid package configuration"
  let .ok cfg #[] := library.run #[] | throw <| IO.userError "Invalid GamelibTest configuration"
  unless buildsTests cfg.defaultFacets do
    throw <| IO.userError "GamelibTest.defaultFacets must include a target that elaborates tests, such as leanArts"
  let directory := System.FilePath.mk ".." / pkg.srcDir / cfg.srcDir / "GamelibTest"
  unless (← IO.FS.realPath directory) == (← IO.FS.realPath "../GamelibTest") do
    throw <| IO.userError s!"Expected the test directory ../GamelibTest, found {directory}"
  let count ← IO.mkRef 0
  Lean.forEachModuleInDir "../GamelibTest" fun name => do
    IO.ofExcept (checkCoverage cfg.globs (`GamelibTest ++ name))
    count.modify (· + 1)
  let total ← count.get
  if total == 0 then throw <| IO.userError "No test modules found in GamelibTest"
  return total

#guard (checkTargets "gamelib" #["Gamelib"] "GamelibTest").toOption.isSome
#guard (checkTargets "Gamelib" #["Gamelib"] "GamelibTest").toOption.isNone
#guard (checkTargets "gamelib" #["Gamelib", "GamelibTest"] "GamelibTest").toOption.isNone
#guard (checkTargets "gamelib" #["Gamelib"] "Gamelib").toOption.isNone

private def checkDependency (deps : Array Lake.Dependency) : Except String Unit := do
  let #[dep] := deps.filter (·.name == `gamelib)
    | throw "README.md: expected one dependency named gamelib"
  let some (.git url rev dir) := dep.src?
    | throw "README.md: gamelib must resolve to a Git dependency"
  unless url == repository do throw s!"README.md: expected {repository}, found {url}"
  unless rev == some "main" do throw "README.md: expected the main branch in the installation example"
  unless dir.isNone do throw "README.md: gamelib uses the repository root"

private def sample : Lake.Dependency :=
  {name := `gamelib, scope := "", version := .none, src? := some (.git repository (some "main") none), opts := {}}

#guard (checkDependency #[sample]).toOption.isSome
#guard (checkDependency #[{sample with name := `Gamelib}]).toOption.isNone
#guard (checkDependency #[{sample with src? := some (.git "other" (some "main") none)}]).toOption.isNone
#guard (checkDependency #[{sample with src? := some (.path ".." false)}]).toOption.isNone
#guard (checkDependency #[{sample with src? := some (.git repository none none)}]).toOption.isNone
#guard (checkDependency #[{sample with src? := some (.git repository (some "main") (some "manual"))}]).toOption.isNone
#guard (checkDependency #[sample, sample]).toOption.isNone

private def checkPath (file : String) (expected : System.FilePath) (deps : Array Lake.Dependency) :
    Except String Unit := do
  let #[dep] := deps.filter (·.name == `gamelib)
    | throw s!"{file}: expected one dependency named gamelib"
  let some (.path path copy) := dep.src?
    | throw s!"{file}: expected a local gamelib dependency"
  if copy then throw s!"{file}: remove copy = true to use the working tree directly"
  unless path.normalize == expected.normalize do
    throw s!"{file}: expected gamelib at {expected}, found {path}"

private def sibling : Lake.Dependency := {sample with src? := some (.path "../gamelib")}
#guard (checkPath "guide" "../gamelib" #[sibling]).toOption.isSome
#guard (checkPath "guide" "../gamelib" #[{sibling with src? := some (.path "../gamelib" true)}]).toOption.isNone
#guard (checkPath "guide" "../gamelib" #[sample]).toOption.isNone
#guard (checkPath "manual" ".." #[sibling]).toOption.isNone
#guard (checkPath "manual" ".." #[sibling, sibling]).toOption.isNone

private def installationBlock (source file heading : String) (version : Option String) :
    Except String String := do
  let mut active := false
  let mut inExample := false
  let mut hasExample := false
  let mut comment := false
  let mut fence : Option (Char × Nat × String) := none
  let mut shown := false
  let mut snippets := #[]
  let mut snippet := ""
  let label := s!"[Lean {version.getD ""}](lean-toolchain)"
  for line in source.crlfToLf.splitOn "\n" do
    let token := line.trimAscii.toString
    if version.isSome then
      -- CheckExamples runs only top-level Lean fences. A hidden fence would
      -- otherwise compile even though readers cannot see the example.
      if fence.isNone && token.contains "<!--" then comment := true
      let marker := (token.dropWhile fun c => c == '>' || c == '-' || c.isWhitespace).toString
      if (marker.startsWith "```" || marker.startsWith "~~~") &&
          (marker.dropWhile marker.front).trimAscii.toString.toLower == "lean" then
        unless line == "```lean" && !comment && fence.isNone && inExample && !hasExample do
          throw "README.md: expected one top-level Lean block under ## Example"
      if comment then
        comment := !token.contains "-->"
        continue
    if let some (marker, width, lang) := fence then
      if token.length ≥ width && token.all marker then
        if active && lang == "toml" then snippets := snippets.push snippet
        if version.isSome && lang == "lean" then
          if (Lean.ParseImports.whitespace snippet {}).pos.atEnd snippet then
            throw "README.md: empty Lean example"
          hasExample := true
        fence := none
      else if (active && lang == "toml") || (version.isSome && lang == "lean") then
        snippet := snippet ++ line ++ "\n"
    else if token.startsWith "```" || token.startsWith "~~~" then
      let marker := token.front
      let width := (token.takeWhile marker).positions.length
      fence := some (marker, width, (token.drop width).trimAscii.toString)
      snippet := ""
    else if line.startsWith "## " || line.startsWith "# " then
      active := token == heading
      inExample := token == "## Example"
    else if active && version.isSome && token.contains "](lean-toolchain)" then
      unless token.contains label do throw s!"README.md: expected {label}"
      shown := true
  if version.isSome && !hasExample then
    throw "README.md: expected one complete Lean block under ## Example"
  if version.isSome && !shown then throw s!"README.md: missing installation link {label}"
  let #[source] := snippets | throw s!"{file}: expected one TOML block under {heading}"
  return source

private def installation (source version : String) :=
  installationBlock source "README.md" "## Installation" (some version)

private def demo := "```lean\n#check Nat\n```"
private def exampleReadme :=
  "## Installation\n[Lean 4.0](lean-toolchain)\n```toml\n[[require]]\n```\n## Example\n```toml\nx = 1\n```\n" ++ demo
#guard (installation exampleReadme "4.0").toOption == some "[[require]]\n"
#guard (installation exampleReadme "4.1").toOption.isNone
#guard (installation (exampleReadme.replace "```toml" "```sh") "4.0").toOption.isNone

#guard (installation (exampleReadme.replace "## Example" "## Usage") "4.0").toOption.isNone
#guard (installation (exampleReadme ++ "\n" ++ demo) "4.0").toOption.isNone
#guard ["", "```lean\n \n```", "```lean\n#check Nat", "<!--\n" ++ demo ++ "\n-->",
    "```lean\n-- no example\n/- no code -/\n```", "~~~md\n" ++ demo ++ "\n~~~",
    "````md\n" ++ demo ++ "\n````", "> ```lean\n> #check Nat\n> ```", "    " ++ demo,
    "## Documentation\n" ++ demo].all fun replacement =>
  (installation (exampleReadme.replace demo replacement) "4.0").toOption.isNone

private def checkMathlib (version : String) (deps : Array Lake.Dependency) : Except String Unit := do
  let #[dep] := deps.filter (·.name == `mathlib)
    | throw "proofs/lakefile.toml: expected one dependency named mathlib"
  let some (.git _ (some rev) _) := dep.src?
    | throw "proofs/lakefile.toml: expected a pinned Git dependency for mathlib"
  unless rev == s!"v{version}" do
    throw s!"proofs/lakefile.toml: expected mathlib v{version}, found {rev}"

private def mathlibPin : Lake.Dependency :=
  {sample with name := `mathlib, src? := some (.git "mathlib4" (some "v4.0.0") none)}
#guard (checkMathlib "4.0.0" #[sample, mathlibPin]).toOption.isSome
#guard (checkMathlib "4.1.0" #[mathlibPin]).toOption.isNone
#guard (checkMathlib "4.0.0" #[sample]).toOption.isNone
#guard (checkMathlib "4.0.0" #[mathlibPin, mathlibPin]).toOption.isNone
#guard (checkMathlib "4.0.0" #[{mathlibPin with src? := some (.git "mathlib4" none none)}]).toOption.isNone

private def checkToolchains (root manual api proofs : String) : Except String String := do
  unless root == manual do throw s!"manual/lean-toolchain: expected {root}, found {manual}"
  unless root == api do throw s!"docbuild/lean-toolchain: expected {root}, found {api}"
  unless root == proofs do throw s!"proofs/lean-toolchain: expected {root}, found {proofs}"
  let some version := root.dropPrefix? "leanprover/lean4:v" | throw s!"Unexpected Lean toolchain {root}"
  return version.toString

private def pin := "leanprover/lean4:v4.0.0"
#guard (checkToolchains pin pin pin pin).toOption == some "4.0.0"
#guard (checkToolchains pin "other" pin pin).toOption.isNone
#guard (checkToolchains pin pin "other" pin).toOption.isNone
#guard (checkToolchains pin pin pin "other").toOption.isNone

def check : IO Unit := do
  let read := fun path => do return (← IO.FS.readFile path).trimAscii.toString
  let version ← IO.ofExcept <| checkToolchains (← read "../lean-toolchain") (← read "lean-toolchain")
    (← read "../docbuild/lean-toolchain") (← read "../proofs/lean-toolchain")
  let source ← IO.ofExcept <| installation (← IO.FS.readFile "../README.md") version
  let snippet ← parseToml "README.md" source
  IO.ofExcept do checkDependency (← field snippet `require)
  let guide := "../docs/Modules.md"
  let block ← IO.ofExcept <| installationBlock (← IO.FS.readFile guide) guide "## Install or upgrade" none
  let exampleTable ← parseToml guide block
  IO.ofExcept do checkPath guide "../gamelib" (← field exampleTable `require)
  let proofs := "../proofs/lakefile.toml"
  for file in ["lakefile.toml", "../docbuild/lakefile.toml", proofs] do
    let project ← parseToml file (← IO.FS.readFile file)
    let deps ← IO.ofExcept (field project `require)
    IO.ofExcept (checkPath file ".." deps)
    if file == proofs then IO.ofExcept (checkMathlib version deps)
  let root ← parseToml "lakefile.toml" (← IO.FS.readFile "../lakefile.toml")
  let total ← checkRoot root
  IO.println s!"Checked the README example, Git and path installation examples, documentation and proof dependencies, package targets, {total} test modules and Lean {version} toolchains."

end CheckPackage

def main : IO Unit := CheckPackage.check
