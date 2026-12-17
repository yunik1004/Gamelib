import CheckImports
import CheckLinks

structure Example where
  location : String
  header : String
  body : String
  -- One source location per generated line, including imports and earlier blocks.
  origins : Array String
  closing : String

def Example.source (ex : Example) := ex.header ++ ex.body

/-- Use the import list printed above the example, independent of the chapter imports. -/
def preamble (line : String) (previous : Option Example) : Option String := do
  if line == "Continue in the same file." then return (← previous).source
  guard (line.startsWith "Import `" && line.endsWith "`.")
  let modules := ((line.drop 8).dropEnd 2).toString.splitOn "`, `"
  guard (modules.all fun m => (m.splitOn ".").all fun part =>
    match part.toList with
    | [] => false
    | c :: cs => Lean.isIdFirst c && cs.all Lean.isIdRest)
  guard (modules.eraseDups == modules)
  return String.join (modules.map fun m => s!"import {m}\n")

#guard preamble "Import `A`, `B`." none == some "import A\nimport B\n"
#guard preamble "Continue in the same file." none == none
#guard preamble "Import `A` and `B`." none == none
#guard preamble "Import `A`, `A`." none == none
#guard preamble "Import `A B`." none == none
#guard preamble "Import `A..B`." none == none

private def leanFence (line : String) : Bool :=
  (line.startsWith "```" || line.startsWith "~~~") &&
    (line.dropWhile (fun c => c == '`' || c == '~')).trimAsciiStart.toString.toLower.startsWith "lean"

/-- Read the same import header as Lake, including imports after block comments. -/
private def readImports (source : String) : Array Lean.Import :=
  (Lean.ParseImports.main source (Lean.ParseImports.whitespace source {})).imports

private def scan (path : System.FilePath) (text : String) : Except String (Array Example) := do
  let lines := text.crlfToLf.splitOn "\n"
  let chapter := path.extension == some "lean"
  let mut pending : Option (String × String) := none
  let mut inside := false
  let mut location := ""
  let mut header := ""
  let mut body := ""
  let mut origins := #[]
  let mut result : Array Example := #[]
  for line in lines, i in [1:lines.length + 1] do
    let trimmed := line.trimAscii.toString
    if inside then
      if line == "```" then
        if body.trimAscii.isEmpty then throw s!"{location}: empty Lean block"
        let ex : Example := ⟨location, header, body, origins, s!"{path}:{i}"⟩
        let imports := readImports ex.source
        if chapter && imports != readImports header then
          throw s!"{location}: move imports to the list above the example"
        if let some name := CheckImports.duplicateImport? ex.source imports then
          throw s!"{location}: duplicate import {name}"
        for imp in imports do
          if imp.module.getRoot == `GamelibTest then
            throw s!"{location}: test module {imp.module} is unavailable to library users"
        result := result.push ex
        inside := false
      else
        origins := origins.push s!"{path}:{i}"
        body := body ++ line ++ "\n"
    else if !trimmed.isEmpty then
      let here := s!"{path}:{i}"
      if leanFence trimmed then
        unless line == "```lean" do throw s!"{here}: unsupported Lean fence"
        if chapter then
          let some (_,prefixText) := pending
            | throw s!"{here}: missing import list or continuation"
          header := prefixText
        else
          header := ""
          origins := #[]
        pending := none
        inside := true
        body := ""
        location := here
      else if let some (whereFrom,_) := pending then
        throw s!"{whereFrom}: expected a Lean block after this header"
      else if chapter then
        if let some preludeText := preamble line result.back? then
          unless line == "Continue in the same file." do
            origins := Array.replicate (preludeText.splitOn "\n").length.pred here
          pending := some (here,preludeText)
        else if line == "Continue in the same file." then
          throw s!"{here}: no preceding example to continue"
  if inside then throw s!"{location}: unclosed Lean block"
  if let some (whereFrom,_) := pending then
    throw s!"{whereFrom}: missing Lean block after this header"
  return result

private def chapter (text : String) := (scan "Example.lean" text).toOption
#guard (chapter "Import `GamelibTest.Planning`.\n```lean\n#check Nat\n```").isNone
#guard (scan "README.md" "```lean\n/- note -/ import GamelibTest\n```").toOption.isNone
#guard (scan "README.md" "```lean\n/- import GamelibTest -/\n#check Nat\n```").toOption.isSome
private def first := "Import `A`.\n```lean\ndef n := 2\n```\n"
private def more := "Continue in the same file.\n```lean\n#check n\n```\n"
#guard (chapter more).isNone
#guard (chapter "```lean\n#check Nat\n```").isNone
#guard (chapter (first ++ "Import `B`.\n" ++ more)).isNone
#guard (chapter (first ++ "Import `B`.\n")).isNone
#guard (chapter (first ++ "Continue in the same file.\n```lean\n\n```")).isNone
#guard (chapter "Import `A`.\n```lean\nimport B\n```").isNone
#guard (chapter "Import `A`.\n```lean\n/- note -/ import B\n```").isNone
#guard (chapter "Import `A`.\n```lean\n/-\nimport B\n-/\n#check Nat\n```").isSome
#guard (scan "README.md" "```lean\nimport A /- note -/ import A\n```").toOption.isNone
#guard (scan "README.md" "```lean\nimport Init\n#check Nat\n```").toOption.isSome
#guard (scan "README.md" "```lean\nprelude\nimport Init\nimport Init\n```").toOption.isNone
#guard (scan "README.md" "```lean\nimport A\nimport B\n```").toOption.isSome
#guard (chapter "Import `A`.\n```lean\n#check n").isNone
#guard (scan "README.md" "  ```lean\n#check n\n  ```").toOption.isNone
#guard (chapter (first ++ more)).any fun jobs =>
  jobs.size == 2 && jobs.back?.map (·.body) == some "#check n\n" &&
  jobs.back?.map (·.source) == some "import A\ndef n := 2\n#check n\n"
#guard (chapter (first ++ "Import `B`.\n```lean\n#check m\n```\n" ++ more)).any fun jobs =>
  jobs.back?.map (·.source) == some "import B\n#check m\n#check n\n"

def examples (path : System.FilePath) : IO (Array Example) := do
  IO.ofExcept (scan path (← IO.FS.readFile path))

/-- Replace Lean's stdin line numbers with locations in the original document. -/
private def Example.diagnostics (ex : Example) (output : String) : String :=
  String.intercalate "\n" <| (output.splitOn "\n").map fun line => Id.run do
    let some rest := line.dropPrefix? "<stdin>:" | return line
    let number := rest.takeWhile Char.isDigit
    let some n := number.toString.toNat? | return line
    let suffix := rest.drop number.positions.length
    if n == 0 || !suffix.startsWith ":" then return line
    if n == ex.origins.size + 1 && suffix.startsWith ":0:" then
      return ex.closing ++ suffix.toString
    let some origin := ex.origins[n - 1]? | return line
    return origin ++ suffix.toString

#guard (chapter (first ++ "\nMore text.\n" ++ more ++ more)).any fun jobs =>
  jobs.back?.any fun ex =>
    ex.diagnostics "<stdin>:1:0: error\n<stdin>:2:1: warning\n<stdin>:3:3: note\n<stdin>:4:0: error" ==
      "Example.lean:1:0: error\nExample.lean:3:1: warning\nExample.lean:9:3: note\nExample.lean:13:0: error"
#guard (chapter "Import `A`, `B`.\n\n```lean\n#check x\n```").any fun jobs =>
  jobs.back?.any fun ex =>
    ex.origins == #["Example.lean:1", "Example.lean:1", "Example.lean:4"] &&
    ex.diagnostics "<stdin>:4:0: error" == "Example.lean:5:0: error" &&
    ex.diagnostics "<stdin>:0:0\n<stdin>:4:1\ntext <stdin>:1:1" ==
      "<stdin>:0:0\n<stdin>:4:1\ntext <stdin>:1:1"
#guard (scan "README.md" "\r\n```lean\r\n#check n\r\n```").toOption.any fun jobs =>
  jobs.back?.any fun ex => ex.diagnostics "<stdin>:1:7: error" == "README.md:3:7: error"

def check (ex : Example) : IO Unit := do
  -- A removed module can still have a loadable .olean in the shared build tree.
  for imp in readImports ex.source do
    if imp.module.getRoot == `Gamelib then
      let file := Lean.modToFilePath ".." imp.module "lean"
      unless ← file.pathExists do
        throw <| IO.userError s!"{ex.location}: no source for import {imp.module} at {file}"
  -- Lean adds its own standard library. Keep Verso and the compiled guide out of scope.
  let out ← IO.Process.output {
    cmd := "lean", args := #["--stdin", "-DwarningAsError=true"]
    env := #[("LEAN_PATH", some "../.lake/build/lib/lean")]
  } ex.source
  unless out.exitCode == 0 do
    throw <| IO.userError s!"{ex.location}\n{ex.diagnostics out.stdout}{ex.diagnostics out.stderr}"

def runChecker (args : Array String) : IO Unit := do
  let out ← IO.Process.output {cmd := "lean", args := #["-DwarningAsError=true"] ++ args}
  unless out.exitCode == 0 do throw <| IO.userError (out.stdout ++ out.stderr)
  IO.print out.stdout

private def workerCount (value : Option String) : Option Nat :=
  match value with
  | none => some 6
  | some raw => raw.toNat?.filter (· > 0)

#guard workerCount none == some 6
#guard workerCount (some "1") == some 1
#guard workerCount (some "0") == none
#guard workerCount (some "many") == none

/-- Start the next example as soon as a worker finishes. On failure, stop taking new
jobs and wait for the remaining Lean processes before reporting the error. -/
private def checkAll (jobs : Array Example) (workers : Nat) : IO Unit := do
  let pending ← Std.Mutex.new jobs.toList
  let worker : IO Unit := do
    repeat
      let next ← pending.atomically do
        let rest ← get
        set rest.tail
        return rest.head?
      let some job := next | break
      try check job
      catch e =>
        pending.atomically (set ([] : List Example))
        throw e
  let tasks ← (List.range (min workers jobs.size)).mapM fun _ => IO.asTask worker .dedicated
  let mut errors := #[]
  for task in tasks do
    if let .error err := task.get then errors := errors.push err
  unless errors.isEmpty do
    throw <| IO.userError (String.intercalate "\n" (errors.toList.map toString))

def main : IO Unit := do
  let some workers := workerCount (← IO.getEnv "GAMELIB_EXAMPLE_JOBS")
    | throw <| IO.userError "GAMELIB_EXAMPLE_JOBS must be a positive integer"
  runChecker #["--run", "CheckPackage.lean"]
  runChecker #["--run", "CheckPublish.lean"]
  runChecker #["CheckModules.lean"]
  CheckLinks.check
  let mut jobs ← examples "Guide.lean"
  let chapters := (← System.FilePath.walkDir "Guide").filter (·.extension == some "lean")
  for file in chapters do
    jobs := jobs ++ (← examples file)
  let blocks := jobs.map fun job => (job.location.replace "\\" "/", job.body)
  -- The Lean process can emit errors before it reads any input. A file keeps
  -- the full manual out of the stdin pipe while those diagnostics are pending.
  IO.FS.withTempDir fun dir => do
    let path := dir / "examples.json"
    IO.FS.writeFile path (Lean.toJson blocks).compress
    runChecker (#["--run", "CheckGuide.lean", path.toString] ++ chapters.map toString)
  for path in [System.FilePath.mk "../README.md", "../docs/Modules.md"] do
    jobs := jobs ++ (← examples path)
  checkAll jobs workers
  IO.println s!"Checked {jobs.size} Lean blocks in separate processes."
