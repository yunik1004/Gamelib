import Std

structure Example where
  location : String
  source : String

/-- Use the import list printed above the example, independent of the chapter imports. -/
def preamble (line : String) (previous : Option String) : Option String := do
  if line == "Continue in the same file." then return ← previous
  guard (line.startsWith "Import `" && line.endsWith "`.")
  let modules := ((line.drop 8).dropEnd 2).toString.splitOn "`, `"
  guard (modules.all fun m => !m.isEmpty && !m.contains '`')
  return String.join (modules.map fun m => s!"import {m}\n")

#guard preamble "Import `A`, `B`." none == some "import A\nimport B\n"
#guard preamble "Continue in the same file." none == none
#guard preamble "Import `A` and `B`." none == none

def examples (path : System.FilePath) : IO (Array Example) := do
  let lines := (← IO.FS.readFile path).crlfToLf.splitOn "\n"
  let mut last := ""
  let mut inside := false
  let mut location := ""
  let mut source := ""
  let mut result : Array Example := #[]
  for line in lines, i in [1:lines.length + 1] do
    if inside then
      if line == "```" then
        result := result.push ⟨location, source⟩
        inside := false
      else
        source := source ++ line ++ "\n"
    else if line.startsWith "```lean" then
      location := s!"{path}:{i}"
      unless line == "```lean" do throw <| IO.userError s!"{location}: unsupported Lean fence"
      inside := true
      if path.extension == some "lean" then
        let some header := preamble last (result.back?.map (·.source))
          | throw <| IO.userError s!"{location}: missing import list or continuation"
        source := header
      else
        source := ""
      last := ""
    else if !line.trimAscii.isEmpty then
      last := line
  if inside then throw <| IO.userError s!"{location}: unclosed Lean block"
  return result

def check (ex : Example) : IO Unit := do
  let out ← IO.Process.output {cmd := "lean", args := #["--stdin", "-DwarningAsError=true"]} ex.source
  unless out.exitCode == 0 do
    throw <| IO.userError s!"{ex.location}\n{out.stdout}{out.stderr}"

def main : IO Unit := do
  let mut jobs := #[]
  for path in [System.FilePath.mk "../README.md", "../docs/Modules.md", "Guide.lean"] do
    jobs := jobs ++ (← examples path)
  for entry in (← System.FilePath.readDir "Guide") do
    if entry.path.extension == some "lean" then
      jobs := jobs ++ (← examples entry.path)
  if jobs.isEmpty then throw <| IO.userError "No Lean examples found"
  for i in [0:jobs.size:6] do
    let batch ← (jobs.extract i (i+6)).mapM fun job => IO.asTask (check job) .dedicated
    for task in batch do
      if let .error err := task.get then throw err
  IO.println s!"Checked {jobs.size} Lean blocks in separate processes."
