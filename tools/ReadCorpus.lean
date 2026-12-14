import Lean.Data.Json
open Lean

namespace Corpus

structure SourceLine where
  game : String
  path : String
  line : Nat
  kind : String
  reviewed : Bool
  text : String
  headers : Array String
  cells : Array String
  deriving FromJson

inductive Cell where
  | integer (value : Int)
  | decimal (value : Rat)
  | literal (value : String)

def classify (s : String) : Cell := Id.run do
  if let some n := s.toInt? then return .integer n
  if let [whole, frac] := s.splitOn "." then
    if let some n := whole.toInt? then
      if let some f := frac.toNat? then
        let part : Rat := (f : Rat) / 10 ^ frac.length
        return .decimal (if whole.startsWith "-" then n - part else n + part)
  return .literal s

#guard match classify "-0.125" with
  | .decimal n => n == -1/8
  | _ => false

inductive Entry where
  | prose (body : String)
  | fields (pairs : Array (String × Cell))
  | unaligned (cells : Array String)

def SourceLine.read (s : SourceLine) : Entry :=
  if s.kind == "body" then .prose s.text
  else if s.headers.isEmpty || s.headers.size != s.cells.size then .unaligned s.cells
  else .fields (s.headers.zip (s.cells.map classify))

end Corpus
open Corpus

def main : IO Unit := do
  let file ← IO.FS.Handle.mk ".lake/source-index.jsonl" .read
  let mut rows := 0
  let mut prose := 0
  let mut unaligned := 0
  let mut numeric := 0
  repeat
    let line ← file.getLine
    if line.isEmpty then break
    let .ok src := Json.parse line >>= (fromJson? (α := SourceLine))
      | throw (IO.userError s!"Invalid record at {rows + prose + unaligned + 1}")
    match src.read with
    | .prose _ => prose := prose + 1
    | .unaligned _ => unaligned := unaligned + 1
    | .fields fields =>
      rows := rows + 1
      for (_,value) in fields do
        match value with
        | .literal _ => pure ()
        | _ => numeric := numeric + 1
  IO.println s!"{rows} {prose} {unaligned} {numeric}"
