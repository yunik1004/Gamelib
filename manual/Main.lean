import VersoManual
import Guide
import Publish

open Verso.Genre.Manual

private def destination : System.FilePath := ".lake/build/manual"

private def render (args : List String) (output : System.FilePath) : IO UInt32 :=
  manualMain (%doc Guide) (options := args) (config := {
    destination := output
    emitTeX := false
    emitHtmlSingle := .no
    emitHtmlMulti := .immediately
    htmlDepth := 2
  })

def main (args : List String) : IO UInt32 :=
  if args.isEmpty then ManualBuild.publish destination (render [])
  else if args.contains "--output" then render args destination
  else ManualBuild.withLock destination (render args destination)
