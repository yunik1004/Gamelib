import VersoManual
import Guide

open Verso.Genre.Manual

def main := manualMain (%doc Guide) (config := {
  destination := ".lake/build/manual"
  emitTeX := false
  emitHtmlSingle := .no
  emitHtmlMulti := .immediately
  htmlDepth := 2
})
