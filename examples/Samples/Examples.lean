import Gamelib
open Gamelib

inductive Tag where
  | royalKnight | sword | silver | blackGrip
  | warning | icon | visible
  deriving DecidableEq

inductive Rel where
  | rightHand | displays
  deriving DecidableEq

-- A single item must satisfy both color constraints.
def knightRule : Rule Tag Rel :=
  requires (.has .royalKnight) .rightHand
    (.both (.has .sword) (.both (.has .silver) (.has .blackGrip)))

def warningRule : Rule Tag Rel :=
  requires (.has .warning) .displays
    (.both (.has .icon) (.has .visible))

inductive AssetId where
  | knight | blade | alert | symbol
  deriving DecidableEq, Repr

def assets (silver held visible : Bool) : Graph AssetId Tag Rel where
  nodes := [.knight, .blade, .alert, .symbol]
  has x t := match x, t with
    | .knight, .royalKnight | .blade, .sword | .blade, .blackGrip
    | .alert, .warning | .symbol, .icon => true
    | .blade, .silver => silver
    | .symbol, .visible => visible
    | _, _ => false
  link x r y := match x, r, y with
    | .knight, .rightHand, .blade => held
    | .alert, .displays, .symbol => true
    | _, _, _ => false

def design : Rule Tag Rel := .both knightRule warningRule

theorem design_valid : Valid (assets true true true) design := by
  rw [valid_iff_no_violations]
  decide

example : violations (assets false true true) design = [.knight] := by decide
example : violations (assets true false true) design = [.knight] := by decide
example : violations (assets true true false) design = [.alert] := by decide

#eval violations (assets true true true) design
#eval violations (assets false true false) design
