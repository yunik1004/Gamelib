import Lean.Data.Json
import Gamelib.Rig

namespace Gamelib
open Lean

local instance : FromJson UInt8 where
  fromJson? j := do
    let n : Nat ← fromJson? j
    if n > 255 then throw "RGB channel out of range"
    return n.toUInt8

deriving instance FromJson for Vec3, Box3, Rect, RGB, ImageFacts, MeshPart, MeshFacts
deriving instance FromJson for Bone, KeyTrack, MotionClip, RigFacts

private def readFacts {F : Type} [FromJson F] (path : System.FilePath) : IO F := do
  let reader := (← IO.getEnv "GAMELIB_READER").getD "tools/measure.py"
  let proc ← IO.Process.output { cmd := "python3", args := #["-B", reader, path.toString] }
  if proc.exitCode != 0 then throw (IO.userError s!"{path}: {proc.stderr.trimAscii}")
  match Json.parse proc.stdout >>= fromJson? with
  | .ok value => return value
  | .error msg => throw (IO.userError s!"{path}: {msg}")

def ImageFacts.read (path : System.FilePath) : IO ImageFacts := readFacts path
def MeshFacts.read (path : System.FilePath) : IO MeshFacts := readFacts path
def RigFacts.read (path : System.FilePath) : IO RigFacts := readFacts path

end Gamelib
