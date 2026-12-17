import Gamelib.Presentation.Assembly.Slot

namespace GamelibTest.MountSlot
open Gamelib

private def parts : Assembly Nat String String :=
  [⟨⟨0,"root","frame"⟩,[⟨"head",1⟩,⟨"lost",9⟩]⟩,
   ⟨⟨1,"head","case"⟩,[⟨"lamp",2⟩,⟨"lamp",3⟩,⟨"back",0⟩]⟩,
   ⟨⟨2,"lamp","amber"⟩,[]⟩,
   ⟨⟨2,"duplicate","red"⟩,[]⟩,
   ⟨⟨3,"lamp","blue"⟩,[]⟩]

private def head : MountPath Nat String := ⟨0,["head"]⟩
private def read (parent : MountPath Nat String) (slot : String) :=
  match parts.index.readSlot parent slot with
  | .ok value => Sum.inr value
  | .error e => Sum.inl e

#guard read head "lamp" == .inr (some ⟨2,"lamp","amber"⟩)
#guard read head "spare" == .inr none
#guard read ⟨0,[]⟩ "spare" == .inr none
#guard read ⟨7,[]⟩ "lamp" == .inl (.missingPart 7)
#guard read ⟨0,["spare"]⟩ "lamp" == .inl (.missingSlot 0 "spare")
#guard read ⟨0,["head","absent","extra"]⟩ "lamp" == .inl (.missingSlot 1 "absent")
#guard read ⟨0,[]⟩ "lost" == .inl (.missingPart 9)
#guard read ⟨0,["lost"]⟩ "spare" == .inl (.missingPart 9)
#guard read ⟨0,["head","back","head"]⟩ "lamp" == .inr (some ⟨2,"lamp","amber"⟩)

example : parts.readSlot head "lamp" = .ok (some ⟨2,"lamp","amber"⟩) :=
  (parts.readSlot_some_iff head "lamp" _).mpr (by decide)

example : parts.readSlot head "spare" = .ok none :=
  (parts.readSlot_none_iff head "spare").mpr ⟨⟨1,"head","case"⟩,by decide,by decide⟩

example : parts.readSlot ⟨0,[]⟩ "lost" = .error (.missingPart 9) :=
  parts.readSlot_dangling _ _ (p := ⟨0,"root","frame"⟩) (by decide) (by decide) (by decide)

end GamelibTest.MountSlot
