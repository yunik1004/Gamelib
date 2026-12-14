namespace Samples

structure Color where
  red : UInt8
  green : UInt8
  blue : UInt8
  deriving BEq, Repr

def Color.silver : Color := ⟨192,192,192⟩
def Color.black : Color := ⟨0,0,0⟩

inductive Material where
  | metal | leather | cloth | wood | crystal | custom (name : String)
  deriving BEq, Repr

inductive Part where
  | blade | grip | emblem | hair | body | custom (name : String)
  deriving BEq, Repr

structure Surface where
  part : Part
  color : Color
  material : Material
  deriving BEq, Repr

inductive Slot where
  | rightHand | leftHand | head | torso | back | custom (name : String)
  deriving BEq, Repr

inductive ItemKind where
  | sword | shield | armor | accessory | consumable | custom (name : String)
  deriving BEq, Repr

structure Item where
  name : String
  kind : ItemKind
  surfaces : List Surface := []
  deriving Repr

structure Equipment where
  slot : Slot
  item : Item
  visible : Bool := true
  deriving Repr

structure Character where
  name : String
  role : String
  appearance : List Surface := []
  gear : List Equipment := []
  deriving Repr

/-- Check for duplicate slots or parts. -/
def uniqueBy {α β : Type} [BEq β] (key : α → β) : List α → Bool
  | [] => true
  | a :: xs => !(xs.any fun b => key a == key b) && uniqueBy key xs

def Character.wellFormed (c : Character) : Bool :=
  uniqueBy Equipment.slot c.gear && uniqueBy Surface.part c.appearance &&
  c.gear.all fun e => uniqueBy Surface.part e.item.surfaces

structure DressCode where
  role : String
  slot : Slot
  kind : ItemKind
  required : List Surface := []
  mustShow : Bool := true

def DressCode.matches (d : DressCode) (c : Character) : Bool :=
  c.gear.any fun e =>
    e.slot == d.slot && e.item.kind == d.kind && (!d.mustShow || e.visible) &&
    d.required.all fun s => e.item.surfaces.contains s

def DressCode.offenders (d : DressCode) (cast : List Character) : List String :=
  (cast.filter fun c => c.role == d.role && !d.matches c).map Character.name

end Samples
