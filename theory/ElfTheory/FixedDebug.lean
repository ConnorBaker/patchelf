import ElfTheory.FirstPathO32

namespace ElfTheory.FixedDebug
open Editor Header ElfTheory

/-- Change the origin of an address-relative operand in its ELF word width. -/
def shift (f : Format) (mips : Bool) (δ : BitVec (8*f.width)) (r : Nat × Nat) :=
  if mips && r.1 == 0x70000035 then (r.1,(BitVec.ofNat _ r.2 + δ).toNat) else r

def prepend (f : Format) (mips : Bool) (old : List (Nat × Nat)) :=
  (21,0) :: old.map (shift f mips (-.ofNat _ (2*f.width)))

/-- Interpret each row at the address where its consumer reads it. -/
def meaning (f : Format) (mips : Bool) (va : Nat) (rows : List (Nat × Nat)) :=
  rows.mapIdx fun i => shift f mips (.ofNat _ (va+2*f.width*i))

/-- Select the stopped numeric tape without demanding any string pool. -/
def numeric (src : ByteArray) : Except String (List Removal.Row) := do
  let dyn := (← Section.site src ".dynamic".toUTF8).entry
  let (_,ps) ← Section.rows src true
  let [p] := ps.toList.filter (·.kind == 2) | throw "requires one PT_DYNAMIC"
  let f := format src
  Dynamic.require (p.file == dyn.file && p.va == dyn.va && dyn.kind == 6 && p.file.len ≤ p.extent)
    "named and runtime DYNAMIC differ"
  let _ ← Dynamic.Linkage.backing ps dyn
  Dynamic.require (Dynamic.Linkage.visibleWith 4 ps (pageSizes.filter (compatible ps)) dyn.file.pos dyn.va dyn.file.len)
    "unmapped DYNAMIC prefix"
  let bytes := dyn.file.bytes src
  Dynamic.require (bytes.size % (2*f.width) == 0) "invalid DYNAMIC extent"
  DynamicRows.scan f bytes

def wanted (o : Removal.Original src true) : List Removal.Row :=
  prepend o.root.f (o.root.machine == 8) o.rows

def payload (o : Removal.Original src true) :=
  DynamicRows.write o.root.f (o.root.named.file.bytes src) (wanted o)

def retained? (o : Removal.Original src true) : Option (List Area) := do
  let g := o.root
  let mips := g.machine == 8
  let targets := [g.named.file]
  let held ← if mips then FirstPathO32.protect? src g o.rows g.programs targets
    else Removal.subscribers? src g o.rows targets
  let _ ← (ResolutionNote.inspect src).toOption
  Removal.licensesStartup? src g o.rows (if mips then o.rows else wanted o)
    held (legacyNotes := false) (processorTag := fun tag => mips && Dynamic.Linkage.o32Tag tag)

def frame (src : ByteArray) (areas : List Area) := (ResolutionNote.noteState src.size).spans src ++ areas

/-- All decisions refer to the original and the prescribed serialized table. -/
def granted (o : Removal.Original src true) (areas : List Area) : Bool :=
  o.rows.length+1 ≤ (o.root.named.file.bytes src).size/(2*o.root.f.width) &&
    Removal.licensed o (payload o) (frame src areas)

def output (o : Removal.Original src true) := emit src [(o.root.named.file.pos,payload o)]

def change (o : Removal.Original src true) : Except String ByteArray := do
  let some held := retained? o | throw "original startup subscribers"
  if granted o held then return output o else throw "no compatible fixed DYNAMIC encoding"

def edit (src : ByteArray) : Except String ByteArray := do
  let tape ← numeric src
  if tape.any (·.1 == 21) then return src
  let some o := Removal.original? src true | throw "original DYNAMIC and pools"
  if o.rows = tape then change o else throw "inconsistent DYNAMIC selection"

end ElfTheory.FixedDebug
