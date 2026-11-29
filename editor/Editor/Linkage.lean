import Editor.NamedDynamic

namespace Editor.Dynamic
open Header (Area Entry)

/-- All protected virtual byte ranges and the subset the dynamic linker writes. -/
structure MemorySupport where
  ranges : List Area := []
  destinations : List Area := []
  deriving Inhabited

namespace Linkage
private abbrev E := Except String

def unique (xs : List α) (why : String) : E α :=
  match xs with | [x] => .ok x | _ => .error why

/-- A relative pointer in the active string table subscribes to its suffix through NUL.
    Outside that table the pointer itself supplies no extent beyond the first byte. -/
def relativeTarget [Monad m] (pool : Area) (va : Nat) (wireSize : Nat → m Nat) : m Area := do
  if va < pool.pos || pool.stop ≤ va then return ⟨va,1⟩
  return ⟨va,← wireSize (va-pool.pos)⟩

def mapped (ps : Array Entry) (target : Area) : E (Entry × Nat) := do
  let p ← unique (ps.toList.filter fun p => p.kind == 1 &&
    target.overlaps ⟨p.va,p.extent⟩) "missing or ambiguous runtime LOAD"
  require ((Area.mk p.va p.file.len).covers target && p.file.len ≤ p.extent) "unbacked runtime table"
  return (p,p.file.pos + (target.pos-p.va))

def visibleWith (mask : Nat) (ps : Array Entry) (worlds : List Nat) (off va len : Nat) : Bool :=
  worlds.contains 4096 && worlds.all (fun q => Header.filePagesWith ps q (fun flags => flags &&& mask == mask) off va len)

def backing (ps : Array Entry) (sec : Entry) : E Entry := do
  let (p,off) ← mapped ps ⟨sec.va,sec.file.len⟩
  require (off == sec.file.pos) "runtime and section file origins differ"
  return p

def words (ps : Array Entry) (worlds : List Nat) (va len : Nat) : E Nat := do
  let (_,off) ← mapped ps ⟨va,len⟩
  require (va%4 == 0 && visibleWith 6 ps worlds off va len) "unbacked or unwritable secure linkage words"
  return off

/-- Processor tags whose o32 startup meanings have been accounted for here. -/
def o32Tag (t : Nat) := 0x70000000 ≤ t && t ≤ 0x7fffffff &&
  [1,5,6,10,17,18,19,22,50,53].contains (t-0x70000000)

def o32 (b : ByteArray) (tags : List Nat) : Bool :=
  let f := Header.format b
  !f.wide && (f.read b 16 2).toOption == some 2 && (f.read b 36 4).toOption.any (fun flags => flags &&& 0xf020 == 0x1000) &&
  tags.all (fun tag => ![7,8,17,18,35,36,37].contains tag &&
    (tag < 0x70000000 || tag > 0x7fffffff || o32Tag tag))

/-- The primary MIPS GOT has local words followed by one word per trailing dynamic symbol.
    The PLT GOT and the debugger's RLD_MAP have separate startup writes. -/
def mipsGOT (b : ByteArray) (ps ss : Array Entry) (dyn sym : Entry) (worlds tags : List Nat)
    (value : Nat → E Nat) (relative : List (Nat × Nat)) : E MemorySupport := do
  let f := Header.format b
  require (o32 b tags && (← value 0x70000001) == 1 && (← value 0x70000005) == 2) "unsupported MIPS linkage"
  let got ← value 3
  let localCount ← value 0x7000000a
  let total ← value 0x70000011
  let first ← value 0x70000013
  require (localCount ≥ 2 && first ≤ total && total*16 == sym.file.len) "invalid MIPS GOT dimensions"
  let entries := localCount+(total-first)
  let g ← words ps worlds got (4*entries)
  require ((← f.read b g 4) == 0 && (← f.read b (g+4) 4) == 0x80000000) "requires GNU primary GOT"
  let absolute ← if tags.contains 0x70000016 then some <$> value 0x70000016 else pure none
  let offsets := relative.map fun (operand,delta) => (ElfTheory.FixedDebug.shift f true (.ofNat _ (dyn.va + (operand-4-dyn.file.pos))) (0x70000035,delta)).2
  let primary : Area := ⟨got,4*entries⟩
  let mut writes := [primary]
  for va in (absolute.toList ++ offsets).eraseDups do
    let _ ← words ps worlds va 4
    let cell : Area := ⟨va,4⟩
    require (!primary.overlaps cell) "overlapping MIPS linkage tables"
    writes := writes ++ [cell]
  let mut roots := []
  for i in [2:entries] do roots := (← f.read b (g+4*i) 4) :: roots
  for i in [first:total] do
    let pos := sym.file.pos+16*i
    let info ← f.read b (pos+12) 1
    require ((← f.read b (pos+14) 2) == 0 && [1,2].contains (info/16) && [0,2].contains (info%16)) "uninspected global MIPS GOT symbol"
    roots := (← f.read b (pos+4) 4) :: roots
  if tags.contains 23 then
    let plt ← value 0x70000032
    let size ← value 2
    require ((← value 20) == 17 && size%8 == 0) "invalid MIPS PLT relocation dimensions"
    let table : Area := ⟨plt,4*(2+size/8)⟩
    let off ← words ps worlds plt table.len
    require (writes.all (!table.overlaps ·) && (← f.read b off 8) == 0) "overlapping or prelinked MIPS PLT"
    writes := table :: writes
    for i in [:size/8] do roots := (← f.read b (off+8+4*i) 4) :: roots
  let mut reads := writes
  for va in roots.mergeSort |>.eraseReps do
    if va == 0 then continue
    let sec ← unique (ss.toList.filter fun s => s.kind == 1 && (Area.mk s.va s.file.len).covers ⟨va,1⟩) "unowned MIPS GOT referent"
    let a : Area := ⟨sec.va,sec.file.len⟩
    require (writes.all (!a.overlaps ·)) "mutable MIPS GOT referent"
    if reads.contains a then continue
    let _ ← backing ps sec
    require ((← f.read b (sec.base+8) 4) &&& 2 != 0 &&
      visibleWith 4 ps worlds sec.file.pos sec.va sec.file.len) "unmapped MIPS GOT referent"
    reads := a :: reads
  return ⟨reads,writes⟩

end Linkage
end Editor.Dynamic
