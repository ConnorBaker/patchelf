import Editor.NamedDynamic

namespace Editor.Dynamic
open Header (Area Entry)

/-- Protected virtual inputs and possible destination extents during loader setup. -/
structure MemorySupport where
  ranges : List Area := []
  destinations : List Area := []
  deriving Inhabited

namespace Linkage
private abbrev E := Except String

/-- The width of the *destination*, which may differ from the ELF word. The
    SPARC32 lazy binding may change an entire three-word procedure entry.
    The editor observes those bytes without decoding or rewriting code. -/
def relocWidth (f : Header.Format) (machine kind symSize : Nat) : E Nat := do
  if !f.wide then
    if machine == 18 && kind == 21 then return 12
    require ((machine == 18 && kind == 20) || (machine == 3 && [6,7,8].contains kind) || (machine == 40 && [21,22,23].contains kind) ||
      (machine == 22 && [10,11].contains kind) || (machine == 20 && [20,21].contains kind) || (machine == 8 && kind == 127) || (machine == 42 && [163,164].contains kind)) "unsupported ELF32 relocation"
    return 4
  if machine == 50 && kind == 129 then return 16
  if machine == 0x9026 && kind == 26 then return 8
  require ((machine == 62 && kind < 256) || (machine == 183 && kind ≥ 256)) "unsupported architecture relocation"
  if kind == 5 || kind == 1024 then return symSize
  if kind == 36 || kind == 1031 then return 16
  if [14,15].contains kind then return 1
  if [12,13,259,262].contains kind then return 2
  if [2,3,4,9,10,11,19,20,21,22,23,26,32,34,35,41,42,258,261].contains kind then return 4
  if [1,6,7,8,16,17,18,24,25,27,28,29,30,31,33,37,38,257,260,
      1025,1026,1027,1028,1029,1030,1032].contains kind then return 8
  throw "unknown relocation target width"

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

/-- DT_RELR adds the load bias to each selected word. Its initial contents and
    resulting referent are read from the supplied interpretation of the original. -/
def packedReads (f : Header.Format) (ps : Array Entry) (worlds : List Nat) (machine : Nat)
    (has : Nat → Bool) (value : Nat → E Nat) (referent : Nat → Acquisition.Reading Area) :
    Acquisition.Reading (Option (Area × Area) × MemorySupport) := do
  if ![35,36,37].any has then return (none,default)
  let table := Area.mk (← value 36) (← value 35)
  let w := f.width
  require ((← value 37) == w && table.len%w == 0) "invalid RELR stride"
  if table.len == 0 then return (none,default)
  let origin := fun (a : Area) => do
    let (_,off) ← mapped ps a
    require (visibleWith 4 ps worlds off a.pos a.len) "ambiguous RELR bytes"
    return off
  let start ← origin table
  let mut reads := [table]
  let mut destinations := []
  let mut next := 0
  for i in [:table.len/w] do
    let entry ← Acquisition.field f (start+i*w) w
    let bitmap := entry.testBit 0
    require (if bitmap then i != 0 else entry%w == 0 && entry ≥ next) "unqualified RELR address"
    let base := if bitmap then next else entry
    let slots := if bitmap then 8*w-1 else 1
    for j in [:slots] do
      if bitmap && !entry.testBit (j+1) then continue
      let dest : Area := ⟨base+j*w,w⟩
      require (dest.stop ≤ f.limit && !dest.overlaps table) "overlapping RELR table or address overflow"
      let initial ← Acquisition.field f (← origin dest) w
      destinations := dest :: destinations
      reads := dest :: (← referent initial) :: reads
      if machine == 40 then reads := ⟨initial/2*2,1⟩ :: reads
    next := base+slots*w
  return (some (table,⟨start,table.len⟩),⟨reads,destinations⟩)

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
