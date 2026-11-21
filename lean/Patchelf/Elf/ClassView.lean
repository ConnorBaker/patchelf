module

public import Patchelf.Elf.InterpSection

@[expose] public section
namespace Patchelf.Elf.ClassView

/-- ELF's two independent wire choices. Nominal field widths, including
    32-bit words in ELF64, are passed to the same scalar interpretation. -/
structure Format where
  wide : Bool
  msb : Bool
  deriving BEq, Repr

def Format.word (f : Format) := if f.wide then 8 else 4

def Format.digit (f : Format) (width significance : Nat) :=
  if f.msb then width - 1 - significance else significance

def Format.read (f : Format) (bs : ByteArray) (at_ bytes : Nat) : Nat := Id.run do
  let mut value := 0
  for i in [:bytes] do
    let j := f.digit bytes (bytes - 1 - i)
    value := value * 256 + (bs[at_ + j]?.getD 0).toNat
  return value

structure Span where
  pos : Nat
  len : Nat
  deriving BEq, Repr

def Span.within (s : Span) (size : Nat) : Bool := s.pos + s.len ≤ size

def Span.overlaps (a b : Span) : Bool :=
  a.len != 0 && b.len != 0 && a.pos < b.pos + b.len && b.pos < a.pos + a.len

/- Field declarations from the class-indexed gABI schemas in
   research/denotation/formats/Format.lean. A field has one location for
   observation and construction. The production carrier here is ByteArray. -/
inductive Slot where
  | ident | kind | machine | version | entry | phoff | shoff | flags
  | ehsize | phentsize | phnum | shentsize | shnum | shstrndx
  | offset | address | physicalAddress | fileSize | memorySize | alignment
  | name | link | info | entrySize | tag | value
  deriving BEq, Repr

abbrev Schema := List (Slot × Nat)

def Schema.size (schema : Schema) := (schema.map Prod.snd).sum

def Schema.locate : Schema → Slot → Nat → Span
  | [], _, pos => ⟨pos,0⟩
  | (label,width)::rest, wanted, pos =>
    if label == wanted then ⟨pos,width⟩ else Schema.locate rest wanted (pos+width)

def Format.header (f : Format) : Schema :=
  let w := f.word
  [(.ident,16),(.kind,2),(.machine,2),(.version,4),(.entry,w),(.phoff,w),(.shoff,w),
   (.flags,4),(.ehsize,2),(.phentsize,2),(.phnum,2),(.shentsize,2),(.shnum,2),(.shstrndx,2)]

def Format.program (f : Format) : Schema :=
  let w := f.word
  if f.wide then
    [(.kind,4),(.flags,4),(.offset,w),(.address,w),(.physicalAddress,w),
     (.fileSize,w),(.memorySize,w),(.alignment,w)]
  else
    [(.kind,4),(.offset,w),(.address,w),(.physicalAddress,w),
     (.fileSize,w),(.memorySize,w),(.flags,4),(.alignment,w)]

def Format.sectionTable (f : Format) : Schema :=
  let w := f.word
  [(.name,4),(.kind,4),(.flags,w),(.address,w),(.offset,w),(.fileSize,w),
   (.link,4),(.info,4),(.alignment,w),(.entrySize,w)]

def Format.dynamic (f : Format) : Schema := [(.tag,f.word),(.value,f.word)]

def Format.field (f : Format) (bs : ByteArray) (schema : Schema) (base : Nat) (slot : Slot) : Nat :=
  let s := schema.locate slot base
  f.read bs s.pos s.len

/-- Write through the same named field and byte significance interpretation
    used to read it. Reject missing slots and unrepresentable ELF32 values. -/
def Format.put (f : Format) (bs : ByteArray) (schema : Schema) (base : Nat)
    (slot : Slot) (value : Nat) : Except String ByteArray := do
  let field := schema.locate slot base
  unless field.len > 0 && field.within bs.size && value < 256^field.len do
    throw s!"value or location out of range for {repr slot}"
  let mut out := bs
  for i in [:field.len] do
    out := out.set! (field.pos + f.digit field.len i) ((value >>> (8*i)).toUInt8)
  return out

structure Section where
  name : Nat
  kind : Nat
  file : Span
  addr : Nat
  link : Nat
  deriving BEq, Repr

structure Segment where
  kind : Nat
  file : Span
  flags : Nat
  flagsByte : Nat
  deriving BEq, Repr

structure View where
  format : Format
  objType : Nat
  names : Nat
  ehdr : Span
  pht : Span
  sht : Span
  sections : Array Section
  segments : Array Segment
  deriving BEq, Repr

def identify (hdr : ByteArray) : Except String Format := do
  unless hdr.extract 0 4 == Layout.magic && hdr[6]? == some 1 do throw "invalid ELF identification"
  let some cls := hdr[4]? | throw "missing EI_CLASS"
  let some order := hdr[5]? | throw "missing EI_DATA"
  unless (cls == 1 || cls == 2) && (order == 1 || order == 2) do throw "unsupported ELF encoding"
  return Format.mk (cls == 2) (order == 2)

/-- SHN_UNDEF or an empty name table permits unnamed sections. Each nonzero
    sh_name of an actual section designates a byte in the elected table. -/
def checkNameOffsets (sections : Array α) (names : Nat) (size name : α → Nat) :
    Except String Unit := do
  let extent := if names == 0 then 0 else ((sections[names]?).map size).getD 0
  for h : i in [1:sections.size] do
    let off := name sections[i]
    if off != 0 && off >= extent then
      throw (if extent == 0 then "string table size is zero" else "section name offset out of bounds")

/-- Program and section headers are different wire records in ELF32 and ELF64.
    Sizes and field origins below follow gABI tables 2.1, 3.1 and 7.1. All
    scalar reads are inside a complete header or table checked before use. -/
def viewTables (hdr : ByteArray) (fileSize : Nat)
    (program sectionRow : Format → Nat → Slot → Nat) : Except String View := do
  let f ← identify hdr
  let header := f.header.size
  unless header ≤ hdr.size do throw "truncated ELF header"
  let read := f.field hdr f.header 0
  let obj := read .kind
  unless obj == 2 || obj == 3 do throw "wrong ELF type"
  let po := read .phoff
  let so := read .shoff
  let ps := read .phentsize
  let pn := read .phnum
  let ss := read .shentsize
  let sn := read .shnum
  let names := read .shstrndx
  unless po + pn*ps ≤ fileSize do throw "program header table out of bounds"
  unless so + sn*ss ≤ fileSize do throw "section header table out of bounds"
  unless ps == f.program.size do throw "program headers have wrong size"
  unless ss == f.sectionTable.size do throw "section headers have wrong size"
  unless names < sn do throw "string table index out of bounds"
  unless read .version == 1 && read .ehsize == header do throw "invalid ELF header version or size"
  let mut segments := #[]
  for i in [:pn] do
    let base := po + i*ps
    let p := program f base
    let flags := f.program.locate .flags base
    segments := segments.push ⟨p .kind, ⟨p .offset,p .fileSize⟩,
      p .flags, flags.pos + f.digit flags.len 0⟩
  let mut sections := #[]
  for i in [:sn] do
    let s := sectionRow f (so+i*ss)
    let file := Span.mk (s .offset) (s .fileSize)
    let kind := s .kind
    unless kind == 8 || file.within fileSize do
      throw (if file.pos > fileSize then "data offset extends past file end" else "data region extends past file end")
    sections := sections.push ⟨s .name,kind,file,s .address,s .link⟩
  checkNameOffsets sections names (·.file.len) (·.name)
  return ⟨f,obj,names,⟨0,header⟩,⟨po,pn*ps⟩,⟨so,sn*ss⟩,sections,segments⟩

/-- Interpret a complete file with the same header and table consumer used by traced readers.
    Field origins and the resulting ranges are absolute file offsets. -/
def view (bs : ByteArray) : Except String View :=
  viewTables bs bs.size (fun f => f.field bs f.program) (fun f => f.field bs f.sectionTable)

def Span.bytes (s : Span) (bs : ByteArray) := bs.extract s.pos (s.pos + s.len)

def View.section (v : View) (bs : ByteArray) (name : String) : Except String Section := do
  let some ns := v.sections[v.names]? | throw "invalid section name table"
  unless ns.kind == 3 do throw "invalid section name table"
  let table : StringTable := ⟨ns.file.bytes bs⟩
  let some s := v.sections.find? (fun s => table.lookup s.name == some name.toUTF8)
    | throw s!"cannot find section '{name}'"
  return s

def View.interpreter (v : View) (bs : ByteArray) : Except String ByteArray := do
  let s ← v.section bs ".interp"
  let some path := (StringTable.mk (s.file.bytes bs)).lookup 0 | throw "unterminated interpreter"
  return path

/-- Linux v6.12 load_elf_binary reads the first PT_INTERP by file offset,
    validates the declared extent and its last NUL, then opens its first pathname. -/
def View.kernelInterpreter (v : View) (bs : ByteArray) : Except String ByteArray := do
  let some p := v.segments.find? (·.kind == 3) | throw "missing PT_INTERP"
  let a := p.file
  unless a.within bs.size && 2 ≤ a.len && a.len ≤ 4096 && bs[a.pos+a.len-1]? == some 0 do
    throw "invalid PT_INTERP pathname extent"
  let some path := (StringTable.mk (a.bytes bs)).lookup 0 | throw "unterminated PT_INTERP"
  return path

def Format.rows (f : Format) (bs : ByteArray) (span : Span) (requireTerminator := true) : Except String (Array (Nat × Nat)) := do
  let schema := f.dynamic
  let stride := schema.size
  let mut rows := #[]
  unless span.within bs.size && (!requireTerminator || span.len % stride == 0) do throw "invalid dynamic extent"
  for i in [:span.len / stride] do
    let row := f.field bs schema (span.pos + i*stride)
    let tag := row .tag
    if tag == 0 then return rows
    rows := rows.push (tag,row .value)
  if requireTerminator then throw "unterminated dynamic table" else return rows

def stringRefTag (tag : Nat) := tag == 1 || tag == 14 || tag == 15 || tag == 29

def readRef (pool : ByteArray) (row : Nat × Nat) : Except String (Nat × ByteArray) := do
  let some name := (StringTable.mk pool).lookup row.2 | throw "invalid dynamic string"
  return (row.1,name)

def refStrings (pool : ByteArray) (rows : Array (Nat × Nat)) (enrolled := stringRefTag) :=
  rows.filterMapM fun row => if enrolled row.1 then some <$> readRef pool row else pure none

/-- The named section consumer uses its linked pool; the runtime consumer
    in ClassPlacement uses PT_DYNAMIC and virtual addresses with these same
    table and string interpretations. -/
def View.dynamicStrings (v : View) (bs : ByteArray) (enrolled := stringRefTag) :
    Except String (Array (Nat × ByteArray)) := do
  let dyn ← v.section bs ".dynamic"
  if dyn.kind == 8 then return #[]
  let pool ← v.section bs ".dynstr"
  unless dyn.kind == 6 && pool.kind == 3 && v.sections[dyn.link]? == some pool do
    throw "inconsistent dynamic string-table link"
  refStrings (pool.file.bytes bs) (← v.format.rows bs dyn.file) enrolled

/-- The public dependency listing reads physical records by section name.
    Section type and sh_link do not select the bytes for this command. -/
def View.printedNeeded (v : View) (bs : ByteArray) : Except String (Array (Except String ByteArray)) := do
  let dyn ← v.section bs ".dynamic"
  let strs ← v.section bs ".dynstr"
  unless strs.file.within bs.size do throw "string table extends past file end"
  let pool : StringTable := ⟨strs.file.bytes bs⟩
  unless pool.bytes.data.back? == some 0 do throw "string table is not NUL-terminated"
  unless dyn.file.within bs.size do throw "dynamic data region extends past file end"
  unless dyn.file.pos % v.format.word == 0 do throw "section content is not naturally aligned"
  let rows ← v.format.rows bs dyn.file false
  let refs := rows.filterMap fun (tag,off) => if tag == 1 then some off else none
  return refs.map fun off => do
    let some name := pool.lookup off | throw "string table index out of bounds"
    return name

def View.stack (v : View) := v.segments.find? (fun s => s.kind == 0x6474e551)

/-- Preserve every other declared section and non-LOAD segment's bytes when
    writing one explicit field. Sections of type NOBITS have no file bytes. -/
def View.exclusive (v : View) (span : Span) (ownerSection : Option Section := none)
    (ownerSegment : Option Segment := none) : Bool :=
  v.sections.all (fun s => some s == ownerSection || s.kind == 8 || !s.file.overlaps span) &&
    v.segments.all (fun p => some p == ownerSegment || p.kind == 1 || p.kind == 6 ||
      !p.file.overlaps span)

/-- The selected low-order octet carries PF_X in either byte order. The
    remaining bytes and all non-PF_X bits retain their original values. -/
def View.setStack (v : View) (bs : ByteArray) (enabled : Bool) : Except String ByteArray := do
  let some p := v.stack | throw "adding PT_GNU_STACK requires program header placement"
  let byte := Span.mk p.flagsByte 1
  let some before := bs[byte.pos]? | throw "missing stack flags"
  let after := if enabled then before ||| 1 else before &&& 0xfe
  if before == after then return bs
  unless !v.ehdr.overlaps byte && !v.sht.overlaps byte && v.exclusive byte do
    throw "stack flags overlap another ELF record"
  let out := bs.set! byte.pos after
  let got ← view out
  unless got.stack.map (fun s => s.flags % 2 == 1) == some enabled do throw "stack readback failed"
  return out

/-- Reuse the interpreter extent only when both advertised consumers select
    exactly this file window. Shorter text ends at its new NUL; program and
    section table coordinates are retained. -/
def View.setInterpreter (v : View) (bs : ByteArray) (path : ByteArray) : Except String ByteArray := do
  let s ← v.section bs ".interp"
  let wanted := InterpSection.visible path
  if s.file.bytes bs == path.push 0 && (v.kernelInterpreter bs).toOption == some wanted then return bs
  let #[p] := v.segments.filter (fun p => p.kind == 3) | throw "ambiguous interpreter segment"
  unless s.kind == 1 && (v.sections.filter (· == s)).size == 1 &&
      s.file == p.file && path.size < s.file.len do
    throw "interpreter replacement requires placement"
  unless !v.ehdr.overlaps s.file && !v.pht.overlaps s.file && !v.sht.overlaps s.file &&
      v.exclusive s.file (some s) (some p) do throw "interpreter overlaps another ELF record"
  let text := path ++ ByteArray.mk (Array.replicate (s.file.len - path.size) 0)
  let out := text.copySlice 0 bs s.file.pos text.size
  unless v.segments.all (fun q => q.kind != 6 || q.file == v.pht ||
      q.file.bytes bs == q.file.bytes out) do throw "interpreter edit changes another program payload"
  let target ← view out
  unless (← target.interpreter out) == wanted && (← target.kernelInterpreter out) == wanted do
    throw "interpreter readback failed"
  return out

end Patchelf.Elf.ClassView
