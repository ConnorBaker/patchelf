import TypedTable
import NameOnlyRuntimeCore
import Header

/- Partial runtime-view profile, not ELF validity or loader execution: ordinary
AArch64 EXEC/DYN ELF64 in either byte order, unique file-backed PT_DYNAMIC,
terminated bounded dynamic prefix, unique consumed tags, RELA MAIN/PLT roles.
REL/RELR tags are opaque here: main = none never asserts absence of relocations.
No section headers are required. Overlapping roles remain separate memberships;
this module neither concatenates nor executes them. Sources: gABI §7/§8,
https://gabi.xinuos.com/v42/elf/08-dynamic.html and ROLE-REVIEW.md. -/
namespace ElfDenotation.TypedRelocations.RuntimeRoles
open Growth Growth.FormatSpec ScalarDescriptionProbe

abbrev Program := ProgramFields .elf64
abbrev Dynamic := Schema.Values (dynamic .elf64)

def segments (programs : List Program) : Array Segment :=
  (programs.map fun row => ⟨row.kind.val,row.flags.val,row.offset.val,row.address.val,
    row.fileSize.val,row.memorySize.val⟩).toArray

def headerProfile (size : Nat) (h : HeaderValues .elf64) : Bool :=
  (h.kind.val == 2 || h.kind.val == 3) && h.machine.val == 183 && h.version.val == 1 &&
    h.ehsize.val == rowSize (header .elf64) && 0 < h.phnum.val && h.phnum.val < 65535 &&
    h.phentsize.val == rowSize (program .elf64) &&
    h.phoff.val+h.phnum.val*rowSize (program .elf64) ≤ size

def runtimeHeader (source : Buffer) : Except String (ByteOrder × HeaderValues .elf64) := do
  let format ← (readFormat.run source).value
  require (format.cls == .elf64) "runtime roles require ELF64"
  let h ← ((readHeader ⟨.elf64,format.order⟩).run source).value
  require (headerProfile source.size h) "runtime header outside ordinary AArch64 EXEC/DYN profile"
  return (format.order,h)

def readPrograms (source : Buffer) (order : ByteOrder) (h : HeaderValues .elf64) :
    Except String (List Program) :=
  (List.range h.phnum.val).mapM fun i =>
    ((readProgram ⟨.elf64,order⟩ (h.phoff.val+i*rowSize (program .elf64))).run source).value

-- These equalities concern the actual header/PHT functions, not a byte-support
-- frame theorem: the shared header reader still reads the whole fixed header.
theorem header_section_independent (h : HeaderValues .elf64) (shoff shentsize shnum shstrndx) :
    headerProfile size {h with shoff := shoff,shentsize := shentsize,shnum := shnum,shstrndx := shstrndx} =
      headerProfile size h := rfl

theorem programs_section_independent (h : HeaderValues .elf64) (shoff shentsize shnum shstrndx) :
    readPrograms source order {h with shoff := shoff,shentsize := shentsize,shnum := shnum,shstrndx := shstrndx} =
      readPrograms source order h := rfl

structure Extent (source : Buffer) (programs : List Program) where
  address : Nat
  offset : Nat
  size : Nat
  noWrap : address+size ≤ 2^64
  mapping : mapped (segments programs) address size = .ok offset
  fits : offset+size ≤ source.size

def mapExtent (source : Buffer) (programs : List Program) (address size : Nat) :
    Except String (Extent source programs) := do
  if noWrap : address+size ≤ 2^64 then
    let offset ← MonadAttach.attach (mapped (segments programs) address size)
    if fits : offset.val+size ≤ source.size then
      return ⟨address,offset.val,size,noWrap,offset.property,fits⟩
    else throw "runtime role extends past file"
  else throw "runtime virtual range exceeds ELF64 address space"

def extentBytes (extent : Extent source programs) : ByteArray :=
  toByteArray ((⟨extent.offset,extent.fits⟩ : Field source.size extent.size).getBytes source.bytes)

theorem extentBytes_size (extent : Extent source programs) : (extentBytes extent).size = extent.size :=
  toByteArray_size _

-- Fuel counts complete entries in the mapped PT_DYNAMIC extent. No byte after
-- the first DT_NULL is decoded; a trailing fragment cannot supply a terminator.
def dynamicPrefix (source : Buffer) (order : ByteOrder) (offset : Nat) :
    Nat → Except String (List Dynamic)
  | 0 => .error "PT_DYNAMIC has no bounded DT_NULL"
  | fuel+1 => do
    let row ← ((Schema.readRow order (dynamic .elf64) offset).run source).value
    if row.1.val == 0 then return []
    else return row :: (← dynamicPrefix source order (offset+rowSize (dynamic .elf64)) fuel)

def readDynamic (source : Buffer) (order : ByteOrder) (programs : List Program) :
    Except String (List Dynamic) := do
  require (programs.all fun row => row.kind.val != 1 ||
    (row.fileSize.val ≤ row.memorySize.val && row.offset.val+row.fileSize.val ≤ source.size &&
      row.address.val+row.memorySize.val ≤ 2^64)) "invalid LOAD extent in runtime profile"
  let selected ← match programs.filter (fun row => row.kind.val == 2) with
    | [row] => pure row
    | _ => throw "runtime profile requires one PT_DYNAMIC"
  require (selected.fileSize.val ≤ selected.memorySize.val) "PT_DYNAMIC filesz exceeds memsz"
  let extent ← mapExtent source programs selected.address.val selected.fileSize.val
  require (extent.offset == selected.offset.val) "PT_DYNAMIC virtual/file extent disagreement"
  dynamicPrefix source order extent.offset (extent.size/rowSize (dynamic .elf64))

def selector (entries : List Dynamic) (wanted : Nat) : Except String (Option Nat) :=
  match entries.filter (fun row => row.1.val == wanted) with
  | [] => .ok none
  | [row] => .ok (some row.2.1.val)
  | _ => .error "ambiguous runtime dynamic selector"

inductive Role where | main | plt deriving Repr, DecidableEq

-- The phantom role is certified only by View.rolesObserved, not by Range alone.
structure Range (source : Buffer) (order : ByteOrder) (programs : List Program) (role : Role) where
  extent : Extent source programs
  rows : List (Row .rela)
  decoded : Table.decode order .rela (extentBytes extent) = some rows

def readRange (source : Buffer) (order : ByteOrder) (programs : List Program)
    (role : Role) (address size : Nat) : Except String (Range source order programs role) := do
  let extent ← mapExtent source programs address size
  match observed : Table.decode order .rela (extentBytes extent) with
  | none => throw "runtime RELA extent has a partial row"
  | some rows => pure ⟨extent,rows,observed⟩

theorem Range.complete (range : Range source order programs role) :
    range.extent.size = range.rows.length*width .rela := by
  have complete := Table.decode_complete range.decoded
  rwa [extentBytes_size] at complete

theorem Range.actual_bytes (range : Range source order programs role) :
    Table.encode order .rela range.rows = extentBytes range.extent :=
  Table.encode_decode range.decoded

def discover (source : Buffer) (order : ByteOrder) (programs : List Program) (entries : List Dynamic) :
    Except String (Option (Range source order programs .main) × Option (Range source order programs .plt)) := do
  let address ← selector entries 7
  let size ← selector entries 8
  let entry ← selector entries 9
  let main ← match address,size,entry with
    | none,none,none => pure none
    | some address,some size,some entry => do
      require (entry == width .rela) "DT_RELAENT outside ELF64 RELA profile"
      some <$> readRange source order programs .main address size
    | _,_,_ => throw "incomplete main RELA role"
  let pltAddress ← selector entries 23
  let pltSize ← selector entries 2
  let pltKind ← selector entries 20
  let plt ← match pltAddress,pltSize,pltKind with
    | none,none,none => pure none
    | some address,some size,some kind => do
      require (kind == 7) "JMPREL outside RELA runtime profile"
      some <$> readRange source order programs .plt address size
    | _,_,_ => throw "incomplete PLT relocation role"
  return (main,plt)

structure View (source : Buffer) where
  order : ByteOrder
  header : HeaderValues .elf64
  programs : List Program
  entries : List Dynamic
  main : Option (Range source order programs .main)
  plt : Option (Range source order programs .plt)
  headerObserved : runtimeHeader source = .ok (order,header)
  programsObserved : readPrograms source order header = .ok programs
  dynamicObserved : readDynamic source order programs = .ok entries
  rolesObserved : discover source order programs entries = .ok (main,plt)

def capture (source : Buffer) : Except String (View source) := do
  let h ← MonadAttach.attach (runtimeHeader source)
  let programs ← MonadAttach.attach (readPrograms source h.val.1 h.val.2)
  let entries ← MonadAttach.attach (readDynamic source h.val.1 programs.val)
  let roles ← MonadAttach.attach (discover source h.val.1 programs.val entries.val)
  return ⟨h.val.1,h.val.2,programs.val,entries.val,roles.val.1,roles.val.2,
    h.property,programs.property,entries.property,roles.property⟩

#print axioms capture
#print axioms Range.complete
#print axioms Range.actual_bytes
#print axioms header_section_independent
end ElfDenotation.TypedRelocations.RuntimeRoles
