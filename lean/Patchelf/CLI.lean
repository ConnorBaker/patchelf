/-
The Lean subcommand interface and its shared ELF operations.
`Patchelf.CLI.Flags` supplies upstream's cumulative option interface.
-/
module

public import Patchelf.Log
public import Patchelf.Elf.ShrinkPath
public import Patchelf.Elf.StackPlacement
public import Patchelf.Elf.FileTrailer
public import Patchelf.Elf.PoolGrowth
public import Patchelf.Elf.Validate
public import Patchelf.Elf.Adapter
public import Patchelf.Elf.Ops.OsAbi
public import Patchelf.Elf.Ops.Execstack
public import Patchelf.Elf.Ops.AddDebugTag
public import Patchelf.Elf.Ops.NoDefaultLib
public import Patchelf.Elf.Ops.AddNeeded
public import Patchelf.Elf.ClassPathSlot
public import Patchelf.Elf.PathProgramReads
public import Patchelf.Elf.ResolutionCache
public import Patchelf.Elf.NeededReplacement
public import Patchelf.Elf.Ops.Soname
public import Patchelf.Elf.Ops.RemoveRPath
public import Patchelf.Elf.Ops.RemoveNeeded
public import Patchelf.Elf.Ops.Interpreter
public import Patchelf.Elf.Ops.ClearSymbolVersion
public import Patchelf.Elf.Ops.RenameDynamicSymbols
public import Patchelf.Elf.GnuHashRebuild
public import Patchelf.Elf.RelocRemap
public import Cli.Basic
public import Cli.Extensions

@[expose] public section

namespace Patchelf.CLI

open Cli
open Patchelf.Elf (OsAbi DynEntry DynTag StringTable)
open Patchelf.Elf (ElfFile ParsedElf parse encode PathProgramRead pathProgramReads restorePathProgramReadsIn)
open Patchelf.Elf (ValidateFailure validateBytes)
open Patchelf.Elf.Layout (PhType)
-- Cli.ParseError clashes with Patchelf.Elf.ParseError; keep the latter
-- fully qualified.

/-! ## Shared types -/

/-- Options bundle consumed by per-subcommand handlers.  Each field
    corresponds to a flag; flags appear only on subcommands that
    consume the corresponding field (see `mutatingFlags` and
    `mutatingFlagsExt` below). -/
structure Options where
  /-- `--output PATH`: write target override.  `none` = in-place. -/
  outputPath : Option System.FilePath := none
  /-- `--no-validate` flips this to `false`; default skips the
      loader-coherence check before write (UNSAFE). -/
  validate   : Bool := true
  /-- `--force-rpath`: emit DT_RPATH instead of DT_RUNPATH. -/
  forceRpath : Bool := false
  /-- `--page-size N`: override the layout engine's PT_LOAD alignment.
      `none` falls back to auto-detection from existing PT_LOAD
      `p_align` values. -/
  pageSize   : Option Nat := none
  /-- `--debug`: enable stderr tracing via `Patchelf.Log`. -/
  debug      : Bool := false
  deriving Repr

/-- CLI error classes; `exitCode` matches the previous shell tests. -/
inductive CliError
  | badArgs (message : String)
  | parseFailed (err : Patchelf.Elf.ParseError)
  | opPreconditionFailed (message : String)
  | ioError (message : String)
  | validateFailed (msg : String)
  deriving Repr

def CliError.exitCode : CliError → UInt32
  | .badArgs _              => 1
  | .parseFailed _          => 2
  | .opPreconditionFailed _ => 3
  | .ioError _              => 4
  | .validateFailed _       => 5

def parseErrorMessage : Elf.ParseError → String
  | .badShstrndx .. => "section name string table index out of bounds"
  | .badShentsize .. => "section headers have wrong size"
  | .phdrsOutOfBounds => "program header table out of bounds"
  | .shdrsOutOfBounds => "section header table out of bounds"
  | .shstrtabNotNullTerminated => "section name string table is not zero terminated"
  | .strtabMalformed | .dynstrNotNullTerminated => "string table is not NUL-terminated"
  | .dynamicOffsetOutOfBounds => "dynamic string table index out of bounds"
  | .dynamicMissingNull => "DYNAMIC section has no DT_NULL terminator"
  | err => s!"parse failed: {repr err}"

def CliError.message : CliError → String
  | .badArgs m              => s!"bad arguments: {m}"
  | .parseFailed e          => parseErrorMessage e
  | .opPreconditionFailed m => s!"op precondition failed: {m}"
  | .ioError m              => s!"I/O error: {m}"
  | .validateFailed m       => s!"validate: {m}"

/-- Result of a subcommand: bytes to write back, text to print, or
    nothing (some print ops emit nothing when the queried tag is
    absent — match C++ patchelf print-soname). -/
inductive RunResult
  | bytes (bs : ByteArray)
  | cacheEdited (bs : ByteArray) (retain : Elf.ClassView.NoteFrame)
  | print (s : String)
  | silent

/-! ## Read-only ElfFile accessors -/

namespace Run

def dynStrings (e : ElfFile) (tag : DynTag) : Except String (List ByteArray) := do
  let some rows := e.dynamic | throw "cannot find section '.dynamic'"
  let some ds := e.dynstr | throw "cannot find section '.dynstr'"
  (rows.toList.filter (·.tag == tag)).mapM fun row => do
    let some name := ds.lookup row.value.toNat | throw "string table index out of bounds"
    return name

def lastDynString (e : ElfFile) (tag : DynTag) : Option ByteArray := do
  let rows ← e.dynamic
  let row ← rows.findRev? (·.tag == tag)
  (← e.dynstr).lookup row.value.toNat

def resolveDynstrName (e : ElfFile) (off : UInt64) : Option String :=
  match e.dynstr with
  | some ds => ds.lookup off.toNat |>.bind String.fromUTF8?
  | none => none

def neededLibs (e : ElfFile) : List String :=
  e.dynamic.map (·.toList.filterMap fun d =>
    if d.tag = DynTag.needed then resolveDynstrName e d.value else none)
    |>.getD []

def findDynstrByTag (e : ElfFile) (tag : DynTag) : Option String :=
  (lastDynString e tag).bind String.fromUTF8?

def rpathValue (e : ElfFile) : Option String :=
  findDynstrByTag e DynTag.runpath |>.orElse fun _ => findDynstrByTag e DynTag.rpath

def sonameValue (e : ElfFile) : Option String :=
  findDynstrByTag e DynTag.soname

def execstackState (e : ElfFile) : Option Bool :=
  e.phdrs.foldl (init := none) fun acc ph =>
    match acc with
    | some _ => acc
    | none   =>
      if ph.type = PhType.PT_GNU_STACK then
        some ((ph.flags &&& Patchelf.Elf.ExecstackFlags.PF_X) =
              Patchelf.Elf.ExecstackFlags.PF_X)
      else none

def readInterpPath (ib : ByteArray) : Option ByteArray :=
  StringTable.findNullFrom ib 0 0

def badPrecondition (opName detail : String) : CliError :=
  .opPreconditionFailed s!"{opName}: bad precondition ({detail})"

end Run

/-! ## Op dispatch helpers (shared across subcommands) -/

section
open Patchelf.Elf

/-- Observe a declared payload at the same displacement after its owning
    table is re-elected. A segment is selected by its ordinal within its type,
    and a section by its original byte name, type and ordinal within that group. -/
inductive SizeReader where
  | file (pos : Nat)
  | segment (kind : Layout.PhType) (ordinal relative : Nat)
  | sectionData (kind : Layout.ShType) (name : Option ByteArray) (ordinal relative : Nat)

def SizeReader.read (r : SizeReader) (e : ElfFile) (bs : ByteArray) : Option UInt8 := do
  match r with
  | .file pos => bs[pos]?
  | .segment kind ordinal relative =>
    let ph ← (e.phdrs.filter (·.type == kind))[ordinal]?
    guard (relative < ph.filesz.val)
    bs[ph.offset.val + relative]?
  | .sectionData kind name ordinal relative =>
    let sections := Decode.decodeShdrs bs e.header.shoff.val e.header.shnum.toNat
    let sh ← (sections.filter fun s => s.type == kind &&
      (e.shstrtab.bind (·.lookup s.name.toNat)) == name)[ordinal]?
    guard (relative < sh.size.val)
    bs[sh.offset.val + relative]?

def dynamicSizeReaders (input : ByteArray) (e : ElfFile) (i j : Nat) :
    List SizeReader := Id.run do
  let ph := e.header.phoff.val
  let sh := e.header.shoff.val
  let ps := ph + j * Layout.phdrSize + 32
  let ss := sh + i * Layout.shdrSize + 32
  let contains (start size pos : Nat) := start ≤ pos && pos < start + size
  let sections := Decode.decodeShdrs input sh e.header.shnum.toNat
  let mut reads := []
  for pos in List.range' ps 16 ++ List.range' ss 8 do
    if contains 0 Layout.ehdrSize pos ||
        (contains ph (e.phdrs.size * Layout.phdrSize) pos && !contains ps 16 pos) ||
        (contains sh (sections.size * Layout.shdrSize) pos && !contains ss 8 pos) then
      reads := .file pos :: reads
    for (p,k) in e.phdrs.zipIdx do
      if k != j && hasProgramPayload p && contains p.offset.val p.filesz.val pos &&
          !(p.type == Layout.PhType.PT_PHDR && p.offset.val == ph &&
            p.filesz.val == e.phdrs.size * Layout.phdrSize) then
        let n := (e.phdrs.extract 0 k).countP (·.type == p.type)
        reads := .segment p.type n (pos-p.offset.val) :: reads
    for (s,k) in sections.zipIdx do
      if k != i && s.type != Layout.ShType.SHT_NOBITS && s.type != Layout.ShType.SHT_NULL &&
          contains s.offset.val s.size.val pos then
        let name := e.shstrtab.bind (·.lookup s.name.toNat)
        let n := (sections.extract 0 k).countP fun t =>
          t.type == s.type && (e.shstrtab.bind (·.lookup t.name.toNat)) == name
        reads := .sectionData s.type name n (pos-s.offset.val) :: reads
  return reads

def retainsDynamicSizeBytes (src out : ByteArray) (before edited : ElfFile) : Bool := Id.run do
  let some i := before.dynamicIdx | return true
  let some old := before.sections[i]? | return true
  let some new := edited.sections[i]? | return true
  if new.encodedSize ≤ old.encodedSize then return true
  let reads := before.phdrs.zipIdx.toList.flatMap fun (p,j) =>
    if p.type == Layout.PhType.PT_DYNAMIC && p.offset == old.offset && p.vaddr == old.addr then
      dynamicSizeReaders src before i j else []
  if reads.isEmpty then return true
  let .ok parsed := parse out | return false
  return reads.all fun r => (r.read before src).any fun byte => r.read parsed.elf out == some byte

end

open Patchelf.Elf in
def pathNoteProgram (p : ProgramHeader) : Bool :=
  p.type == Layout.PhType.PT_NOTE || p.type.raw == 0x6474e553

open Patchelf.Elf in
/-- Make room for the extra program row at the original table. Sections sharing
    an eclipsed NOTE owner must retain their relative positions in the moved group. -/
def preparePathTable (pageSize? : Option Nat) (e edited : ElfFile) : Except String ElfFile := do
  let #[phdr] := e.phdrs.filter (·.type == Layout.PhType.PT_PHDR) | throw "missing original PHDR"
  if phdr.offset != e.header.phoff || phdr.filesz.val != e.phdrs.size*Layout.phdrSize ||
      phdr.memsz != phdr.filesz || phdr.paddr.val != phdr.vaddr.val then throw "separate PHDR"
  let start := phdr.offset.val
  let size := (e.phdrs.size+1)*Layout.phdrSize
  let stop := start+size
  let collides := fun (p n : Nat) => n != 0 && p < stop && start < p+n
  let noteOwners := e.phdrs.filter fun p =>
    pathNoteProgram p && collides p.offset.val p.filesz.val
  let owns := fun (p : ProgramHeader) (s : Section) => s.encodedSize != 0 &&
    p.offset.val ≤ s.offset.val && s.offset.val+s.encodedSize ≤ p.offset.val+p.filesz.val
  for (sec,i) in e.sections.zipIdx do
    let hits := collides sec.offset.val sec.encodedSize
    let movedByNotes := noteOwners.any (owns · sec)
    if hits || movedByNotes then
      if some i == e.interpIdx then
        let #[interp] := e.phdrs.filter (·.type == Layout.PhType.PT_INTERP)
          | throw "ambiguous interpreter"
        unless interp.offset == sec.offset && interp.vaddr == sec.addr &&
            interp.filesz.val == sec.encodedSize && interp.paddr.val == interp.vaddr.val do throw "unbound interpreter"
      else unless sec.type == Layout.ShType.SHT_NOTE && movedByNotes do
        throw "expanded table overlaps an unsupported section"
      for p in e.phdrs do
        if p.filesz.val != 0 && p.offset.val < sec.offset.val+sec.encodedSize &&
            sec.offset.val < p.offset.val+p.filesz.val && p.type != Layout.PhType.PT_LOAD then
          unless (some i == e.interpIdx && p.type == Layout.PhType.PT_INTERP) ||
              (pathNoteProgram p && owns p sec && p.paddr.val == p.vaddr.val &&
                p.vaddr.val + sec.offset.val == sec.addr.val + p.offset.val) do
            throw "additional program owner of a moved section"
  unless e.phdrs.any (fun p => p.type == Layout.PhType.PT_LOAD && p.flags &&& 4 != 0 &&
      p.offset.val ≤ start && stop ≤ p.offset.val+p.filesz.val &&
      p.vaddr.val + start == phdr.vaddr.val + p.offset.val &&
      phdr.vaddr.val + size ≤ p.vaddr.val + p.memsz.val) do
    throw "expanded source table lacks original readable backing"
  let growth := edited.sections.mapIdx fun i s =>
    e.dynstrIdx == some i || collides s.offset.val s.encodedSize || noteOwners.any (owns · s)
  let input := syncDtStrszInFile edited
  let grown := growEOFWith pageSize? input (some growth) true
  if grown.phdrs.size != e.phdrs.size+1 then throw "expected one extra LOAD"
  for (sec,i) in e.sections.zipIdx do
    unless growth[i]?.getD false do
      let some target := grown.sections[i]? | throw "missing retained section"
      unless target.offset == sec.offset && target.addr == sec.addr do
        throw "additional moved section"
  let table := retargetPtPhdr grown.phdrs start phdr.vaddr.val size
  let table ← table.mapM fun p => do
    if !pathNoteProgram p || !(e.sections.zipIdx.any fun (s,i) => owns p s && growth[i]?.getD false) then return p
    let some (_,i) := e.sections.zipIdx.find? (fun (s,_) => owns p s && s.offset == p.offset)
      | throw "missing NOTE start"
    let some first := grown.sections[i]? | throw "missing new NOTE"
    for (old,i) in e.sections.zipIdx do
      if owns p old then
        let some newSec := grown.sections[i]? | throw "missing NOTE section"
        if first.offset.val + (old.offset.val-p.offset.val) != newSec.offset.val ||
          first.addr.val + (old.offset.val-p.offset.val) != newSec.addr.val then throw "NOTE layout differs"
    return {p with offset := first.offset, vaddr := first.addr, paddr := ⟨first.addr.val⟩}
  let backed := {grown with header := {grown.header with phoff := e.header.phoff}, phdrs := table}
  let synced := syncDtAddrTagsInFile backed (placedAddress e backed)
  return RelocateSymbols.apply input synced

open Patchelf.Elf in
/-- OS-specific readers outside the registered GNU program interpretations. -/
def pathOpaqueProgram (p : ProgramHeader) : Bool :=
  0x60000000 ≤ p.type.raw.toNat && p.type.raw.toNat < 0x70000000 &&
  !pathNoteProgram p && p.type != Layout.PhType.PT_GNU_EH_FRAME &&
  p.type != Layout.PhType.PT_GNU_STACK && p.type != Layout.PhType.PT_GNU_RELRO

open Patchelf.Elf in
/-- Each enrolled declaration retains all of its fields and its own raw extent. -/
def pathOpaqueReads (src : ByteArray) (e : ElfFile) : Except String (Array (ByteArray × ByteArray)) := do
  let mut result := #[]
  for p in e.phdrs do
    if pathOpaqueProgram p then
      unless p.offset.val+p.filesz.val ≤ src.size do throw "unbacked held program view"
      result := result.push (p.write,src.extract p.offset.val (p.offset.val+p.filesz.val))
  return result

/-- This realization uses direct e_shnum encoding, not the extended-count escape. -/
def pathSectionCount (count : Nat) : Except String UInt16 :=
  if count < 0xff00 then .ok count.toUInt16
  else .error "section reservation requires extended numbering"

open Patchelf.Elf in
/-- Source-backed section reservation for an additional held reader of a
moved NOTE. Its old coordinates remain authoritative; the placeholder only
selects the existing grouped-note preparation, then the declaration is restored. -/
def reservePathTable (pageSize? : Option Nat) (src : ByteArray) (e edited : ElfFile) : Except String ElfFile := do
  let unknown := e.phdrs.zipIdx.filter fun (p,_) => pathOpaqueProgram p &&
    e.sections.any (fun sec => sec.type == Layout.ShType.SHT_NOTE &&
      sec.offset.val ≤ p.offset.val && p.offset.val+p.filesz.val ≤ sec.offset.val+sec.encodedSize)
  if unknown.isEmpty then throw "no source-bound held NOTE reader"
  let _ ← pathSectionCount (e.sections.size+unknown.size)
  for (p,_) in unknown do
    unless p.offset.val+p.filesz.val ≤ src.size && p.filesz == p.memsz &&
        p.paddr.val == p.vaddr.val do throw "unbacked held reservation"
  let placeholder := fun (p : ProgramHeader) =>
    if unknown.any (fun (q,_) => p == q) then {p with type := Layout.PhType.PT_NOTE} else p
  let target ← preparePathTable pageSize? {e with phdrs := e.phdrs.map placeholder}
    {edited with phdrs := edited.phdrs.map placeholder}
  let phdrs := target.phdrs.mapIdx fun i p =>
    ((unknown.find? (fun (_,j) => i == j)).map Prod.fst).getD p
  let clear := fun (lo len start count : Nat) => len == 0 || count == 0 || lo+len ≤ start || start+count ≤ lo
  for (p,_) in unknown do
    let lo := p.offset.val
    let len := p.filesz.val
    unless p.flags == 4 && clear lo len 0 Layout.ehdrSize &&
        clear lo len target.header.phoff.val (target.phdrs.size*Layout.phdrSize) &&
        clear lo len target.header.shoff.val ((target.sections.size+unknown.size)*Layout.shdrSize) do
      throw "held reservation overlaps metadata"
    unless target.sections.all (fun sec => clear lo len sec.offset.val sec.encodedSize) do
      throw "held reservation overlaps a placed section"
    unless target.phdrs.zipIdx.all (fun (q,j) =>
        q.type == Layout.PhType.PT_LOAD || unknown.any (fun (_,k) => j == k) ||
        clear lo len q.offset.val q.filesz.val) do
      throw "held reservation overlaps another program payload"
    unless e.phdrs.any (fun q => q.type == Layout.PhType.PT_LOAD &&
        q.offset.val ≤ lo && lo+len ≤ q.offset.val+q.filesz.val &&
        q.vaddr.val+lo == p.vaddr.val+q.offset.val && target.phdrs.contains q) do
      throw "held reservation lost its original LOAD"
  let sections := unknown.foldl (fun ss (p,_) => ss.push {
    name := 0, flags := 2, addr := p.vaddr, offset := p.offset, link := 0, info := 0,
    addralign := ⟨1⟩, entsize := ⟨0⟩, content := .raw Layout.ShType.SHT_PROGBITS (by decide)
      (src.extract p.offset.val (p.offset.val+p.filesz.val))}) target.sections
  let count ← pathSectionCount sections.size
  let result := {target with phdrs,sections,header := {target.header with shnum := count}}
  unless decide result.spliceRegionsDisjoint && decide result.dynStrszCoherent do
    throw "incompatible source reservation geometry"
  return result

open Patchelf.Elf in
/-- Re-open and compare every ordered file-backed interpreter, NOTE and EH frame
    program view, including padding and the original program flags. -/
def pathProgramPayloads (src : ByteArray) (e : ElfFile) :
    Except String (Array (UInt32 × UInt32 × ByteArray)) := do
  let mut values := #[]
  for p in e.phdrs do
    if pathNoteProgram p || p.type == Layout.PhType.PT_INTERP ||
        p.type == Layout.PhType.PT_GNU_EH_FRAME then
      let stop := p.offset.val + p.filesz.val
      if stop > src.size then throw "unbacked program payload"
      values := values.push (p.type.raw,p.flags,src.extract p.offset.val stop)
  return values

open Patchelf.Elf in
/-- A source section-backed opaque reader needs its own retained file/VA carrier.
This is a sufficient strip-compatibility policy, not an ELF validity rule. -/
def pathOpaqueCarrier (sec : Section) (p : ProgramHeader) : Bool :=
  sec.type != Layout.ShType.SHT_NULL && sec.type != Layout.ShType.SHT_NOBITS &&
  sec.flags &&& 2 != 0 && sec.offset.val ≤ p.offset.val &&
  p.offset.val+p.filesz.val ≤ sec.offset.val+sec.encodedSize &&
  sec.addr.val+p.offset.val == p.vaddr.val+sec.offset.val

open Patchelf.Elf in
/-- Conservative source-table placement: retain the declared table address,
permissions and alignment, enlarging only its two extents inside an unchanged LOAD. -/
def pathOriginalTable (before after : ElfFile) : Bool := Id.run do
  -- Stationary tables need no PT_PHDR declaration.  Retain every program row,
  -- and require one readable backing with no competing LOAD page through 64KiB.
  let size := before.phdrs.size*Layout.phdrSize
  if after.header.phoff == before.header.phoff && after.phdrs == before.phdrs &&
      before.phdrs.any (fun q => q.type == Layout.PhType.PT_LOAD && q.flags &&& 4 != 0 &&
        q.offset.val ≤ before.header.phoff.val &&
        before.header.phoff.val+size ≤ q.offset.val+q.filesz.val &&
        before.header.phoff.val+size ≤ q.offset.val+q.memsz.val &&
        before.phdrs.all (fun r => r == q || r.type != Layout.PhType.PT_LOAD ||
          (r.vaddr.val+max r.filesz.val r.memsz.val+65535)/65536*65536 ≤
            q.vaddr.val+(before.header.phoff.val-q.offset.val) ||
          q.vaddr.val+(before.header.phoff.val-q.offset.val)+size ≤
            r.vaddr.val/65536*65536)) then return true
  let #[old] := before.phdrs.filter (·.type == Layout.PhType.PT_PHDR) | return false
  let n := after.phdrs.size*Layout.phdrSize
  let oldSize := before.phdrs.size*Layout.phdrSize
  if old.offset != before.header.phoff || old.filesz.val != oldSize || old.memsz.val != oldSize then return false
  let expected := {old with filesz := ⟨n⟩,memsz := ⟨n⟩}
  return after.header.phoff == before.header.phoff &&
    after.phdrs.filter (·.type == Layout.PhType.PT_PHDR) == #[expected] &&
    before.phdrs.any (fun q => q.type == Layout.PhType.PT_LOAD && after.phdrs.contains q &&
      q.offset.val ≤ old.offset.val && old.offset.val+n ≤ q.offset.val+q.filesz.val &&
      q.vaddr.val ≤ old.vaddr.val && old.vaddr.val+n ≤ q.vaddr.val+q.memsz.val &&
      q.vaddr.val+old.offset.val == old.vaddr.val+q.offset.val)

open Patchelf.Elf in
/-- Choose a restored placement retaining original application intervals and enrolled
program reads; unsupported NOTE-backed opaque carriers decline before publication. -/
def encodePathEditWith (opts : Options) (input : ByteArray) (before edited : ElfFile)
    (source : Option ByteArray := none) : Except String ByteArray := do
  let ordinary := encodeEditWith opts.pageSize before edited source
  let parts := FileTrailer.split input before
  let holes := parts.holes.filter (FileTrailer.hasData input)
  let carriers := before.phdrs.filter fun p => pathOpaqueProgram p &&
    before.sections.any (pathOpaqueCarrier · p)
  if holes.isEmpty && carriers.isEmpty then return ordinary
  let payloads ← match pathProgramPayloads input before with
    | .ok views => pure views
    | .error err => if carriers.isEmpty then return ordinary else throw err
  let held ← pathOpaqueReads input before
  let keeps := fun (out : ByteArray) =>
    (FileTrailer.restore input before parts out).toOption.any fun retained =>
      (holes.all fun r => r.stop ≤ retained.size &&
        input.extract r.start r.stop == retained.extract r.start r.stop) &&
      (parse retained).toOption.any fun parsed =>
        (pathProgramPayloads retained parsed.elf).toOption == some payloads &&
        (pathOpaqueReads retained parsed.elf).toOption == some held &&
        (carriers.isEmpty || pathOriginalTable before parsed.elf) &&
        carriers.all (fun p => parsed.elf.sections.any (pathOpaqueCarrier · p))
  if keeps ordinary then return ordinary
  if let .ok table := preparePathTable opts.pageSize before edited then
    let out := encodeBody table
    if keeps out then return out
  if let .ok table := reservePathTable opts.pageSize input before edited then
    let out := encodeBody table
    if keeps out then return out
  let alternative := encodeWithTable opts.pageSize edited
    (some (edited.sections.mapIdx fun i _ => some i == before.dynstrIdx))
    (fun target => syncDtAddrTagsInFile target (placedAddress before target))
  if keeps alternative then return alternative
  unless carriers.isEmpty do throw "no path placement retains the source opaque section carrier"
  return ordinary

/-- Wrap a typed-op that requires `e.dynamic.isSome`.  Routes
    bytes → typed → op → bytes → `encodeWith opts.pageSize`.

    `opts.pageSize` (from `--page-size`) is forwarded to the layout
    engine; `none` lets it auto-detect from the binary. -/
def runDynChoice (opts : Options) (opName : String) (e : Patchelf.Elf.ElfFile)
    (f : (v : Patchelf.Elf.ValidElfFile) → v.dynamic.isSome → ByteArray ⊕ Patchelf.Elf.ValidElfFile)
    (source : Option ByteArray := none)
    (encode? : Option (Patchelf.Elf.ElfFile → Patchelf.Elf.ElfFile → Except String ByteArray) := none) :
    Except CliError RunResult :=
  match Patchelf.Elf.Adapter.ofElfFile e with
  | .error err =>
      throw (Run.badPrecondition opName s!"adapter failed: {repr err}")
  | .ok v =>
      match h : v.dynamic with
      | none => throw (Run.badPrecondition opName "no dynamic section")
      | some _ =>
          let hSome : v.dynamic.isSome := by rw [h]; rfl
          match f v hSome with
          | .inl bytes => .ok (.bytes bytes)
          | .inr v' => do
            let e' := Patchelf.Elf.Adapter.toElfFile e v'
            let bytes ← (encode?.elim (pure (Patchelf.Elf.encodeEditWith opts.pageSize e e' source))
              (fun encode => encode e e')).mapError (Run.badPrecondition opName)
            if source.any (fun input => !retainsDynamicSizeBytes input bytes e e') then
              .error (Run.badPrecondition opName "dynamic table growth conflicts with a retained header byte")
            else .ok (.bytes bytes)

def runDynOp (opts : Options) (opName : String) (e : Patchelf.Elf.ElfFile)
    (f : (v : Patchelf.Elf.ValidElfFile) → v.dynamic.isSome → Patchelf.Elf.ValidElfFile)
    (source : Option ByteArray := none) : Except CliError RunResult :=
  runDynChoice opts opName e (fun v h => .inr (f v h)) source

/-- No-precondition wrapper.  See `runDynOp` for the page-size note. -/
def runOpNoPre (opts : Options) (e : Patchelf.Elf.ElfFile)
    (f : Patchelf.Elf.ValidElfFile → Patchelf.Elf.ValidElfFile) :
    Except CliError RunResult :=
  match Patchelf.Elf.Adapter.ofElfFile e with
  | .error err =>
      throw (Run.badPrecondition "op" s!"adapter failed: {repr err}")
  | .ok tv =>
      let tv' := f tv
      let e' := Patchelf.Elf.Adapter.toElfFile e tv'
      .ok (.bytes (Patchelf.Elf.encodeEditWith opts.pageSize e e'))

/-! ## Cli plumbing: extract Options + file from a Parsed -/

/-- Read the per-subcommand flags from a `Cli.Parsed` and bundle as
    `Options`.  Each flag is read with `hasFlag`, which returns
    `false` if the flag wasn't declared on this subcommand — so
    handlers for read-only subcommands that don't declare
    `--output`/`--no-validate` simply see the defaults.

    `--page-size 0` is rejected: page sizes must be positive. -/
def optionsOf (p : Parsed) : Except CliError Options := do
  let mut opts : Options := {}
  if p.hasFlag "output" then
    opts := { opts with outputPath := some (p.flag! "output" |>.as! String) }
  if p.hasFlag "no-validate" then
    opts := { opts with validate := false }
  if p.hasFlag "force-rpath" then
    opts := { opts with forceRpath := true }
  if p.hasFlag "page-size" then
    let n : Nat := p.flag! "page-size" |>.as! Nat
    if n = 0 then throw (.badArgs "--page-size requires a positive integer")
    opts := { opts with pageSize := some n }
  if p.hasFlag "debug" then
    opts := { opts with debug := true }
  return opts

/-- Read the positional `file` argument. -/
def fileOf (p : Parsed) : System.FilePath :=
  System.FilePath.mk (p.positionalArg! "file" |>.as! String)

/-! ## OS-ABI parsing -/

def parseOsAbi (s : String) : Except CliError OsAbi :=
  match s with
  | "System V" | "SysV" | "sysv" => .ok .systemV
  | "Linux"    | "linux"          => .ok .linux
  | "FreeBSD"  | "freebsd"        => .ok .freebsd
  | _ =>
    match s.toNat? with
    | some n => if n < 256 then .ok (OsAbi.ofByte n.toUInt8)
                else .error (.badArgs s!"OS/ABI byte out of range: {s}")
    | none => .error (.badArgs s!"unknown OS/ABI: {s}")

/-! ## Subcommand handlers

    Each handler reads its file, dispatches the op, and emits stdout
    or writes back per the `RunResult`.  Validation runs at the IO
    boundary in `runResultToIO` so every mutating handler has the
    same write semantics.
-/

/-- Write `out` to `target`, validating first unless `--no-validate`. -/
def writeWithValidation (opts : Options) (target : System.FilePath)
    (out : ByteArray) : IO UInt32 := do
  if opts.validate then
    Patchelf.Log.debug s!"validating {out.size} bytes"
    match validateBytes out with
    | .error f =>
        IO.eprintln s!"validate: {target}: {f.message}"
        IO.eprintln "(use --no-validate to bypass; output may not load at runtime)"
        return 5
    | .ok () => Patchelf.Log.debug "validate: PASS"
  else
    Patchelf.Log.debug "validate: SKIPPED (--no-validate)"
  Patchelf.Log.debug s!"writing {out.size} bytes to {target}"
  let wrOpt ← (IO.FS.writeBinFile target out : IO Unit).toBaseIO
  match wrOpt with
  | .ok _    => return 0
  | .error e => IO.eprintln s!"I/O error writing {target}: {e}"; return 4

/-- Render a `RunResult` to IO.

    `bytes`  — write to `--output` if set, else back to `file` (skip
               write when no mutation occurred).
    `print`  — emit on stdout.  Read-only subcommands return this.
    `silent` — emit nothing.  For prints whose tag is absent (e.g.
               `print-soname` on a binary without DT_SONAME). -/
def runResultToIO (opts : Options) (file : System.FilePath)
    (origBytes : ByteArray) (r : RunResult) :
    IO UInt32 := do
  if let .cacheEdited out expected := r then
    if let .error why := expected.check out then
      IO.eprintln why
      return 5
  match r with
  | .print s   => IO.println s; return 0
  | .silent    => return 0
  | .bytes out | .cacheEdited out _ =>
    let target := opts.outputPath.getD file
    let shouldWrite := opts.outputPath.isSome ∨ out.data ≠ origBytes.data
    if !shouldWrite then return 0
    writeWithValidation opts target out

/-- The native command reader has already decoded its section headers. -/
def commandSectionNames (e : ElfFile) : Except String Unit :=
  Elf.ClassView.checkNameOffsets e.sections e.header.shstrndx.toNat (·.shdrSize) (·.name.toNat)

/-- Read a file, parse it, run a dispatcher, route through
    `runResultToIO`.  The dispatcher is `IO`-valued so handlers can
    do additional IO (read a rename-map file, probe the filesystem
    for `shrink-rpath`, etc.) before emitting a `RunResult`.

    Emits debug traces on stderr when `--debug` is enabled. -/
def runWithBytes (p : Parsed)
    (dispatch : Options → ByteArray → ParsedElf → IO (Except CliError RunResult)) :
    IO UInt32 := do
  match optionsOf p with
  | .error ce => IO.eprintln ce.message; return ce.exitCode
  | .ok opts =>
    Patchelf.Log.setEnabled opts.debug
    Patchelf.Log.debug s!"opts = {repr opts}"
    let file := fileOf p
    Patchelf.Log.debug s!"reading {file}"
    let bsOpt ← (IO.FS.readBinFile file : IO ByteArray).toBaseIO
    match bsOpt with
    | .error e =>
        IO.eprintln s!"I/O error reading {file}: {e}"; return 4
    | .ok bs =>
      Patchelf.Log.debug s!"read {bs.size} bytes; parsing"
      match parse bs with
      | .error err =>
          IO.eprintln (parseErrorMessage err); return 2
      | .ok pe =>
        if let .error why := commandSectionNames pe.elf then IO.eprintln why; return 2
        Patchelf.Log.debug s!"parsed: phnum={pe.elf.header.phnum} \
          shnum={pe.elf.header.shnum} \
          dynstr={pe.elf.dynstr.map (·.bytes.size) |>.getD 0}B"
        let parts := Elf.FileTrailer.split bs pe.elf
        match (← dispatch opts parts.body pe) with
        | .error ce =>
            IO.eprintln ce.message; return ce.exitCode
        | .ok r =>
          (match r with
           | .print _ => Patchelf.Log.debug "result: print"
           | .silent  => Patchelf.Log.debug "result: silent"
           | .bytes b | .cacheEdited b _ => Patchelf.Log.debug s!"result: bytes ({b.size} bytes)")
          match r with
          | .bytes encoded | .cacheEdited encoded _ =>
            match Elf.FileTrailer.restore bs pe.elf parts encoded with
            | .ok out => runResultToIO opts file bs <| match r with
                | .cacheEdited _ expected => .cacheEdited out expected
                | _ => .bytes out
            | .error err => IO.eprintln err; return 5
          | _ => runResultToIO opts file bs r

/-- The original external observations travel with the current interpreted
    bytes, including across a cache edit that renumbers program records. -/
structure ProgramEditSource where
  bytes : ByteArray
  parsed : ParsedElf
  poolReads : Array PathProgramRead
  /-- Every PT_INTERP selected by setInterpreter must still designate this
      C string. Its location and its padding may change. -/
  interpreter : Option (ByteArray × Nat) := none

def ProgramEditSource.ofInput (bytes : ByteArray) (parsed : ParsedElf) : ProgramEditSource :=
  ⟨bytes, parsed, pathProgramReads bytes parsed.elf, none⟩

def poolView (e : ElfFile) : Option (Nat × Nat × ByteArray) := do
  let pool ← e.dynstrIdx.bind (e.sections[·]?)
  let .strtab ds := pool.content | none
  return (pool.offset.val, pool.addr.val, ds.bytes)

/-- Interpret actual writer output. A required cache index map is produced by
    the writer itself. Unchanged files need no additional placement resources. -/
def ProgramEditSource.step (src : ProgramEditSource) (out : ByteArray) (pathEdit := false)
    (nextIndex : Option (Nat → Except String Nat) := none) (setInterp : Option ByteArray := none) :
    Except CliError ProgramEditSource := do
  if out == src.bytes && setInterp.isNone then return src
  let sourceReads := if let some path := setInterp then
    (src.poolReads.filter (fun read => match read.role with | .interpreter _ => false | _ => true)) ++
      (Patchelf.Elf.interpreterProgramReads src.bytes src.parsed.elf path).filter
        (fun r => !src.poolReads.any (·.index == r.index))
    else src.poolReads
  let reads ← match nextIndex with
    | none => pure sourceReads
    | some index => sourceReads.mapM fun read => do
      return {read with index := ← (index read.index).mapError .opPreconditionFailed}
  let target ← (parse out).mapError .parseFailed
  let requireUsable := pathEdit || poolView src.parsed.elf != poolView target.elf
  let storage := if setInterp.isSome && src.poolReads.isEmpty then ".interp"
    else if setInterp.isSome || src.interpreter.isSome then ".interp or .dynstr" else ".dynstr"
  let bytes ← (restorePathProgramReadsIn reads target.elf out requireUsable storage).mapError .opPreconditionFailed
  if pathEdit then
    (Patchelf.Elf.ClassView.retainRuntimeRelocations src.bytes bytes).mapError .opPreconditionFailed
  let parsed ← if bytes == out then pure target else (parse bytes).mapError .parseFailed
  let interpreter : Option (ByteArray × Nat) := match setInterp with
    | some path => some (Patchelf.Elf.InterpSection.visible path, src.parsed.elf.phdrs.countP fun (p : Patchelf.Elf.ProgramHeader) => p.type == PhType.PT_INTERP)
    | none => src.interpreter
  if let some (expected, count) := interpreter then
    let actual := parsed.elf.phdrs.filter fun (p : Patchelf.Elf.ProgramHeader) => p.type == PhType.PT_INTERP
    unless actual.size == count && parsed.elf.interp.bind Run.readInterpPath == some expected do
      throw (CliError.opPreconditionFailed "interpreter section or program occurrences changed")
    for ph in actual do
      unless Patchelf.Elf.programInterpreterDesignates bytes ph expected do
        throw (CliError.opPreconditionFailed "PT_INTERP does not designate the requested interpreter path")
  return ⟨bytes, parsed, reads, interpreter⟩

def ProgramEditSource.finish (src : ProgramEditSource) (result : RunResult) (pathEdit := false) :
    Except CliError RunResult := do
  match result with
  | .bytes out => return .bytes (← src.step out pathEdit).bytes
  | result => return result

def runWith (p : Parsed) (dispatch : Options → ParsedElf → IO (Except CliError RunResult)) :
    IO UInt32 := runWithBytes p fun opts input pe => do
  match ← dispatch opts pe with
  | .ok (.bytes out) => return do return .bytes (← (ProgramEditSource.ofInput input pe).step out).bytes
  | result => return result

/-! ## Per-op handlers

    Each handler dispatches to the typed-algebra ops via `runDynOp` /
    `runOpNoPre` (returning `Except CliError RunResult`), then `pure`-
    lifts into the `IO` shape `runWith` expects.  Handlers that need
    intra-handler IO (file reads, FS probes) use the `do` form.

    The `printHandler` / `dynHandler` / `noPreHandler` combinators
    absorb the boilerplate `runWith p fun … => pure <| …` shell. -/

/-- A read-only handler emitting a `RunResult` from the parsed ELF. -/
def printHandler (mk : ParsedElf → RunResult) (p : Parsed) : IO UInt32 :=
  runWith p fun _ pe => pure (.ok (mk pe))

/-- Mutating handler dispatching through `runDynOp` (op requires
    `e.dynamic.isSome`).  `opName` is used in error messages. -/
def dynHandler (opName : String)
    (op : Parsed → Options → (tv : Patchelf.Elf.ValidElfFile)
            → tv.dynamic.isSome → Patchelf.Elf.ValidElfFile)
    (p : Parsed) : IO UInt32 :=
  runWith p fun opts pe => pure <| runDynOp opts opName pe.elf (op p opts)

/-- Mutating handler dispatching through `runOpNoPre` (header-only ops). -/
def noPreHandler
    (op : Parsed → Options → Patchelf.Elf.ValidElfFile → Patchelf.Elf.ValidElfFile)
    (p : Parsed) : IO UInt32 :=
  runWith p fun opts pe => pure <| runOpNoPre opts pe.elf (op p opts)

/-! ### Read-only handlers -/

def runPrintOsAbi : Parsed → IO UInt32 :=
  printHandler fun pe => .print pe.elf.header.ident.osAbi.display

def runPrintRpath : Parsed → IO UInt32 :=
  printHandler fun pe => .print (Run.rpathValue pe.elf |>.getD "")

def runPrintNeeded : Parsed → IO UInt32 :=
  printHandler fun pe => .print (String.intercalate "\n" (Run.neededLibs pe.elf))

def runPrintSoname : Parsed → IO UInt32 :=
  printHandler fun pe =>
    match Run.sonameValue pe.elf with
    | none   => .silent
    | some s => .print s

def runPrintExecstack : Parsed → IO UInt32 :=
  printHandler fun pe =>
    let c : Char :=
      match Run.execstackState pe.elf with
      | some true  => 'X'
      | some false => '-'
      | none       => '?'
    .print s!"execstack: {c}"

def runPrintInterpreter : Parsed → IO UInt32 :=
  printHandler fun pe =>
    .print <| match pe.elf.interp.bind Run.readInterpPath with
              | none    => "(no interpreter)"
              | some bs => (String.fromUTF8? bs).getD "(interpreter: invalid UTF-8)"

/-! ### Mutating handlers -/

def runSetOsAbi (p : Parsed) : IO UInt32 :=
  runWith p fun opts pe => pure do
    let abi ← parseOsAbi (p.positionalArg! "abi" |>.as! String)
    runOpNoPre opts pe.elf (fun tv => Patchelf.Elf.setOsAbi tv abi)

def runStack (enable : Bool) (p : Parsed) : IO UInt32 :=
  runWithBytes p fun opts input _ => pure do
    let v ← (Patchelf.Elf.ClassView.view input).mapError (Run.badPrecondition "GNU_STACK")
    return .bytes (← (v.placeStack input enable opts.pageSize).mapError (Run.badPrecondition "GNU_STACK"))

def runSetExecstack := runStack true

def runClearExecstack := runStack false

/-- Qualify the additional cleanup on this input and corroborate the realized
    target before accepting it. A malformed or changed definition family uses
    the existing allocation/sharing behavior. -/
def withVersionPath (input : ByteArray) (e : ElfFile)
    (realize : Option (Elf.ClassView.SourceDefinitions input) → Except CliError RunResult) : Except CliError RunResult := do
  if e.sections.any (·.type == Elf.Layout.ShType.SHT_GNU_VERDEF) then
    match h : Elf.ClassView.readVersionDefinitions input with
    | .error _ => pure ()
    | .ok source =>
      if let .ok (.bytes out) := realize (some ⟨source,h⟩) then
        if let .ok target := Elf.ClassView.readVersionDefinitions out then
          if source.retained target then return .bytes out
  realize none

/-- The typed writer uses one elected pool. Corroborate its linked owner,
and its runtime owner when present, before changing any reference into it. -/
def requirePathPool (input : ByteArray) (e : ElfFile) : Except CliError Unit := do
  let linked := (e.dynamicIdx.bind (e.sections[·]?)).any (fun dyn => e.dynstrIdx == some dyn.link.toNat)
  if linked && e.phdrs.all (fun p => p.type != .PT_DYNAMIC ||
      Patchelf.Elf.programReadRole input e p == .dynamic) then return ()
  -- Diagnose the complete records available in a file-backed PT_DYNAMIC.
  -- Its section may have a later terminator outside this program extent.
  if e.phdrs.any (fun p => p.type == .PT_DYNAMIC && p.offset.val + p.filesz.val ≤ input.size &&
      !((Patchelf.Elf.Decode.decodeDynamic input p.offset.val (p.filesz.val / Patchelf.Elf.Layout.dynEntrySize)).back?.any
        (·.tag == .null))) then
    throw (Run.badPrecondition "replace path" "unterminated runtime DYNAMIC")
  unless linked do throw (Run.badPrecondition "replace path" "linked string-pool ownership differs")
  throw (Run.badPrecondition "replace path" "runtime and section string-pool ownership differ")

/-- These dynamic row values express loader policy directly. Markers retain
    their full wire values too, so a consumer of the raw declarations sees
    the same ordered occurrences. No value in this family indexes a string. -/
def dynamicPolicyRow (tag : Nat) : Bool :=
  [16,22,24,30,0x6ffffffb].contains tag

/-- A pathless DSO can start with a zero-byte pool in either declaration. On
    this profile the only dynamic symbol is STN_UNDEF, no hash bucket can reach
    another symbol, and no other linked or runtime row can acquire a spelling. -/
def firstPathMeaning (bs : ByteArray) (requested : Option (Nat × ByteArray)) :
    Except String (Bool × Array (Nat × Nat)) := do
  let v ← Elf.ClassView.view bs
  let f := v.format
  let need := Elf.ClassView.need
  need (v.objType == 3 && f.wide && !f.msb && f.read bs 18 2 == 183) "unsupported first path architecture"
  let dyn ← v.section bs ".dynamic"
  let pool ← v.section bs ".dynstr"
  let sym ← v.section bs ".dynsym"
  need (dyn.kind == 6 && pool.kind == 3 && pool.file.within bs.size && sym.kind == 11 &&
    v.sections[dyn.link]? == some pool && dyn.link == sym.link && v.names != dyn.link &&
    v.sections.all (fun s => s.link != dyn.link || s == dyn || s == sym)) "unbound first path section"
  let checkedPool := fun (bytes : ByteArray) => match requested with
    | none => bytes.isEmpty || bytes == ⟨#[0]⟩
    | some _ => decide ((Elf.StringTable.mk bytes).AbiWellFormed)
  let rows ← f.rows bs dyn.file
  let refs ← v.dynamicStrings bs
  need (refs == requested.toList.toArray && checkedPool (pool.file.bytes bs)) "unexpected linked path"
  let policy := rows.filter fun row =>
    !([4,5,6,10,11,0x6ffffef5].contains row.1 || requested.any (fun req => row.1 == req.1))
  need (policy.all (fun row => dynamicPolicyRow row.1)) "possible first path consumer"
  let coord := fun tag => Elf.ClassView.dynamicValue rows tag "first path coordinate" "missing first path coordinate"
  need ((← coord 5) == pool.addr && (← coord 6) == sym.addr && (← coord 11) == f.symbol.size &&
    sym.file.len == f.symbol.size && sym.file.within bs.size && (sym.file.bytes bs).data.all (· == 0))
    "unsupported first path symbol table"
  let hashes := rows.filter fun row => row.1 == 4 || row.1 == 0x6ffffef5
  need (!hashes.isEmpty) "missing first path lookup table"
  let program := fun i => f.field bs f.program (v.phBase i)
  let worlds ← Elf.ClassView.checkedPages v program
  -- Every supported main/DSO table now has this file origin. Absence is a
  -- source observation too. A present table must pass the full runtime reader.
  let runtime := v.segments.any (·.kind == 2)
  if !runtime then return (false,policy)
  for layers in worlds do
    let (_,mapped) ← v.mappedDynamic bs layers v.pht.pos
    need (mapped == rows) "first path DYNAMIC views differ"
    let (_,bytes) ← v.mappedPool bs layers mapped
    need (checkedPool bytes && (← Elf.ClassView.refStrings bytes mapped) == refs) "unexpected runtime path"
    need (Elf.ClassView.pageOrigin layers ⟨sym.addr,sym.file.len⟩ == some sym.file.pos)
      "first path symbol mapping differs"
    for (tag,hash) in hashes do
      need ((← coord tag) == hash) "ambiguous first path lookup table"
      let read : Nat → Except String ByteArray := fun n => do return (← v.runtimeOrigin (some layers) bs hash n).bytes bs
      let header ← read (if tag == 4 then 8 else 16)
      need (tag == 4 || decide (f.read header 8 4).isPowerOfTwo) "invalid GNU hash bloom count"
      Elf.ClassView.emptySymbolHash f tag (fun i => f.read header i 4) read
  return (true,policy)

/-- Select an original licensed byte assignment when every path role already has
the requested mode. The typed realization also handles insertion, growth and mode changes. -/
def realizePathSlot (input : ByteArray) (tv : Patchelf.Elf.ValidElfFile) (force : Bool)
    (path : ByteArray) (slot : Option ((Nat × Nat) × Option (Patchelf.Elf.ClassView.MappedPathSet.VersionSlot input))) :
    ByteArray ⊕ Patchelf.Elf.ValidElfFile :=
  match slot.bind Prod.snd with
  | some p =>
    if path.size ≤ p.stop && p.tags == [if force then 15 else 29] then
      .inl (Patchelf.Elf.StoredNeeded.emit input [(p.span,p.bytes)])
    else .inr (Patchelf.Elf.replacePathAt tv force path (slot.map Prod.fst))
  | none => .inr (Patchelf.Elf.replacePathAt tv force path (slot.map Prod.fst))

def replacePathRowsBytes (opts : Options) (input : ByteArray) (e : ElfFile) (path : ByteArray) :
    Except CliError RunResult := do
  let first := e.dynstr.any (·.bytes.isEmpty) ||
    (e.dynamic.getD #[]).any (fun row => row.tag == .strsz && row.value == 0)
  let retained ← if first then some <$> (firstPathMeaning input none).mapError .opPreconditionFailed
    else do requirePathPool input e; pure none
  let paths := (e.dynamic.getD #[]).filter (·.isRpathish)
  let already := paths.size == 1 && paths[0]?.any fun row =>
    row.tag == (if opts.forceRpath then .rpath else .runpath) &&
      (e.dynstr.bind (·.lookup row.value.toNat)) == some path
  if already then return .bytes input
  let result ← withVersionPath input e fun definitions =>
    runDynChoice (source := some input) (encode? := some (fun before edited => encodePathEditWith opts input before edited (some input))) opts "setRpath" e fun tv _ =>
      let slot := paths[0]?.bind fun row =>
        if paths.size == 1 then Patchelf.Elf.exclusiveSlotAt? input e tv row definitions (some path) else none
      realizePathSlot input tv opts.forceRpath path slot
  if let some source := retained then
    let .bytes out := result | throw (.opPreconditionFailed "missing first path output")
    let target ← (firstPathMeaning out (some (if opts.forceRpath then 15 else 29,path))).mapError .opPreconditionFailed
    unless source == target do throw (.opPreconditionFailed "first path changed runtime presence or retained dynamic policy")
  return result

def replacePathRows (opts : Options) (input : ByteArray) (e : ElfFile) (path : String) :
    Except CliError RunResult :=
  replacePathRowsBytes opts input e path.toUTF8

/-- Apply the ordinary path interpretation to the cache-free image, using the
    same retained loader observations that will be checked after later edits. -/
def cacheFreePath? (opts : Options) (input path : ByteArray) (keepOld : Bool)
    (expected : Elf.ClassView.NoteFrame) : Option ByteArray := do
  let out ← (Elf.ClassView.setClassPath input path opts.forceRpath none
    (opts.pageSize.getD 4096) keepOld).toOption
  guard ((validateBytes out).isOk && (expected.check out).isOk)
  return out

def legacyReplaceCleanPath (opts : Options) (input : ByteArray) (e : ElfFile) (path : ByteArray)
    (frame : Option Elf.ClassView.NoteFrame) : Except CliError RunResult := do
  if let some expected := frame then
    if let some out := cacheFreePath? opts input path false expected then return .bytes out
  replacePathRowsBytes opts input e path

def ProgramEditSource.dropCache (src : ProgramEditSource) :
    Except CliError (ProgramEditSource × Option Elf.ClassView.NoteFrame) := do
  let (out,indices,frame) ← (Patchelf.Elf.ResolutionCache.prepareEdit src.bytes src.parsed.elf).mapError
    .opPreconditionFailed
  let cleaned ← src.step out false (some indices)
  if cleaned.bytes != out then
    let retained ← match frame with
      | some existing => pure existing
      | none => Elf.ClassView.NoteFrame.common <$> (Elf.ClassView.retainedNotes out).mapError .opPreconditionFailed
    (retained.check cleaned.bytes).mapError .opPreconditionFailed
  return (cleaned,frame)

/-- Cache removal and the subsequent legacy operation both retain the original
    source observations. Each stage's operation sees its actual predecessor. -/
def legacyCacheEdit (invalidate pathEdit : Bool) (input : ByteArray) (pe : ParsedElf)
    (edit : ByteArray → ParsedElf → Option Elf.ClassView.NoteFrame → Except CliError RunResult) : Except CliError RunResult := do
  let src := ProgramEditSource.ofInput input pe
  let (src,frame) ← if invalidate then src.dropCache else pure (src,none)
  let result ← src.finish (← edit src.bytes src.parsed frame) pathEdit
  if let some retained := frame then
    if let .bytes out := result then return .cacheEdited out retained
  return result

/-- Equal text can still request a path-tag conversion, while an absent path
    and an empty request still invalidate an existing cache. -/
def legacyPathResultBytes (opts : Options) (input : ByteArray) (pe : ParsedElf) (path : ByteArray) :
    Except CliError RunResult := do
  let e := pe.elf
  let run := Run.lastDynString e .runpath
  let rp := Run.lastDynString e .rpath
  let old := run.orElse fun _ => rp
  let convert := if opts.forceRpath then run.isSome else rp.isSome && run.isNone
  if old == some path && !convert then return .bytes input
  legacyCacheEdit (old != some path) true input pe fun bytes parsed frame =>
    legacyReplaceCleanPath opts bytes parsed.elf path frame

def legacyPathResult (opts : Options) (input : ByteArray) (pe : ParsedElf) (path : String) :
    Except CliError RunResult :=
  legacyPathResultBytes opts input pe path.toUTF8

/-- Upstream inserts the separator exactly when the existing path is nonempty. -/
def appendPathComponent (old component : ByteArray) : ByteArray :=
  if old.isEmpty then component else old.push 58 ++ component

def runRemoveRpath (p : Parsed) : IO UInt32 :=
  runWithBytes p fun opts input pe => pure do
    if pe.elf.dynamic.isNone then throw (Run.badPrecondition "removeRpath" "no dynamic section")
    legacyCacheEdit true true input pe fun bytes parsed _ => do
      if (Run.rpathValue parsed.elf).isNone then return .bytes bytes
      runDynOp opts "removeRpath" parsed.elf Patchelf.Elf.removeRpath

def runSetRpath (p : Parsed) : IO UInt32 :=
  runWithBytes p fun opts input pe => pure <| legacyPathResult opts input pe
    (p.positionalArg! "path" |>.as! String)

def runAddRpath (p : Parsed) : IO UInt32 :=
  runWithBytes p fun opts input pe => pure do
    let newPath := p.positionalArg! "path" |>.as! String
    if pe.elf.dynamic.isNone then throw (Run.badPrecondition "addRpath" "no dynamic section")
    let old := (Run.lastDynString pe.elf .runpath).orElse fun _ => Run.lastDynString pe.elf .rpath
    legacyPathResultBytes opts input pe (appendPathComponent (old.getD {}) newPath.toUTF8)

/-- Upstream keeps leading/interior empty components, but not the final empty one. -/
def splitColonDelimited (s : String) : List String :=
  if s.isEmpty then []
  else if s.endsWith ":" then (s.splitOn ":").dropLast
  else s.splitOn ":"

/-- Compatibility wrappers for callers supplying ordinary text. -/
def shrinkLibraryMachine (path : String) : IO (Option UInt16) :=
  Patchelf.Elf.ShrinkPath.libraryMachine path.toUTF8

def shrinkRpath (old : String) (needed : List String) (machine : UInt16)
    (prefixes : List String) : IO String := do
  let result ← Patchelf.Elf.ShrinkPath.shrink old.toUTF8 (needed.map String.toUTF8) machine
    (prefixes.map String.toUTF8)
  return String.fromUTF8! result

def shrinkRpathResult (opts : Options) (input : ByteArray) (pe : ParsedElf)
    (prefixes : Option String) : IO (Except CliError RunResult) := do
  let run := Run.lastDynString pe.elf .runpath
  let rp := Run.lastDynString pe.elf .rpath
  match run.orElse (fun _ => rp) with
  | none => pure <| legacyCacheEdit true false input pe fun bytes _ _ => .ok (.bytes bytes)
  | some old =>
    try
      let needed ← IO.ofExcept (Run.dynStrings pe.elf .needed)
      let allowed := prefixes.map (Patchelf.Elf.ShrinkPath.components ∘ String.toUTF8) |>.getD []
      let path ← Patchelf.Elf.ShrinkPath.shrink old needed pe.elf.header.machine allowed
      let convert := if opts.forceRpath then run.isSome else rp.isSome && run.isNone
      pure <| if old == path && !convert then .ok (.bytes input)
        else legacyCacheEdit (old != path) true input pe fun bytes parsed frame =>
          legacyReplaceCleanPath opts bytes parsed.elf path frame
    catch err => pure (.error (.ioError err.toString))

def runShrinkRpath (p : Parsed) : IO UInt32 :=
  runWithBytes p fun opts input pe =>
    shrinkRpathResult opts input pe <|
      if p.hasFlag "allowed-prefixes" then
        some (p.flag! "allowed-prefixes" |>.as! String)
      else none

def runAddNeeded (p : Parsed) : IO UInt32 :=
  runWithBytes p fun opts input pe => pure do
    legacyCacheEdit true false input pe fun _ parsed _ =>
      runDynOp opts "addNeeded" parsed.elf fun tv h =>
        Patchelf.Elf.addNeeded tv (p.positionalArg! "lib" |>.as! String) h

def runRemoveNeeded (p : Parsed) : IO UInt32 :=
  runWithBytes p fun opts input pe => pure do
    let lib := p.positionalArg! "lib" |>.as! String
    if pe.elf.dynamic.isNone then throw (Run.badPrecondition "removeNeeded" "no dynamic section")
    if !(Run.neededLibs pe.elf).contains lib then return .bytes input
    legacyCacheEdit true false input pe fun _ parsed _ =>
      runDynOp opts "removeNeeded" parsed.elf fun tv h => Patchelf.Elf.removeNeeded tv lib h

def runReplaceNeededBytes (p : Parsed) (old newName : ByteArray) : IO UInt32 :=
  runWithBytes p fun opts input pe => pure do
    let pairs := [(old,newName)]
    let onError := Run.badPrecondition "replace-needed"
    let some request ← (Patchelf.Elf.NeededReplacement.request input pe.elf pairs).mapError onError | return .bytes input
    let result ← legacyCacheEdit request.invalidate false input pe fun cleaned parsed _ => do
      return .bytes (← (request.apply cleaned parsed.elf opts.pageSize true).mapError onError)
    match result with
    | .bytes out | .cacheEdited out _ => (request.check out).mapError onError
    | _ => pure ()
    return result

def runReplaceNeeded (p : Parsed) : IO UInt32 :=
  runReplaceNeededBytes p ((p.positionalArg! "old").as! String).toUTF8 ((p.positionalArg! "new").as! String).toUTF8

def runSetSoname : Parsed → IO UInt32 :=
  dynHandler "setSoname" fun p _ tv h =>
    Patchelf.Elf.modifySoname tv .set (p.positionalArg! "soname" |>.as! String) h

def runRemoveSoname : Parsed → IO UInt32 :=
  dynHandler "removeSoname" fun _ _ tv h => Patchelf.Elf.modifySoname tv .remove "" h

/-- Bind every PT_INTERP selected by the typed operation to the actual .interp
    section. This also handles a source segment extending past that section. -/
def interpreterBytes (opts : Options) (input : ByteArray) (e : ElfFile) (path : ByteArray) : Except CliError ByteArray := do
  let tv ← (Patchelf.Elf.Adapter.ofElfFile e).mapError fun err => Run.badPrecondition "setInterpreter" (reprStr err)
  let target := Patchelf.Elf.Adapter.applyInterp e (Patchelf.Elf.setInterpreterBytes tv path).interp
  let phdrs := Patchelf.Elf.updatePhdrsAfterMove target.phdrs none 0 0 target.interpIdx none target.sections
  return Patchelf.Elf.encodeWithTable opts.pageSize {target with phdrs} (Patchelf.Elf.interpreterMove input e path)

def runSetInterpreter (p : Parsed) : IO UInt32 :=
  runWithBytes p fun opts input pe => pure do
    let path := p.positionalArg! "path" |>.as! String
    let out ← interpreterBytes opts input pe.elf path.toUTF8
    let bytes := (← (ProgramEditSource.ofInput input pe).step out (setInterp := some path.toUTF8)).bytes
    return .bytes (← (Patchelf.Elf.ClassView.retainStartupTable input bytes opts.pageSize).mapError .opPreconditionFailed)

def runAddDebugTag : Parsed → IO UInt32 :=
  dynHandler "addDebugTag" fun _ _ tv h => Patchelf.Elf.addDebugTag tv h

def runNoDefaultLib : Parsed → IO UInt32 :=
  dynHandler "noDefaultLib" fun _ _ tv h => Patchelf.Elf.noDefaultLib tv h

def runClearSymbolVersion (p : Parsed) : IO UInt32 :=
  runWith p fun opts pe => pure do
    let sym := p.positionalArg! "symbol" |>.as! String
    let e := pe.elf
    let tv ← match Patchelf.Elf.Adapter.ofElfFile e with
      | .error err =>
          throw (Run.badPrecondition "clearSymbolVersion" s!"adapter failed: {repr err}")
      | .ok tv => pure tv
    if hDs : tv.dynsym.isSome then
    if hVs : tv.versym.isSome then
      let hOk : Patchelf.Elf.ClearSymbolVersionOk tv := { hasDynsym := hDs, hasVersym := hVs }
      let tv' := Patchelf.Elf.clearSymbolVersion tv sym hOk
      let e'  := Patchelf.Elf.Adapter.toElfFile e tv'
      .ok (.bytes (Patchelf.Elf.encodeEditWith opts.pageSize e e'))
    else throw (Run.badPrecondition "clearSymbolVersion" "no .gnu.version section")
    else throw (Run.badPrecondition "clearSymbolVersion" "no .dynsym section")

/-- Prepare both lookup tables for the final symbol order. The returned
    permutation also determines the symbol referents of relocation rows. -/
def finishRenamedSymbols (source : ElfFile) (tv : Patchelf.Elf.ValidElfFile) :
    Except CliError (Patchelf.Elf.ValidElfFile × Option (Nat × Array Nat)) := do
  let (tv, perm) ← match source.gnuHashRaw, tv.gnuHash, tv.dynsym with
    | some bytes, some gnu, some syms => do
      -- The structural decoder bounds its arrays even on malformed input.
      -- Rebuilding requires the entire declared bloom and bucket arrays.
      let t := gnu.table
      if bytes.size < 16 || t.bloom.isEmpty || t.buckets.isEmpty ||
          t.bloom.size != (Patchelf.Elf.Reader.readU32 bytes 8).toNat ||
          t.buckets.size != (Patchelf.Elf.Reader.readU32 bytes 0).toNat then
        throw (Run.badPrecondition "rename-dynamic-symbols" ".gnu.hash table header out of range")
      if t.chain.isEmpty then
        if t.buckets.any (· != 0) then
          throw (Run.badPrecondition "rename-dynamic-symbols" ".gnu.hash bucket has no chain")
        -- A file with only imports can have a dummy symndx and no exports.
        pure (tv, none)
      else
        if t.symndx.toNat + t.chain.size != syms.symbols.size then
          throw (Run.badPrecondition "rename-dynamic-symbols" ".gnu.hash chain does not cover symbol suffix")
        pure (Patchelf.Elf.gnuHashRebuildOp tv)
    | _, _, _ => pure (tv, none)
  let hashes := tv.sysvHash.map fun sh =>
    match tv.dynsym with
    | none => sh
    | some syms => { table := Patchelf.Elf.rebuildSysVHash sh.table tv.dynstr syms.symbols }
  return ({ tv with sysvHash := hashes }, perm)

/-- Rename the matching dynamic symbols, rebuild both name indexes for the
    final symbol order, and carry relocation references through the same
    permutation before encoding the file. -/
def renameOnce (opts : Options) (e : ElfFile) (oldName newName : String) :
    Except CliError ByteArray := do
  let tv ← match Patchelf.Elf.Adapter.ofElfFile e with
    | .error err =>
        throw (Run.badPrecondition "renameDynamicSymbol" s!"adapter failed: {repr err}")
    | .ok tv => pure tv
  if hDs : tv.dynsym.isSome then
  if hFit : tv.dynstr.bytes.size + newName.toUTF8.size + 1 < UInt32.size then
    let hOk : Patchelf.Elf.RenameDynamicSymbolsOk tv newName :=
      { hasDynsym := hDs, offsetFits := hFit }
    let tv1 := Patchelf.Elf.renameDynamicSymbols tv oldName newName hOk
    let (tv2, perm) ← finishRenamedSymbols e tv1
    let e' := (Patchelf.Elf.Adapter.toElfFile e tv2).remapRelocs perm
    .ok (Patchelf.Elf.encodeEditWith opts.pageSize e e')
  else throw (Run.badPrecondition "renameDynamicSymbol" "UInt32 offset overflow")
  else throw (Run.badPrecondition "renameDynamicSymbol" "no .dynsym")

def runRenameDynamicSymbol (p : Parsed) : IO UInt32 :=
  runWith p fun opts pe => pure do
    let oldName := p.positionalArg! "old" |>.as! String
    let newName := p.positionalArg! "new" |>.as! String
    let bytes ← renameOnce opts pe.elf oldName newName
    .ok (.bytes bytes)

/-- Parse a rename-map file's text into a list of `(oldName, newName)` pairs. -/
def parseRenameMap (text : String) : List (String × String) :=
  text.splitOn "\n" |>.filterMap fun line =>
    let toks := (line.splitOn " ").flatMap (·.splitOn "\t") |>.filter (fun t => !t.isEmpty)
    match toks with
    | [o, n] => some (o, n)
    | _      => none

def runRenameDynamicSymbols (p : Parsed) : IO UInt32 :=
  runWith p fun opts pe => do
    let mapPath := System.FilePath.mk (p.positionalArg! "map-file" |>.as! String)
    match (← (IO.FS.readFile mapPath : IO String).toBaseIO) with
    | .error e => pure (throw (.ioError s!"reading {mapPath}: {e}"))
    | .ok mapText =>
      -- Apply renames sequentially: each iteration parses the post-encode
      -- bytes from the prior iteration to recover an ElfFile.
      let rec loop (buf : ByteArray) :
          List (String × String) → Except CliError ByteArray
        | [] => .ok buf
        | (o, n) :: rest => do
          let pe' ← parse buf |>.mapError .parseFailed
          let buf' ← renameOnce opts pe'.elf o n
          loop buf' rest
      pure do
        let bytes ← loop (Patchelf.Elf.encodeWith opts.pageSize pe.elf)
                          (parseRenameMap mapText)
        .ok (.bytes bytes)

/-- `roundtrip` — parse the input, re-encode, write the result.
    No semantic mutation.  Useful for codec testing: parse+encode
    should be byte-identity on already-laid-out inputs.  Honors
    `--output` (writing in place, with no-write elision when the
    bytes are unchanged). -/
def runRoundtrip (p : Parsed) : IO UInt32 :=
  runWith p fun opts pe =>
    pure (.ok (.bytes (Patchelf.Elf.encodeWith opts.pageSize pe.elf)))

def runValidate (p : Parsed) : IO UInt32 := do
  let file := fileOf p
  let bsOpt ← (IO.FS.readBinFile file : IO ByteArray).toBaseIO
  match bsOpt with
  | .error e => IO.eprintln s!"I/O error reading {file}: {e}"; return 4
  | .ok bs =>
    -- Dual-path: validateBytes (decidable Prop) + parseLoadable (typed
    -- result).  Both should agree on every input; any divergence is a
    -- bug worth surfacing.  Cross-check is cheap (parseLoadable
    -- shares the parse work via the implementation).
    match validateBytes bs, Patchelf.Elf.parseLoadable bs with
    | .ok (), .ok parsed =>
        if let .error why := commandSectionNames parsed.elf then IO.eprintln why; return 5
        return 0
    | .error f, _ =>
        IO.eprintln s!"validate: {file}: {f.message}"; return 5
    | .ok (), .error e =>
        IO.eprintln s!"validate: {file}: parseLoadable disagreed with \
          validateBytes (would have passed): {repr e}"
        return 5

def runInspect (p : Parsed) : IO UInt32 := do
  let file := fileOf p
  let bsOpt ← (IO.FS.readBinFile file : IO ByteArray).toBaseIO
  match bsOpt with
  | .error e =>
      IO.eprintln s!"I/O error reading {file}: {e}"; return 4
  | .ok bs =>
    match parse bs with
    | .error err =>
        IO.eprintln (parseErrorMessage err); return 2
    | .ok pe =>
        if let .error why := commandSectionNames pe.elf then IO.eprintln why; return 2
        IO.println "ok"
        IO.println s!"  phnum    = {pe.elf.header.phnum}"
        IO.println s!"  shnum    = {pe.elf.header.shnum}"
        IO.println s!"  shstrndx = {pe.elf.header.shstrndx}"
        IO.println s!"  has dynstr  = {pe.elf.dynstr.isSome}"
        IO.println s!"  has dynamic = {pe.elf.dynamic.isSome}"
        IO.println s!"  has dynsym  = {pe.elf.dynsym.isSome}"
        return 0

/-! ## Subcommand definitions

    Each command is built with the `[Cli|...]` macro DSL.  Op-specific
    flags (e.g. `--force-rpath` for rpath ops, `--allowed-prefixes`
    for shrink-rpath) are declared inline.  The mutating-op flags
    (`--output`, `--no-validate`, `--page-size`, `--debug`) are
    injected into mutating subcommands ONLY via the
    `mutatingFlagsExt` extension.  Read-only subcommands (`print-*`,
    `parse`, `validate`) don't accept these flags — supplying one
    is a CLI error, surfacing user mistakes rather than silently
    ignoring them. -/

/-- Flags consumed by mutating ops:
    * `--output` / `-o` — write target override.
    * `--no-validate` — skip the loader-coherence validator.
    * `--page-size` — override the layout engine's page-alignment.
    * `--debug` — verbose stderr tracing. -/
def mutatingFlags : Array Flag := #[
  { shortName? := some "o", longName := "output",
    description := "write output to PATH instead of in-place",
    type := String },
  { longName := "no-validate",
    description := "skip the loader-coherence validator (UNSAFE)",
    type := Unit },
  { longName := "page-size",
    description := "page-size override for PT_LOAD alignment (e.g. 0x10000 on AArch64)",
    type := Nat },
  { longName := "debug",
    description := "emit verbose tracing on stderr",
    type := Unit }
]

/-- A subcommand is read-only iff its name starts with `print-` or it's
    one of the inspection-only verbs `validate` / `parse`.  Read-only
    subcommands DON'T accept mutating flags (`--output`, `--no-validate`,
    `--page-size`, `--debug`).  Deriving from the name (rather than a
    parallel string list) means new subcommands get the right treatment
    automatically — no drift surface. -/
def isReadOnlyName (name : String) : Bool :=
  name.startsWith "print-" || name = "validate" || name = "parse"

/-- Extension that injects `mutatingFlags` into every mutating
    subcommand.  This avoids 4-line flag repetition in every mutating
    subcommand's `[Cli|...]` block AND keeps the read-only subcommands
    clean — passing `--output` to `print-rpath` is a real bug surface
    (the user probably meant to chain commands differently), so the CLI
    rejects it with "Unknown flag". -/
def mutatingFlagsExt : Extension := {
  extend := fun cmd =>
    let augmentedSubs := cmd.subCmds.map fun sub =>
      if isReadOnlyName sub.meta.name then sub
      else
        let existing := sub.meta.flags
        sub.update (flags := existing ++ mutatingFlags)
    cmd.update (subCmds := augmentedSubs)
}

def cmdPrintOsAbi : Cmd := `[Cli|
  "print-os-abi" VIA runPrintOsAbi;
  "print the ELF header's EI_OSABI byte (canonical name)."
  ARGS:
    file : String;          "ELF file to operate on"
]

def cmdSetOsAbi : Cmd := `[Cli|
  "set-os-abi" VIA runSetOsAbi;
  "set EI_OSABI to <abi> (e.g. linux, sysv, freebsd, or a numeric byte 0..255)."
  ARGS:
    abi : String;           "target OS/ABI"
    file : String;          "ELF file to operate on"
]

def cmdSetExecstack : Cmd := `[Cli|
  "set-execstack" VIA runSetExecstack;
  "set PF_X on PT_GNU_STACK (allow executable stack)."
  ARGS:
    file : String;          "ELF file to operate on"
]

def cmdClearExecstack : Cmd := `[Cli|
  "clear-execstack" VIA runClearExecstack;
  "clear PF_X on PT_GNU_STACK (deny executable stack)."
  ARGS:
    file : String;          "ELF file to operate on"
]

def cmdPrintExecstack : Cmd := `[Cli|
  "print-execstack" VIA runPrintExecstack;
  "print execstack state (X = allowed, - = denied, ? = absent)."
  ARGS:
    file : String;          "ELF file to operate on"
]

def cmdRemoveRpath : Cmd := `[Cli|
  "remove-rpath" VIA runRemoveRpath;
  "strip DT_RPATH/DT_RUNPATH entries."
  ARGS:
    file : String;          "ELF file to operate on"
]

def cmdPrintRpath : Cmd := `[Cli|
  "print-rpath" VIA runPrintRpath;
  "print DT_RUNPATH (or DT_RPATH if no RUNPATH)."
  ARGS:
    file : String;          "ELF file to operate on"
]

def cmdSetRpath : Cmd := `[Cli|
  "set-rpath" VIA runSetRpath;
  "set DT_RUNPATH (or DT_RPATH with --force-rpath)."
  FLAGS:
    f, "force-rpath";       "emit DT_RPATH instead of DT_RUNPATH"
  ARGS:
    path : String;          "filesystem path"
    file : String;          "ELF file to operate on"
]

def cmdAddRpath : Cmd := `[Cli|
  "add-rpath" VIA runAddRpath;
  "append <path> to existing rpath with ':' separator."
  FLAGS:
    f, "force-rpath";       "emit DT_RPATH instead of DT_RUNPATH"
  ARGS:
    path : String;          "filesystem path"
    file : String;          "ELF file to operate on"
]

def cmdShrinkRpath : Cmd := `[Cli|
  "shrink-rpath" VIA runShrinkRpath;
  "retain relative entries and directories supplying needed libraries; --allowed-prefixes restricts absolute directories."
  FLAGS:
    f, "force-rpath";          "emit DT_RPATH instead of DT_RUNPATH"
    "allowed-prefixes" : String; "colon-separated whitelist of prefixes"
  ARGS:
    file : String;             "ELF file to operate on"
]

def cmdPrintNeeded : Cmd := `[Cli|
  "print-needed" VIA runPrintNeeded;
  "print DT_NEEDED library names, one per line."
  ARGS:
    file : String;          "ELF file to operate on"
]

def cmdAddNeeded : Cmd := `[Cli|
  "add-needed" VIA runAddNeeded;
  "insert DT_NEEDED <lib> at the front of the needed list."
  ARGS:
    lib : String;           "shared library name (e.g. libc.so.6)"
    file : String;          "ELF file to operate on"
]

def cmdRemoveNeeded : Cmd := `[Cli|
  "remove-needed" VIA runRemoveNeeded;
  "drop DT_NEEDED entries matching <lib>."
  ARGS:
    lib : String;           "shared library name (e.g. libc.so.6)"
    file : String;          "ELF file to operate on"
]

def cmdReplaceNeeded : Cmd := `[Cli|
  "replace-needed" VIA runReplaceNeeded;
  "rewrite DT_NEEDED <old> to <new>; reuse-existing-offset fast path when <new> is already in dynstr."
  ARGS:
    old : String;           "current library name"
    new : String;           "new library name"
    file : String;          "ELF file to operate on"
]

def cmdPrintSoname : Cmd := `[Cli|
  "print-soname" VIA runPrintSoname;
  "print DT_SONAME (or nothing if absent)."
  ARGS:
    file : String;          "ELF file to operate on"
]

def cmdSetSoname : Cmd := `[Cli|
  "set-soname" VIA runSetSoname;
  "set DT_SONAME to <soname> (typically the library's own name)."
  ARGS:
    soname : String;        "new SONAME"
    file : String;          "ELF file to operate on"
]

def cmdRemoveSoname : Cmd := `[Cli|
  "remove-soname" VIA runRemoveSoname;
  "strip DT_SONAME."
  ARGS:
    file : String;          "ELF file to operate on"
]

def cmdPrintInterpreter : Cmd := `[Cli|
  "print-interpreter" VIA runPrintInterpreter;
  "print PT_INTERP path."
  ARGS:
    file : String;          "ELF file to operate on"
]

def cmdSetInterpreter : Cmd := `[Cli|
  "set-interpreter" VIA runSetInterpreter;
  "rewrite PT_INTERP path."
  ARGS:
    path : String;          "filesystem path"
    file : String;          "ELF file to operate on"
]

def cmdAddDebugTag : Cmd := `[Cli|
  "add-debug-tag" VIA runAddDebugTag;
  "insert DT_DEBUG = 0 if absent (idempotent)."
  ARGS:
    file : String;          "ELF file to operate on"
]

def cmdNoDefaultLib : Cmd := `[Cli|
  "no-default-lib" VIA runNoDefaultLib;
  "OR DF_1_NODEFLIB into DT_FLAGS_1."
  ARGS:
    file : String;          "ELF file to operate on"
]

def cmdClearSymbolVersion : Cmd := `[Cli|
  "clear-symbol-version" VIA runClearSymbolVersion;
  "set the .gnu.version entry for <symbol> to VER_NDX_GLOBAL."
  ARGS:
    symbol : String;        "symbol name"
    file : String;          "ELF file to operate on"
]

def cmdRenameDynamicSymbol : Cmd := `[Cli|
  "rename-dynamic-symbol" VIA runRenameDynamicSymbol;
  "rewrite a single .dynsym entry's st_name from <old> to <new>."
  ARGS:
    old : String;           "current symbol name"
    new : String;           "new symbol name"
    file : String;          "ELF file to operate on"
]

def cmdRenameDynamicSymbols : Cmd := `[Cli|
  "rename-dynamic-symbols" VIA runRenameDynamicSymbols;
  "apply renames listed in <map-file> (one '<old> <new>' pair per line)."
  ARGS:
    "map-file" : String;    "rename map file (one '<old> <new>' pair per line)"
    file : String;          "ELF file to operate on"
]

def cmdValidate : Cmd := `[Cli|
  validate VIA runValidate;
  "check whether <file> is loader-coherent (decidable predicate; no mutation)."
  ARGS:
    file : String;          "ELF file to operate on"
]

def cmdRoundtrip : Cmd := `[Cli|
  roundtrip VIA runRoundtrip;
  "parse <file> and re-encode it (no mutation).  Useful for codec testing: parse+encode should be byte-identity on already-laid-out inputs."
  ARGS:
    file : String;          "ELF file to operate on"
]

def cmdParse : Cmd := `[Cli|
  parse VIA runInspect;
  "parse <file> and print a brief structural summary (debug/inspection)."
  ARGS:
    file : String;          "ELF file to operate on"
]

/-- The root command's `run` is reached only when no subcommand was
    given; print usage to stderr and exit non-zero.  `--help` and
    `--version` are intercepted by `Cmd.validate` before this fires. -/
def runRoot (_p : Parsed) : IO UInt32 := do
  IO.eprintln "no subcommand given; try `patchelf --help`"
  return 1

/-- Root command.  Subcommands are registered here.  We attach
    `helpSubCommand` as an extension so users can write
    `patchelf help` in addition to `patchelf --help`. -/
def cmdRoot : Cmd := `[Cli|
  patchelf VIA runRoot; ["patchelf (Lean 4 port)"]
  "ELF rewriter (Lean 4 port).\n\
   Run `patchelf <subcommand> --help` for per-command details."

  SUBCOMMANDS:
    cmdPrintOsAbi;
    cmdSetOsAbi;
    cmdSetExecstack;
    cmdClearExecstack;
    cmdPrintExecstack;
    cmdRemoveRpath;
    cmdPrintRpath;
    cmdSetRpath;
    cmdAddRpath;
    cmdShrinkRpath;
    cmdPrintNeeded;
    cmdAddNeeded;
    cmdRemoveNeeded;
    cmdReplaceNeeded;
    cmdPrintSoname;
    cmdSetSoname;
    cmdRemoveSoname;
    cmdPrintInterpreter;
    cmdSetInterpreter;
    cmdAddDebugTag;
    cmdNoDefaultLib;
    cmdClearSymbolVersion;
    cmdRenameDynamicSymbol;
    cmdRenameDynamicSymbols;
    cmdValidate;
    cmdRoundtrip;
    cmdParse

  EXTENSIONS:
    mutatingFlagsExt;
    helpSubCommand;
    versionSubCommand!
]

end Patchelf.CLI
