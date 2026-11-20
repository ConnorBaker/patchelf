/- Persistent NixOS loader resolution-cache note support (ELF64 little endian).
   This note is part of the output file, not an implementation-side cache. -/
module

public import Patchelf.Elf.ClassCacheNotes
public import Patchelf.Elf.ProgramReadRole
public import Patchelf.Elf.ProgramTablePlacement
public import Patchelf.Elf.Parser
public import Patchelf.Elf.StoredNeeded
public import Patchelf.Elf.Splice
public import Patchelf.Elf.Writer

@[expose] public section

namespace Patchelf.Elf.ResolutionCache

open Patchelf.Elf.Reader Patchelf.Elf.Writer Patchelf.Elf.Encoder

def sectionName : String := ".note.nixos.ldcache"
def noteType : UInt32 := ClassView.nixCacheNoteType

def runtimeOwner (v : ClassView.View) (e : ElfFile) (named : Option Nat)
    (n : ClassView.RuntimeCacheNote) : Except String Nat := do
  let unsupported := "cache invalidation requires a single separately owned runtime note"
  if n.area != n.record || n.record.overlaps v.ehdr || n.record.overlaps v.pht ||
      n.record.overlaps v.sht then throw unsupported
  let mut owner := none
  for (s,i) in e.sections.zipIdx do
    if s.type == Layout.ShType.SHT_NOBITS then continue
    let span : ClassView.Span := ⟨s.offset.val,s.encodedSize⟩
    if span.overlaps n.record then
      if owner.isSome || s.type != Layout.ShType.SHT_NOTE || span != n.record then throw unsupported
      owner := some i
  let some i := owner | throw unsupported
  if named.any (· != i) then throw unsupported
  let some note := e.phdrs[n.segment]? | throw unsupported
  for (p,j) in e.phdrs.zipIdx do
    let span : ClassView.Span := ⟨p.offset.val,p.filesz.val⟩
    if j != n.segment && span.overlaps n.area then
      if p.type != Layout.PhType.PT_LOAD || p.offset.val > n.area.pos ||
          n.area.pos+n.area.len > p.offset.val+p.filesz.val ||
          p.vaddr.val+n.area.pos != note.vaddr.val+p.offset.val ||
          (span == n.area && p.memsz != p.filesz) then throw unsupported
  return i

/-- A loader-visible note can be removed with its section only when these
    really are the same record. Packed notes and overlapping consumers must
    survive intact, so this section-removal policy refuses such inputs. -/
def cacheOwner (input : ByteArray) (e : ElfFile) :
    Except String (Option (Nat × Option ClassView.RuntimeCacheNote)) := do
  let named := e.findIdxByName sectionName.toUTF8
  let v ← ClassView.view input
  match ← v.runtimeCacheNotes input with
  | [] => return named.map (·, none)
  | [n] =>
    return some (← runtimeOwner v e named n, some n)
  | _ => throw "cache invalidation requires a single runtime cache note"

structure Dormant where
  row : Nat
  size : Nat
  note : ClassView.RuntimeCacheNote

def Dormant.word (plan : Dormant) (v : ClassView.View) :=
  v.format.program.locate .memorySize (v.phBase plan.row)

def Dormant.writes (plan : Dormant) (v : ClassView.View) : StoredNeeded.Words :=
  let w := plan.word v
  [(w,StoredNeeded.encode v.format w.len plan.size)]

def activatedProgram (v : ClassView.View) (src : ByteArray) (row size j : Nat) (slot : ClassView.Slot) : Nat :=
  if j == row && slot == .memorySize then size else v.format.field src v.format.program (v.phBase j) slot

/-- Select and interpret a dormant extent on source page maps with just its
    memory-size role reactivated. Its absolute physical storage must be owned. -/
def dormant (input : ByteArray) (e : ElfFile) (idx : Nat) (desc : ByteArray) :
    Except String (ClassView.View × Dormant) := do
  let unsupported := "cannot activate dormant cache: missing unique owned descriptor"
  let some sec := e.sections[idx]? | throw unsupported
  let v ← ClassView.view input
  if v.format != ⟨true,false⟩ || sec.type != Layout.ShType.SHT_NOTE then throw unsupported
  let size := sec.encodedSize
  let [(p,i)] := e.phdrs.toList.zipIdx.filter (fun (p,_) =>
    p.type == Layout.PhType.PT_NOTE && p.offset == sec.offset &&
    p.vaddr == sec.addr && p.filesz.val == size && p.memsz.val == 0) | throw unsupported
  let word := v.format.program.locate .memorySize (v.phBase i)
  let program := activatedProgram v input i size
  let areas ← ClassView.runtimeNoteAreas v input.size program
  let sections := e.sections.toList.filterMap fun s =>
    if s.type == Layout.ShType.SHT_NOBITS then none
    else some (ClassView.Span.mk s.offset.val s.encodedSize)
  let programs := e.phdrs.toList.filterMap fun h =>
    if h.type == Layout.PhType.PT_LOAD || h.type == Layout.PhType.PT_PHDR then none
    else some (ClassView.Span.mk h.offset.val h.filesz.val)
  let readers := [v.ehdr,v.sht] ++ sections ++ programs ++ areas.map (·.area)
  let shared := readers.filterMap fun s =>
    let lo := max s.pos word.pos
    let hi := min (s.pos+s.len) (word.pos+word.len)
    if lo < hi then some (ClassView.Span.mk lo (hi-lo)) else none
  let ws := [(word,StoredNeeded.encode v.format word.len size)]
  if !decide (StoredNeeded.Licensed input ws shared) then throw unsupported
  let [n] ← ClassView.RuntimeNoteArea.readAll v.format input areas | throw unsupported
  if n.segment != i || n.area != ⟨p.offset.val,size⟩ || n.descriptor.bytes input != desc ||
      (← runtimeOwner v e (some idx) n) != idx then throw unsupported
  return (v,⟨i,size,n⟩)

/-- Realize the selected extent and reopen the actual emitted file through the same page interpreter. -/
def reactivate (input : ByteArray) (e : ElfFile) (idx : Nat) (desc : ByteArray) :
    Except String ByteArray := do
  let unsupported := "cannot activate dormant cache: missing unique owned descriptor"
  let (v,plan) ← dormant input e idx desc
  let n := plan.note
  let out := StoredNeeded.emit input (plan.writes v)
  let target ← ClassView.view out
  let [visible] ← target.runtimeCacheNotes out | throw unsupported
  if visible != n || visible.descriptor.bytes out != desc then throw unsupported
  return out

def removalIndex (input : ByteArray) (e : ElfFile) : Except String (Option Nat) := do
  return (← cacheOwner input e).map Prod.fst

/-- Transport a section reference through removal of one section table entry. -/
def sectionAfterErase (removed : Nat) (index : UInt32) : UInt32 :=
  if index.toNat == removed then 0 else if index.toNat > removed then index-1 else index

/-- ELF64 sh_info is a section reference for REL/RELA and whenever SHF_INFO_LINK is set.
An explicitly declared positive edge must still have a referent. -/
def erasedSectionRow (row : ByteArray) (removed count : Nat) :
    Except String (ByteArray × Option ByteArray) := do
  let kind := readU32 row 4
  let info := readU32 row 44
  let flag := readU64 row 8 &&& 0x40 != 0
  if flag && info != 0 && (info.toNat == removed || info.toNat ≥ count) then
    throw "cache removal conflicts with a declared sh_info section reference"
  let linked := splice row 40 (writeU32 (sectionAfterErase removed (readU32 row 40)))
  if flag || kind == 4 || kind == 9 then
    let bytes := writeU32 (sectionAfterErase removed info)
    let extra := flag && kind != 4 && kind != 9 && info.toNat > removed
    if extra then return (linked,some bytes)
    return (splice linked 44 bytes,none)
  return (linked,none)

/-- Protect independently declared file and program payloads at the additional sh_info
writes. The original section table is the intended structural owner. -/
def infoPayloads (e : ElfFile) (words : StoredNeeded.Words) : List ClassView.Span :=
  let reads := e.sections.toList.filterMap (fun s => if s.type == Layout.ShType.SHT_NOBITS then none
      else some (⟨s.offset.val,s.encodedSize⟩ : ClassView.Span)) ++
    e.phdrs.toList.filterMap (fun p => if p.type == Layout.PhType.PT_LOAD then none
      else some (⟨p.offset.val,p.filesz.val⟩ : ClassView.Span))
  reads.filter fun area => words.any fun (span,_) => span.overlaps area

/-- Install additional section references after compaction. Both independent
payloads and intervening symbol-index edits keep their licensed bytes. -/
def installInfoLinks (src base : ByteArray) (words : StoredNeeded.Words)
    (reads : List ClassView.Span) : Except String ByteArray := do
  unless StoredNeeded.Licensed src words reads && StoredNeeded.Licensed base words reads do
    throw "cache sh_info transport conflicts with an independently declared payload"
  return StoredNeeded.emit base words

/-- Remove the persistent cache and scrub its old note bytes. Work from raw
    table rows so unrelated fields, including bytes after DT_NULL, survive.
    Section links and relocation target indices follow the removed section.
    Header/table writes remain at their source positions; no ELF code moves. -/
def removeWithProgramMap (input : ByteArray) (e : ElfFile) :
    Except String (ByteArray × (Nat → Except String Nat)) := do
  let some (noteIdx, runtime) ← cacheOwner input e | return (input, pure)
  if noteIdx == 0 then return (input, pure)
  if e.header.shstrndx.toNat == noteIdx then
    throw "cannot remove resolution cache note: section name table index points to it"
  let some note := e.sections[noteIdx]? | throw "resolution cache section index out of bounds"
  let noteOff := note.offset.val
  let noteSize := note.encodedSize
  let phoff := e.header.phoff.val
  let shoff := e.header.shoff.val
  if noteOff + noteSize > input.size || phoff + e.phdrs.size * 56 > input.size ||
      shoff + e.sections.size * 64 > input.size then
    throw "resolution cache tables out of bounds"
  -- GROUP membership words and extended symbol indices are additional raw
  -- section-index consumers. Until their payload transport is implemented,
  -- reject only tables containing an ordinary reference affected by this drop.
  -- The leading GROUP word is flags, not a section index.
  for owner in e.sections do
    let kind := owner.type.raw
    if kind != 17 && kind != 18 then continue
    let off := owner.offset.val
    let size := owner.encodedSize
    if size % 4 != 0 || off + size > input.size then
      throw "cache removal requires whole bounded section-index words"
    let start := if kind == 17 then 1 else 0
    for i in [start:size / 4] do
      let index := (readU32 input (off + i * 4)).toNat
      if noteIdx ≤ index && index < e.sections.size then
        throw "cache removal requires GROUP or extended symbol section-index transport"
  let projected := runtime.any fun n => e.phdrs[n.segment]?.any fun p =>
    p.offset.val != n.area.pos || p.filesz.val != n.area.len
  let mut phdrs : Array ByteArray := #[]
  let mut indices : Array (Option Nat) := #[]
  for i in [:e.phdrs.size] do
    let row := input.extract (phoff + i * 56) (phoff + (i + 1) * 56)
    let kind := readU32 row 0
    let same := (kind == 1 || kind == 4) && (readU64 row 8).toNat == noteOff &&
      (readU64 row 32).toNat == noteSize
    if (if projected then runtime.any (·.segment == i) else same) then
      indices := indices.push none
      continue
    indices := indices.push (some phdrs.size)
    phdrs := phdrs.push row
  let mut output := splice input noteOff ⟨Array.replicate noteSize 0⟩
  output := splice output 56 (writeU16 phdrs.size.toUInt16)
  output := splice output 60 (writeU16 (e.sections.size - 1).toUInt16)
  if e.header.shstrndx.toNat > noteIdx then
    output := splice output 62 (writeU16 (e.header.shstrndx - 1))
  for i in [:phdrs.size] do
    let mut row := phdrs[i]!
    if readU32 row 0 == 6 then
      row := splice row 32 (writeU64 (phdrs.size * 56).toUInt64)
      row := splice row 40 (writeU64 (phdrs.size * 56).toUInt64)
      -- Upstream rewrites p_paddr to the elected PT_PHDR virtual address.
      row := splice row 24 (writeU64 (readU64 row 16))
    output := splice output (phoff + i * 56) row
  let mut additionalInfo : StoredNeeded.Words := []
  let mut destination := 0
  for i in [:e.sections.size] do
    if i == noteIdx then continue
    let raw := input.extract (shoff + i * 64) (shoff + (i + 1) * 64)
    let (row,extra) ← erasedSectionRow raw noteIdx e.sections.size
    let start := shoff + destination * 64
    output := splice output start row
    if let some bytes := extra then additionalInfo := (⟨start+44,4⟩,bytes)::additionalInfo
    destination := destination + 1
  -- Both static and dynamic symbols contain section indices. Retain their
  -- section identity when removing a row before their owner; SHN_* sentinels
  -- and invalid source indices are not ordinary section references.
  for symtab in e.sections do
    if symtab.type != Layout.ShType.SHT_SYMTAB && symtab.type != Layout.ShType.SHT_DYNSYM then continue
    if symtab.encodedSize % 24 != 0 then throw "cache removal requires whole ELF64 symbol rows"
    for i in [:symtab.encodedSize / 24] do
      let pos := symtab.offset.val + i * 24
      let old := (readU16 output (pos + 6)).toNat
      if old == 0 || old >= 65280 || old >= e.sections.size then continue
      if old >= noteIdx then
        output := splice output (pos + 6) (writeU16 (if old == noteIdx then 0 else (old - 1).toUInt16))
        if old == noteIdx && readU8 output (pos + 4) &&& 15 == 3 then
          output := splice output (pos + 8) (writeU64 0)
  unless additionalInfo.isEmpty do
    output ← installInfoLinks input output additionalInfo (infoPayloads e additionalInfo)
  let target ← ClassView.view output
  let source ← ClassView.view input
  let before ← source.noteMeanings input
  let after ← target.noteMeanings output
  unless after.size == phdrs.size do throw "cache invalidation changes the program table extent"
  if after.any (fun rows => rows.any fun (kind,name,_) =>
      kind == ClassView.nixCacheNoteType.toNat && name == ClassView.nixCacheOwner) then
    throw "cache invalidation leaves a loader-visible note"
  for (notes,i) in before.toList.zipIdx do
    if runtime.any (·.segment == i) then continue
    let some transport := indices[i]? | throw "missing source program index"
    let retained ← match transport with
      | none => pure []
      | some j => do
        let some value := after[j]? | throw "missing retained program index"
        pure value
    unless retained == notes do
      throw "cache invalidation changes another mapped NOTE"
  return (output, fun i => do
    let some idx := indices[i]? | throw "retained program record index out of bounds"
    let some index := idx | throw "cache invalidation conflicts with a retained program payload"
    return index)

/-- Retain the loader observation that justified editing this source. If the
    consumers elect different tables, a cache-free edit can use their actual
    meanings separately. Destructive cache removal still needs a single owner. -/
def prepareEdit (input : ByteArray) (e : ElfFile) :
    Except String (ByteArray × (Nat → Except String Nat) × Option ClassView.NoteFrame) := do
  match removeWithProgramMap input e with
  | .ok (out,indices) =>
    if out == input then return (out,indices,none)
    return (out,indices,some (.common (← ClassView.retainedNotes out)))
  | .error why =>
    if (e.findIdxByName sectionName.toUTF8).isSome then throw why
    let .ok meaning := ClassView.roleNotes input | throw why
    if !ClassView.roleNotesCacheFree meaning then throw why
    return (input,pure,some (.byUse meaning))

def remove (input : ByteArray) (e : ElfFile) : Except String ByteArray :=
  Prod.fst <$> removeWithProgramMap input e

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
def alignUp (n alignment : Nat) : Nat := ((n + alignment - 1) / alignment) * alignment

structure CachePlacement where
  table : ProgramTablePlacement.Placement
  noteOff : Nat
  noteAddr : Nat

/-- The appended read-only LOAD contains the note and, in the common-displacement
    fallback, a preceding program table. Select coordinates before allocating bytes. -/
def cachePlacement (e : ElfFile) (hasPhdr : Bool) (phnum file addr prefixSize noteSize page : Nat) :
    CachePlacement := Id.run do
  let phdr : ProgramHeader := {
    type := Layout.PhType.PT_PHDR, flags := 4, offset := ⟨file⟩, vaddr := ⟨addr⟩, paddr := ⟨addr⟩,
    filesz := ⟨phnum * 56⟩, memsz := ⟨phnum * 56⟩, align := ⟨8⟩ }
  let mut rows := e.phdrs.map fun p => if p.type == Layout.PhType.PT_PHDR then phdr else p
  if !hasPhdr then rows := #[phdr] ++ rows
  let loadSize := prefixSize + noteSize
  rows := rows.push {
    type := Layout.PhType.PT_LOAD, flags := 4, offset := ⟨file⟩,
    vaddr := ⟨addr⟩, paddr := ⟨addr⟩, filesz := ⟨loadSize⟩, memsz := ⟨loadSize⟩, align := ⟨page⟩ }
  let noteOff := file + prefixSize
  let noteAddr := addr + prefixSize
  rows := rows.push {
    type := Layout.PhType.PT_NOTE, flags := 4, offset := ⟨noteOff⟩,
    vaddr := ⟨noteAddr⟩, paddr := ⟨noteAddr⟩, filesz := ⟨noteSize⟩, memsz := ⟨noteSize⟩, align := ⟨4⟩ }
  return ⟨⟨⟨file⟩,rows⟩,noteOff,noteAddr⟩

/-- Preserve the source-selected PHT access and require its new file bytes to
    be zero padding outside original tables, sections and program payloads. -/
def compactPlacement? (input : ByteArray) (e : ElfFile) (hasPhdr : Bool)
    (phnum noteSize requested highEnd fallbackOff : Nat) : Option CachePlacement := do
  let align := max 65536 (max requested (maxPtLoadAlign e.phdrs))
  guard (align &&& (align-1) == 0)
  let file := alignUp input.size align
  let addr := alignUp highEnd align
  guard (file < fallbackOff && file <= input.size + 64*1024*1024 && addr + noteSize < 2^64)
  let c := cachePlacement e hasPhdr phnum file addr 0 noteSize requested
  let staged := {e with header := {e.header with phoff := ⟨file⟩}, phdrs := c.table.phdrs}
  let table ← ProgramTablePlacement.findPlacement e (some align) staged
  let placed := ProgramTablePlacement.realize staged table.val
  guard (e.phdrs.all fun p => p.type == Layout.PhType.PT_PHDR || !hasProgramPayload p ||
    payloadMapping e p == payloadMapping placed p)
  let lo := table.val.offset.val
  let hi := lo + phnum * 56
  let clear := ProgramTablePlacement.clear lo hi
  guard (hi ≤ input.size && clear e.header.phoff.val (e.phdrs.size*56) &&
    clear e.header.shoff.val (e.sections.size*64) &&
    e.phdrs.all (fun h => clear h.offset.val h.filesz.val) &&
    (input.extract lo hi).data.all (· == 0))
  return {c with table := table.val}

/-- Append a cache while retaining the source image and the actual program
    table's file and memory interpretations. The table and note may be separate. -/
def construct (input : ByteArray) (e : ElfFile) (desc : ByteArray)
    (pageSize : Nat) : Except String ByteArray := do
  if pageSize < 4 || pageSize &&& (pageSize - 1) != 0 then
    throw "cache construction requires a power-of-two page size of at least four"
  if (← removalIndex input e).isSome then throw "resolution cache already present"
  let some firstLoad := e.phdrs.find? (fun p => p.type == Layout.PhType.PT_LOAD)
    | throw "cache construction requires a LOAD segment"
  if firstLoad.vaddr.val < firstLoad.offset.val then throw "cache construction requires nonnegative first-LOAD bias"
  let bias := firstLoad.vaddr.val - firstLoad.offset.val
  if bias % pageSize != 0 then throw "cache construction requires a page-aligned first-LOAD bias"
  let maxEnd := e.phdrs.foldl (fun n p =>
    if p.type == Layout.PhType.PT_LOAD then max n (p.vaddr.val + p.memsz.val) else n) 0
  let fallbackOff := alignUp (max input.size (maxEnd - bias)) pageSize
  let phdrCount := (e.phdrs.filter (fun p => p.type == Layout.PhType.PT_PHDR)).size
  if phdrCount > 1 then throw "cache construction requires at most one PT_PHDR"
  let hasPhdr := phdrCount == 1
  let phnum := e.phdrs.size + (if hasPhdr then 2 else 3)
  if phnum >= 65535 || e.sections.size + 1 >= 65280 then throw "cache construction requires extended ELF numbering"
  let payload := writeU32 6 ++ writeU32 desc.size.toUInt32 ++ writeU32 noteType ++
    "NixOS".toUTF8 ++ zeros 3 ++ desc ++ zeros (alignUp desc.size 4 - desc.size)
  let placement ← match compactPlacement? input e hasPhdr phnum payload.size pageSize maxEnd fallbackOff with
    | some c => pure c
    | none => do
      if fallbackOff > input.size + 64*1024*1024 then throw "cache construction requires more than 64 MiB padding"
      pure (cachePlacement e hasPhdr phnum fallbackOff (bias + fallbackOff) (phnum*56) payload.size pageSize)
  let phtOff := placement.table.offset.val
  let noteOff := placement.noteOff
  let loadEnd := noteOff + payload.size
  let some shstr := e.sections[e.header.shstrndx.toNat]? | throw "section name table index out of bounds"
  if shstr.flags != 0 then throw "cache construction requires a nonallocated section name table"
  let names := input.extract shstr.offset.val (shstr.offset.val + shstr.encodedSize)
  let newNames := names ++ sectionName.toUTF8 ++ zeros 1
  let namesOff := loadEnd
  let shoff := alignUp (namesOff + newNames.size) 8
  let endOff := shoff + (e.sections.size + 1) * 64
  if endOff >= 2^64 || placement.noteAddr + payload.size >= 2^64 || desc.size >= 2^32 then
    throw "cache construction exceeds ELF word bounds"
  let mut output := input ++ zeros (endOff - input.size)
  output := splice output 32 (writeU64 phtOff.toUInt64)
  output := splice output 40 (writeU64 shoff.toUInt64)
  output := splice output 56 (writeU16 phnum.toUInt16)
  output := splice output 60 (writeU16 (e.sections.size + 1).toUInt16)
  for (ph, i) in placement.table.phdrs.toList.zipIdx do
    output := splice output (phtOff + i * 56) (ProgramHeader.write ph)
  output := splice output noteOff payload
  output := splice output namesOff newNames
  for i in [:e.sections.size] do
    let mut row := input.extract (e.header.shoff.val + i * 64) (e.header.shoff.val + (i + 1) * 64)
    if i == e.header.shstrndx.toNat then
      row := splice row 24 (writeU64 namesOff.toUInt64)
      row := splice row 32 (writeU64 newNames.size.toUInt64)
    output := splice output (shoff + i * 64) row
  let noteHeader : SectionHeader := {
    name := names.size.toUInt32, type := Layout.ShType.SHT_NOTE, flags := 2,
    addr := ⟨placement.noteAddr⟩, offset := ⟨noteOff⟩, size := ⟨payload.size⟩,
    link := 0, info := 0, addralign := ⟨4⟩, entsize := ⟨0⟩ }
  output := splice output (shoff + e.sections.size * 64) (SectionHeader.write noteHeader)
  let v ← ClassView.view output
  let [note] ← v.runtimeCacheNotes output | throw "constructed cache has no unique runtime note"
  if note.record.pos != noteOff || note.descriptor.bytes output != desc then
    throw "constructed runtime cache disagrees with requested descriptor"
  return output

end Patchelf.Elf.ResolutionCache
