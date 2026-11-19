/- Persistent NixOS loader resolution-cache note support (ELF64 little endian).
   This note is part of the output file, not an implementation-side cache. -/
module

public import Patchelf.Elf.Parser
public import Patchelf.Elf.Splice
public import Patchelf.Elf.Writer

@[expose] public section

namespace Patchelf.Elf.ResolutionCache

open Patchelf.Elf.Reader Patchelf.Elf.Writer Patchelf.Elf.Encoder

def sectionName : String := ".note.nixos.ldcache"
def noteType : UInt32 := 0x63a86cb6

/-- Read the descriptor of the named cache section. Upstream's idempotence
    check accepts any bounded note header/name when its descriptor agrees. -/
def descriptor (input : ByteArray) (e : ElfFile) : Option ByteArray := do
  let i ← e.findIdxByName sectionName.toUTF8
  let noteSection ← e.sections[i]?
  let off := noteSection.offset.val
  let size := noteSection.encodedSize
  if off + size > input.size || size < 12 then none else do
    let namesz := (readU32 input off).toNat
    let descsz := (readU32 input (off + 4)).toNat
    let paddedName := ((namesz + 3) / 4) * 4
    if 12 + paddedName + descsz > size then none
    else some (input.extract (off + 12 + paddedName) (off + 12 + paddedName + descsz))

/-- Remove the persistent cache and scrub its old note bytes. Work from raw
    table rows so unrelated fields, including bytes after DT_NULL, survive.
    Section links and relocation target indices follow the removed section.
    Header/table writes remain at their source positions; no ELF code moves. -/
def removeWithProgramMap (input : ByteArray) (e : ElfFile) :
    Except String (ByteArray × (Nat → Except String Nat)) := do
  let some noteIdx := e.findIdxByName sectionName.toUTF8 | return (input, pure)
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
  let mut phdrs : Array ByteArray := #[]
  let mut indices : Array (Option Nat) := #[]
  for i in [:e.phdrs.size] do
    let row := input.extract (phoff + i * 56) (phoff + (i + 1) * 56)
    let kind := readU32 row 0
    if (kind == 1 || kind == 4) && (readU64 row 8).toNat == noteOff &&
        (readU64 row 32).toNat == noteSize then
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
  let adjust (index : UInt32) : UInt32 :=
    if index.toNat == noteIdx then 0
    else if index.toNat > noteIdx then index - 1 else index
  let mut destination := 0
  for i in [:e.sections.size] do
    if i == noteIdx then continue
    let mut row := input.extract (shoff + i * 64) (shoff + (i + 1) * 64)
    row := splice row 40 (writeU32 (adjust (readU32 row 40)))
    if readU32 row 4 == 4 || readU32 row 4 == 9 then
      row := splice row 44 (writeU32 (adjust (readU32 row 44)))
    output := splice output (shoff + destination * 64) row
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
  return (output, fun i => do
    let some idx := indices[i]? | throw "retained program record index out of bounds"
    let some index := idx | throw "cache invalidation conflicts with a retained program payload"
    return index)

def remove (input : ByteArray) (e : ElfFile) : Except String ByteArray :=
  Prod.fst <$> removeWithProgramMap input e

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
def alignUp (n alignment : Nat) : Nat := ((n + alignment - 1) / alignment) * alignment

/-- Append a cache without moving existing code/data. A fresh read-only LOAD
    contains the relocated PHT and note. Its address uses the original first
    LOAD bias, so the ELF-header-derived AT_PHDR names the actual mapped PHT.
    Nonallocated section names and the section table move outside this LOAD.
    Nonnegative first-LOAD bias and at most 64 MiB padding are realization
    restrictions, not universal ELF validity. -/
def construct (input : ByteArray) (e : ElfFile) (desc : ByteArray)
    (pageSize : Nat) : Except String ByteArray := do
  if pageSize < 4 || pageSize &&& (pageSize - 1) != 0 then
    throw "cache construction requires a power-of-two page size of at least four"
  if (e.findIdxByName sectionName.toUTF8).isSome then throw "resolution cache already present"
  let some firstLoad := e.phdrs.find? (fun p => p.type == Layout.PhType.PT_LOAD)
    | throw "cache construction requires a LOAD segment"
  if firstLoad.vaddr.val < firstLoad.offset.val then throw "cache construction requires nonnegative first-LOAD bias"
  let bias := firstLoad.vaddr.val - firstLoad.offset.val
  if bias % pageSize != 0 then throw "cache construction requires a page-aligned first-LOAD bias"
  let maxEnd := e.phdrs.foldl (fun n p =>
    if p.type == Layout.PhType.PT_LOAD then max n (p.vaddr.val + p.memsz.val) else n) 0
  let phtOff := alignUp (max input.size (maxEnd - bias)) pageSize
  if phtOff > input.size + 64 * 1024 * 1024 then throw "cache construction requires more than 64 MiB padding"
  let phdrCount := (e.phdrs.filter (fun p => p.type == Layout.PhType.PT_PHDR)).size
  if phdrCount > 1 then throw "cache construction requires at most one PT_PHDR"
  let hasPhdr := phdrCount == 1
  let phnum := e.phdrs.size + (if hasPhdr then 2 else 3)
  if phnum >= 65535 || e.sections.size + 1 >= 65280 then throw "cache construction requires extended ELF numbering"
  let noteOff := alignUp (phtOff + phnum * 56) 4
  let payload := writeU32 6 ++ writeU32 desc.size.toUInt32 ++ writeU32 noteType ++
    "NixOS".toUTF8 ++ zeros 3 ++ desc ++ zeros (alignUp desc.size 4 - desc.size)
  let loadEnd := noteOff + payload.size
  let some shstr := e.sections[e.header.shstrndx.toNat]? | throw "section name table index out of bounds"
  if shstr.flags != 0 then throw "cache construction requires a nonallocated section name table"
  let names := input.extract shstr.offset.val (shstr.offset.val + shstr.encodedSize)
  let newNames := names ++ sectionName.toUTF8 ++ zeros 1
  let namesOff := loadEnd
  let shoff := alignUp (namesOff + newNames.size) 8
  let endOff := shoff + (e.sections.size + 1) * 64
  if endOff >= 2^64 || bias + loadEnd >= 2^64 || desc.size >= 2^32 then
    throw "cache construction exceeds ELF word bounds"
  let phdr : ProgramHeader := {
    type := Layout.PhType.PT_PHDR, flags := 4, offset := ⟨phtOff⟩,
    vaddr := ⟨bias + phtOff⟩, paddr := ⟨bias + phtOff⟩,
    filesz := ⟨phnum * 56⟩, memsz := ⟨phnum * 56⟩, align := ⟨8⟩ }
  let mut phdrs := e.phdrs.map fun p => if p.type == Layout.PhType.PT_PHDR then phdr else p
  if !hasPhdr then phdrs := #[phdr] ++ phdrs
  phdrs := phdrs.push {
    type := Layout.PhType.PT_LOAD, flags := 4, offset := ⟨phtOff⟩,
    vaddr := ⟨bias + phtOff⟩, paddr := ⟨bias + phtOff⟩,
    filesz := ⟨loadEnd - phtOff⟩, memsz := ⟨loadEnd - phtOff⟩, align := ⟨pageSize⟩ }
  phdrs := phdrs.push {
    type := Layout.PhType.PT_NOTE, flags := 4, offset := ⟨noteOff⟩,
    vaddr := ⟨bias + noteOff⟩, paddr := ⟨bias + noteOff⟩,
    filesz := ⟨payload.size⟩, memsz := ⟨payload.size⟩, align := ⟨4⟩ }
  let mut output := input ++ zeros (endOff - input.size)
  output := splice output 32 (writeU64 phtOff.toUInt64)
  output := splice output 40 (writeU64 shoff.toUInt64)
  output := splice output 56 (writeU16 phnum.toUInt16)
  output := splice output 60 (writeU16 (e.sections.size + 1).toUInt16)
  for (ph, i) in phdrs.toList.zipIdx do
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
    addr := ⟨bias + noteOff⟩, offset := ⟨noteOff⟩, size := ⟨payload.size⟩,
    link := 0, info := 0, addralign := ⟨4⟩, entsize := ⟨0⟩ }
  return splice output (shoff + e.sections.size * 64) (SectionHeader.write noteHeader)

end Patchelf.Elf.ResolutionCache
