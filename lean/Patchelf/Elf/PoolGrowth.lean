module

public import Patchelf.Elf.Encoder

@[expose] public section

namespace Patchelf.Elf.PoolGrowth

open Layout ProgramTablePlacement

deriving instance DecidableEq for ProgramHeader

/-- Keep the owner and its displacement. Only its two extents grow. -/
def coverEnd (e : ElfFile) (i : Fin e.sections.size) (j : Fin e.phdrs.size) : ElfFile :=
  let s := e.sections[i]
  let p := e.phdrs[j]
  let size : ByteSize := ⟨s.offset.val + s.encodedSize - p.offset.val⟩
  { e with phdrs := e.phdrs.set j {p with filesz := size, memsz := size} }

/-- The ordinary validation reader finds a LOAD covering the complete edited pool. -/
theorem covers (e : ElfFile) (i : Fin e.sections.size) (j : Fin e.phdrs.size)
    (load : e.phdrs[j].type = PhType.PT_LOAD)
    (start : e.phdrs[j].offset.val ≤ e.sections[i].offset.val) :
    ElfFile.sectionInSomePtLoad (coverEnd e i j) i i.isLt := by
  right; right; right
  refine ⟨j, by simp [coverEnd], ?_⟩
  simp only [coverEnd, Array.getElem_set_self]
  refine ⟨load, start, ?_⟩
  change e.sections[i].offset.val + e.sections[i].encodedSize ≤ e.phdrs[j].offset.val +
    (e.sections[i].offset.val + e.sections[i].encodedSize - e.phdrs[j].offset.val)
  omega

/-- A file-backed section must leave the active program-header table intact. -/
def clearProgramTable (e : ElfFile) (s : Section) : Bool :=
  clear s.offset.val (s.offset.val + s.encodedSize) e.header.phoff.val (e.phdrs.size * phdrSize)

/-- Grow the pool in its own file-backed LOAD's last page. When its old
position would overwrite the active PHT, or enlarging the initial PHT would overlap live sections,
move just the pool and transport its runtime and symbol references. -/
def extend? (before edited : ElfFile) : Option ElfFile := do
  let i ← before.dynstrIdx
  let old ← before.sections[i]?
  let new ← edited.sections[i]?
  guard (edited.dynstrIdx == some i && old.type == ShType.SHT_STRTAB && new.type == old.type &&
    old.flags &&& ElfFile.SHF_ALLOC != 0 && new.flags == old.flags && old.addr == new.addr &&
    old.offset == new.offset && old.encodedSize != 0 && old.encodedSize < new.encodedSize)
  let start := old.offset.val
  let oldEnd := start + old.encodedSize
  let addr := old.addr.val
  -- One source owner, and the same translation at the elected pool address.
  let #[(owner, index)] := before.phdrs.zipIdx.filter (fun (p,_) =>
    p.type == PhType.PT_LOAD && p.offset.val ≤ start && oldEnd ≤ p.offset.val + p.filesz.val) | none
  let endFile := owner.offset.val + owner.filesz.val
  let endAddr := owner.vaddr.val + owner.memsz.val
  let moving := oldEnd != endFile
  if moving then
    -- GNU strip writes a relocated PHT back after the ELF header. When another row
    -- there would cover a live section, prefer retaining the original PHT.
    let tableEnd := before.header.phoff.val + before.phdrs.size * phdrSize
    guard (!clearProgramTable edited new || (before.header.phoff.val == ehdrSize && !layoutAlreadyValid edited &&
      before.sections.any (fun s => !clear tableEnd (tableEnd + phdrSize) s.offset.val s.encodedSize)))
    guard (clear start oldEnd 0 ehdrSize && clear start oldEnd before.header.phoff.val (before.phdrs.size * phdrSize) &&
      clear start oldEnd before.header.shoff.val (before.sections.size * Layout.shdrSize) &&
      before.sections.zipIdx.all (fun (s,j) => j == i ||
        (clear start oldEnd s.offset.val s.encodedSize &&
          (s.flags &&& ElfFile.SHF_ALLOC == 0 || clear addr (addr+old.encodedSize) s.addr.val s.shdrSize))) &&
      before.phdrs.zipIdx.all fun (p,j) => j == index ||
        (clear start oldEnd p.offset.val p.filesz.val &&
         clear addr (addr+old.encodedSize) p.vaddr.val p.memsz.val))
  let dest := if moving then roundUp endFile (max 1 new.addralign.val) else start
  let destAddr := owner.vaddr.val + (dest - owner.offset.val)
  let newEnd := dest + new.encodedSize
  let newAddrEnd := destAddr + new.encodedSize
  -- The source pool and its relocated bytes share the same mapped page and
  -- the same effective permissions, including page-rounded GNU_RELRO.
  guard (!moving || addr / 4096 == destAddr / 4096)
  guard (owner.filesz == owner.memsz && owner.flags &&& 4 != 0 &&
    addr == owner.vaddr.val + (start - owner.offset.val) &&
    destAddr % (max 1 new.addralign.val) == 0 &&
    newAddrEnd ≤ roundUp endAddr 4096 && newAddrEnd ≤ 2^64 && newEnd < 2^64 &&
    owner.paddr.val + (newEnd - owner.offset.val) ≤ 2^64)
  guard (before.phdrs = edited.phdrs)
  let page := sourcePageBound before.phdrs 65536
  guard (4096 ≤ page && before.phdrs.zipIdx.all fun (p,j) =>
    j == index || (clear endFile newEnd p.offset.val p.filesz.val &&
      clear endAddr newAddrEnd p.vaddr.val p.memsz.val && pageDisjoint page endAddr newAddrEnd p))
  guard (clear endFile newEnd 0 ehdrSize &&
    clear endFile newEnd edited.header.phoff.val (edited.phdrs.size * phdrSize) &&
    clear endFile newEnd edited.header.shoff.val (edited.sections.size * Layout.shdrSize) &&
    edited.sections.zipIdx.all fun (s,j) => j == i ||
      (clear endFile newEnd s.offset.val s.encodedSize &&
        (s.flags &&& ElfFile.SHF_ALLOC == 0 || clear endAddr newAddrEnd s.addr.val s.shdrSize)))
  let placed := if moving then
    {edited with sections := edited.sections.set! i {new with offset := ⟨dest⟩, addr := ⟨destAddr⟩}}
    else edited
  guard (layoutAlreadyValid placed)
  if hi : i < placed.sections.size then
    if hj : index < placed.phdrs.size then
      let covered := coverEnd placed ⟨i,hi⟩ ⟨index,hj⟩
      if !moving then return covered
      let k ← covered.dynamicIdx
      let rows ← covered.dynamic
      guard (rows.any (fun r => r.tag == .strtab) &&
        rows.all (fun r => r.tag != .strtab || r.value.toNat == old.addr.val))
      let runtime := rows.map fun r => if r.tag == .strtab then syncDtAddrEntry covered r else r
      return RelocateSymbols.apply before (covered.updateSectionContent k (.dynamic runtime))
    else none
  else none

end Patchelf.Elf.PoolGrowth

namespace Patchelf.Elf

/-- File contents and virtual addresses must come from the same LOAD.
A LOAD covering the file bytes at a different displacement does not supply them. -/
def mapsSection (e : ElfFile) (s : Section) : Bool :=
  e.phdrs.any fun p => p.type == Layout.PhType.PT_LOAD && p.offset.val ≤ s.offset.val &&
    p.vaddr.val + s.offset.val == s.addr.val + p.offset.val &&
    s.offset.val + s.encodedSize ≤ p.offset.val + p.filesz.val &&
    s.addr.val + s.encodedSize ≤ p.vaddr.val + p.memsz.val

/-- A growing DYNAMIC can still fit its original LOAD. Its coextensive
    program declaration must cover the full edited table, including DT_NULL. -/
def coverDynamicGrowth? (source : ByteArray) (before edited : ElfFile) : Option ElfFile := do
  let i ← before.dynamicIdx
  let old ← before.sections[i]?
  let new ← edited.sections[i]?
  let shPos := before.header.shoff.val + i * Layout.shdrSize
  let sh := Decode.decodeShdr source shPos
  guard (shPos + Layout.shdrSize ≤ source.size && sh.size.val == old.encodedSize &&
    edited.dynamicIdx == some i && old.offset == new.offset && old.addr == new.addr &&
    old.encodedSize < new.encodedSize && mapsSection before new && layoutAlreadyValid edited &&
    PoolGrowth.clearProgramTable before new && Layout.ehdrSize ≤ new.offset.val)
  let endPos := new.offset.val + new.encodedSize
  guard (endPos ≤ source.size && new.writeContent.extract old.encodedSize new.encodedSize ==
    source.extract (old.offset.val + old.encodedSize) endPos)
  let [(p,j)] := (before.phdrs.zipIdx.filter (fun (p,_) => p.type == Layout.PhType.PT_DYNAMIC)).toList | none
  guard (edited.phdrs[j]? == some p && p.offset == old.offset && p.vaddr == old.addr &&
    p.filesz.val == old.encodedSize && p.memsz == p.filesz)
  return {edited with phdrs := edited.phdrs.set! j (phdrWithOffsetSize p new.offset.val new.encodedSize)}

/-- Existing file coverage can be lost without any section collision. Include
these grown data sections in the same placement as collision-elected sections. -/
def lostMappings (before edited : ElfFile) : Option (Array Bool) :=
  let lost := edited.sections.mapIdx fun i new =>
    (before.sections[i]?).any fun old =>
      old.flags &&& (ElfFile.SHF_ALLOC ||| 4) == ElfFile.SHF_ALLOC && old.flags == new.flags &&
      old.offset == new.offset && old.addr == new.addr && old.type == new.type &&
      old.encodedSize != 0 && old.encodedSize < new.encodedSize &&
      mapsSection before old && (!mapsSection edited new ||
        (PoolGrowth.clearProgramTable before old && !PoolGrowth.clearProgramTable edited new))
  if lost.any id then some lost else none

/-- A path edit keeps the runtime's original relocation table. When its
unique source section moves, transport the pointer by its displacement in
that section. Program-only tables keep their original virtual address. -/
def placedAddress (before after : ElfFile) (r : DynEntry) : DynEntry := Id.run do
  if !(r.tag == .jmprel || r.tag == .rela || r.tag == .rel || r.tag.encode == 36) then return syncDtAddrEntry after r
  let addr := r.value.toNat
  let owners := before.sections.zipIdx.filter fun (s,_) =>
    s.flags &&& ElfFile.SHF_ALLOC != 0 && s.addr.val ≤ addr && addr < s.addr.val+s.encodedSize &&
    mapsSection before s
  let #[(old,i)] := owners | return r
  let some target := after.sections[i]? | return r
  if old.addr == target.addr then return r
  return {r with value := (target.addr.val + (addr-old.addr.val)).toUInt64}

/-- Choose a readable program table for an edit with a known section-growth mask. -/
def encodeWithTable (pageSize? : Option Nat) (e : ElfFile) (growth : Option (Array Bool))
    (sync : ElfFile → ElfFile := fun f => syncDtAddrTagsInFile f) : ByteArray :=
  let input := syncDtStrszInFile e
  let prepare := fun shared => prepLayoutForEncodeWith pageSize? input growth sync shared
  let compact := prepare false
  -- Retain a successful compact table and its permissions before considering
  -- additional physical padding to accommodate an image-base loader.
  let table := if compact.header.phoff == input.header.phoff then compact else Id.run do
    let align := max (pageSize?.getD 0) (maxPtLoadAlign input.phdrs)
    let some base := relocatedTableBase? input align (currentFileEnd input) (maxPtLoadVaddrEnd input.phdrs)
      | return compact
    let pos := compact.header.phoff.val
    let stop := pos + compact.phdrs.size * Layout.phdrSize
    if compact.phdrs.any (fun h => h.type == Layout.PhType.PT_LOAD && h.flags &&& 4 != 0 &&
        h.vaddr.val == base + h.offset.val && h.offset.val ≤ pos && stop ≤ h.offset.val + h.filesz.val)
      then return compact
    return prepare true
  encodeBody table

/-- Realize a dynamic-string edit with the original section-to-segment associations. -/
def encodeEditWith (pageSize? : Option Nat) (before edited : ElfFile) (source : Option ByteArray := none) : ByteArray :=
  let placed := (PoolGrowth.extend? before edited).getD edited
  let placed := (source.bind (coverDynamicGrowth? · before placed)).getD placed
  encodeWithTable pageSize? placed (lostMappings before placed)
    (fun target => syncDtAddrTagsInFile target (placedAddress before target))

end Patchelf.Elf
