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

/-- Extend the source pool's own file-backed LOAD into its existing last page.
All section coordinates, LOAD permissions, and segment zero-fill extents stay fixed.
Other layouts continue through the ordinary placement pass. -/
def extend? (before edited : ElfFile) : Option ElfFile := do
  let i ← before.dynstrIdx
  let old ← before.sections[i]?
  let new ← edited.sections[i]?
  guard (edited.dynstrIdx == some i && old.type == ShType.SHT_STRTAB && new.type == old.type &&
    old.flags &&& ElfFile.SHF_ALLOC != 0 && new.flags == old.flags && old.addr == new.addr &&
    old.offset == new.offset && old.encodedSize != 0 && old.encodedSize < new.encodedSize)
  let start := old.offset.val
  let oldEnd := start + old.encodedSize
  let newEnd := start + new.encodedSize
  let addr := old.addr.val
  let oldAddrEnd := addr + old.encodedSize
  let newAddrEnd := addr + new.encodedSize
  -- One source owner, and the same translation at the elected pool address.
  let #[(owner, index)] := before.phdrs.zipIdx.filter (fun (p,_) =>
    p.type == PhType.PT_LOAD && p.offset.val ≤ start && oldEnd ≤ p.offset.val + p.filesz.val) | none
  guard (oldEnd == owner.offset.val + owner.filesz.val && owner.filesz == owner.memsz &&
    owner.flags &&& 4 != 0 && addr == owner.vaddr.val + (start - owner.offset.val) &&
    newAddrEnd ≤ roundUp oldAddrEnd 4096 && newAddrEnd ≤ 2^64 && newEnd < 2^64 &&
    owner.paddr.val + (newEnd - owner.offset.val) ≤ 2^64)
  guard (before.phdrs = edited.phdrs)
  let page := sourcePageBound before.phdrs 65536
  guard (4096 ≤ page && before.phdrs.zipIdx.all fun (p,j) =>
    j == index || (clear oldEnd newEnd p.offset.val p.filesz.val &&
      clear oldAddrEnd newAddrEnd p.vaddr.val p.memsz.val && pageDisjoint page oldAddrEnd newAddrEnd p))
  guard (clear oldEnd newEnd 0 ehdrSize &&
    clear oldEnd newEnd edited.header.phoff.val (edited.phdrs.size * phdrSize) &&
    clear oldEnd newEnd edited.header.shoff.val (edited.sections.size * Layout.shdrSize) &&
    edited.sections.zipIdx.all fun (s,j) => j == i ||
      (clear oldEnd newEnd s.offset.val s.encodedSize &&
        (s.flags &&& ElfFile.SHF_ALLOC == 0 || clear oldAddrEnd newAddrEnd s.addr.val s.shdrSize)))
  guard (layoutAlreadyValid edited)
  if hi : i < edited.sections.size then
    if hj : index < edited.phdrs.size then return coverEnd edited ⟨i,hi⟩ ⟨index,hj⟩
    else none
  else none

end Patchelf.Elf.PoolGrowth

namespace Patchelf.Elf

/-- Realize an edit while its source section-to-segment associations are available. -/
def encodeEditWith (pageSize? : Option Nat) (before edited : ElfFile) : ByteArray :=
  encodeWith pageSize? ((PoolGrowth.extend? before edited).getD edited)

end Patchelf.Elf
