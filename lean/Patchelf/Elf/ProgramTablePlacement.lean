module
public import Patchelf.Elf.GrowEOF
@[expose] public section
namespace Patchelf.Elf.ProgramTablePlacement
open Layout

structure Placement where
  offset : FileOffset
  phdrs : Array ProgramHeader

def realize (e : ElfFile) (p : Placement) : ElfFile :=
  { e with header := { e.header with phoff := p.offset }, phdrs := p.phdrs }

def clear (start stop addr size : Nat) : Bool :=
  size == 0 || stop ≤ addr || addr + size ≤ start

/-- The proposal extends a readable LOAD into unclaimed space in the last
    page it already maps. In particular, zero-filled BSS is never consumed. -/
def propose (e : ElfFile) (base page : Nat) (entry : ProgramHeader × Nat) : Option Placement := do
  let (owner,index) := entry
  guard (owner.type == PhType.PT_LOAD && owner.flags == 4 && owner.filesz.val != 0 &&
    owner.filesz == owner.memsz && owner.vaddr.val == base + owner.offset.val)
  let endOff := owner.offset.val + owner.filesz.val
  let off := roundUp endOff 8
  let addr := base + off
  let len := e.phdrs.size * phdrSize
  let stop := off + len
  let mappedEnd := owner.vaddr.val + owner.memsz.val
  -- A 4 KiB bound also stays inside any larger supported ELF page.
  guard (addr + len ≤ roundUp mappedEnd 4096 && addr + len ≤ 2^64 && stop ≤ 2^64 &&
    stop - owner.offset.val < 2^64 && owner.paddr.val + (off - owner.offset.val) + len ≤ 2^64)
  guard (e.phdrs.zipIdx.all fun (h,i) =>
    clear endOff stop h.offset.val h.filesz.val && clear mappedEnd (addr+len) h.vaddr.val h.memsz.val &&
    (i == index || h.type != PhType.PT_LOAD || h.memsz.val == 0 ||
      addr + len ≤ h.vaddr.val / page * page || roundUp (h.vaddr.val+h.memsz.val) page ≤ addr ||
      -- A later readable LOAD may map the same file bytes in its page prefix.
      -- A suffix can be zero-filled, and a different displacement maps other bytes.
      ((h.flags &&& 4) != 0 && h.filesz.val != 0 && addr + len ≤ h.vaddr.val &&
        h.vaddr.val == base + h.offset.val)))

  let size : ByteSize := ⟨stop - owner.offset.val⟩
  let phdrs := e.phdrs.mapIdx fun i h =>
    if h.type == PhType.PT_PHDR then
      { h with
        offset := ⟨off⟩, vaddr := ⟨addr⟩, paddr := ⟨owner.paddr.val + (off-owner.offset.val)⟩
        filesz := ⟨len⟩, memsz := ⟨len⟩ }
    else if i == index then
      { h with filesz := size, memsz := size }
    else h
  return ⟨⟨off⟩,phdrs⟩

def admissible (e : ElfFile) (p : Placement) : Prop :=
  let f := realize e p
  p.phdrs.size = e.phdrs.size ∧ f.headerPhdrDisjoint ∧ f.phdrShdrDisjoint ∧ f.phdrSectionDisjoint ∧
    f.ptInterpAgreement ∧ f.ptDynamicAgreement ∧ f.segmentCongruence

instance (e : ElfFile) (p : Placement) : Decidable (admissible e p) := by
  unfold admissible; dsimp only; infer_instance

def findPlacement (oldOff : FileOffset) (pageSize? : Option Nat) (e : ElfFile) : Option { p : Placement // admissible e p } := do
  guard (e.header.phoff != oldOff)
  let first ← e.phdrs.find? (fun h => h.type == PhType.PT_LOAD)
  guard (first.offset.val == 0 && e.phdrs.all (fun h => h.type != PhType.PT_LOAD || first.vaddr.val ≤ h.vaddr.val))
  -- Newer kernels elect the covering LOAD; older linux-user computes its
  -- AT_PHDR from the file's image base. A shared coordinate serves both.
  let endOff := e.header.phoff.val + e.phdrs.size * phdrSize
  guard (!e.phdrs.any (fun h => h.type == PhType.PT_LOAD && h.vaddr.val == first.vaddr.val + h.offset.val &&
    h.offset.val ≤ e.header.phoff.val && endOff ≤ h.offset.val + h.filesz.val))
  let page := max 4096 (max (pageSize?.getD 0) (maxPtLoadAlign e.phdrs))
  guard (first.vaddr.val % page == 0)
  e.phdrs.zipIdx.findSome? fun entry => do
    let p ← propose e first.vaddr.val page entry
    if h : admissible e p then return ⟨p,h⟩ else none

def chosen (oldOff : FileOffset) (pageSize? : Option Nat) (e : ElfFile) : Placement :=
  match findPlacement oldOff pageSize? e with
  | some p => p.val
  | none => ⟨e.header.phoff,e.phdrs⟩

/-- Prefer a single address for both interpretations of the moved table. -/
def place (oldOff : FileOffset) (pageSize? : Option Nat) (e : ElfFile) : ElfFile :=
  realize e (chosen oldOff pageSize? e)

theorem cases_chosen (oldOff : FileOffset) (pageSize? : Option Nat) (e : ElfFile) :
    chosen oldOff pageSize? e = ⟨e.header.phoff,e.phdrs⟩ ∨ admissible e (chosen oldOff pageSize? e) := by
  unfold chosen; split
  · rename_i p _
    exact Or.inr p.property
  · exact Or.inl rfl

theorem valid (h : e.IsValid) : (place oldOff pageSize? e).IsValid := by
  rcases cases_chosen oldOff pageSize? e with eq | ok
  · simpa only [place,eq,realize] using h
  · have counts := h.header_counts
    refine ⟨?_,h.sections_wf,h.strtabs_wf,h.dynamic_wf,h.dynsym_wf,h.content_wf,h.types_distinct,h.names_unique⟩
    exact ⟨counts.1.trans ok.1.symm,counts.2⟩

theorem loadable (h : e.IsLoadable) : (place oldOff pageSize? e).IsLoadable := by
  rcases cases_chosen oldOff pageSize? e with eq | ok
  · simpa only [place,eq,realize] using h
  · obtain ⟨_,_,_,_,interp,dynamic,congruent⟩ := ok
    exact ⟨valid h.toIsValid,h.sections_nonoverlapping,interp,dynamic,congruent⟩

theorem disjoint (h : e.spliceRegionsDisjoint) : (place oldOff pageSize? e).spliceRegionsDisjoint := by
  rcases cases_chosen oldOff pageSize? e with eq | ok
  · simpa only [place,eq,realize] using h
  · obtain ⟨_,header,table,sections,_,_,_⟩ := ok
    exact ⟨h.sections_disjoint,header,h.hdr_shdr_disjoint,table,h.hdr_sec_disjoint,
      sections,h.shdr_sec_disjoint⟩

@[simp] theorem sections (oldOff : FileOffset) (e : ElfFile) : (place oldOff pageSize? e).sections = e.sections := rfl
@[simp] theorem ident (oldOff : FileOffset) (e : ElfFile) : (place oldOff pageSize? e).header.ident = e.header.ident := rfl
@[simp] theorem entry (oldOff : FileOffset) (e : ElfFile) : (place oldOff pageSize? e).header.entry = e.header.entry := rfl
end Patchelf.Elf.ProgramTablePlacement
