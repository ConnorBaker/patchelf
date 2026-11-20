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

/-- File-backed LOADs map their first and last kernel pages at page boundaries. -/
def pageRangeDisjoint (page lo hi : Nat) (h : ProgramHeader) : Bool :=
  h.memsz.val == 0 ||
    hi ≤ h.vaddr.val / page * page || roundUp (h.vaddr.val+h.memsz.val) page ≤ lo

def pageDisjoint (page lo hi : Nat) (h : ProgramHeader) : Bool :=
  h.type != PhType.PT_LOAD || pageRangeDisjoint page lo hi h

/-- A writable LOAD may become read-only after relocation. Admit writable
    table placements only outside all page-rounded RELRO declarations. -/
def accessStable (rows : Array ProgramHeader) (access : UInt32) (page lo hi : Nat) : Bool :=
  access &&& 2 == 0 || rows.all fun h =>
    h.type != PhType.PT_GNU_RELRO || pageRangeDisjoint page lo hi h

/-- The proposal extends a readable LOAD into unclaimed space in the last
    page it already maps. The old table elects the required permissions.
    The owner has no zero-filled tail and keeps its original flags. A supplied
    in-page displacement delegates ancillary byte agreement to the caller. -/
def proposeTable (rows : Array ProgramHeader) (len base page : Nat) (access : UInt32) (entry : ProgramHeader × Nat) (displacement : Option Nat := none) : Option Placement := do
  let (owner,index) := entry
  guard (owner.type == PhType.PT_LOAD && owner.flags == access && owner.filesz.val != 0 &&
    owner.filesz == owner.memsz && owner.vaddr.val == base + owner.offset.val)
  let endOff := owner.offset.val + owner.filesz.val
  let off := roundUp endOff 8 + displacement.getD 0
  let addr := base + off
  let stop := off + len
  let mappedEnd := owner.vaddr.val + owner.memsz.val
  guard (accessStable rows access page addr (addr+len))
  -- A 4 KiB bound also stays inside any larger supported ELF page.
  guard (addr + len ≤ roundUp mappedEnd 4096 && addr + len ≤ 2^64 && stop ≤ 2^64 &&
    stop - owner.offset.val < 2^64 && owner.paddr.val + (off - owner.offset.val) + len ≤ 2^64)
  guard (rows.zipIdx.all fun (h,i) =>
    clear endOff stop h.offset.val h.filesz.val &&
    (if displacement.isSome && h.type != PhType.PT_LOAD then true
     else clear mappedEnd (addr+len) h.vaddr.val h.memsz.val) &&
    (i == index || pageDisjoint page addr (addr+len) h ||
      -- A later readable LOAD may map the same file bytes in its page prefix.
      -- A suffix can be zero-filled, and a different displacement maps other bytes.
      (h.flags == access && h.filesz.val != 0 && addr + len ≤ h.vaddr.val &&
        h.vaddr.val == base + h.offset.val)))

  let size : ByteSize := ⟨stop - owner.offset.val⟩
  let phdrs := rows.mapIdx fun i h =>
    if h.type == PhType.PT_PHDR then
      { h with
        offset := ⟨off⟩, vaddr := ⟨addr⟩, paddr := ⟨owner.paddr.val + (off-owner.offset.val)⟩
        filesz := ⟨len⟩, memsz := ⟨len⟩ }
    else if i == index then
      { h with filesz := size, memsz := size }
    else h
  return ⟨⟨off⟩,phdrs⟩

def propose (e : ElfFile) (base page : Nat) (access : UInt32) (entry : ProgramHeader × Nat) : Option Placement :=
  proposeTable e.phdrs (e.phdrs.size * phdrSize) base page access entry

def admissible (e : ElfFile) (p : Placement) : Prop :=
  let f := realize e p
  p.phdrs.size = e.phdrs.size ∧ f.headerPhdrDisjoint ∧ f.phdrShdrDisjoint ∧ f.phdrSectionDisjoint ∧
    f.ptInterpAgreement ∧ f.ptDynamicAgreement ∧ f.segmentCongruence

instance (e : ElfFile) (p : Placement) : Decidable (admissible e p) := by
  unfold admissible; dsimp only; infer_instance

/-- A page capable of mapping a source LOAD divides the displacement
    between its virtual address and file offset. The GCD retains every
    supported power-of-two divisor of the candidate page bound. -/
def sourcePageBound (phdrs : Array ProgramHeader) (bound : Nat) : Nat :=
  phdrs.foldl (init := bound) fun n h =>
    if h.type = PhType.PT_LOAD ∧ h.filesz.val ≠ 0 then
      Nat.gcd n ((h.vaddr.val - h.offset.val) + (h.offset.val - h.vaddr.val))
    else n

theorem mapped_page_dvd (phdrs : Array ProgramHeader) (divides : page ∣ bound)
    (maps : ∀ i : Fin phdrs.size, phdrs[i].type = PhType.PT_LOAD → phdrs[i].filesz.val ≠ 0 →
      phdrs[i].vaddr.val % page = phdrs[i].offset.val % page) :
    page ∣ sourcePageBound phdrs bound := by
  apply Array.foldl_induction (fun _ n => page ∣ n) divides
  intro i n ih
  dsimp only
  split
  · rename_i h
    have same := maps i h.1 h.2
    apply Nat.dvd_gcd ih
    exact Nat.dvd_add (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same))
      (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same.symm))
  · exact ih

/-- Source permissions, common image base, and compatible page bound for a
new program table. These depend on the observed old table in either ELF class. -/
def sourceCoordinates (source target : Array ProgramHeader) (oldOff oldEnd : Nat)
    (pageSize? : Option Nat) : Option (Nat × Nat × UInt32) := do
  let base ← programImageBase? target
  -- Newer kernels elect the covering LOAD; older linux-user computes its
  -- AT_PHDR from the file's image base. A shared coordinate serves both.
  let #[oldOwner] := source.filter (fun h => h.type == PhType.PT_LOAD &&
    h.offset.val ≤ oldOff && oldEnd ≤ h.offset.val + h.filesz.val) | none
  -- Repeated growth can place the old table in a writable LOAD. The
  -- proposed owner must retain the same R, RX, or RW permissions.
  guard (oldOwner.flags == 4 || oldOwner.flags == 5 || oldOwner.flags == 6)
  let requested := max 4096 (max (pageSize?.getD 0) (maxPtLoadAlign source))
  let page := sourcePageBound source (2 ^ Nat.log2 requested)
  guard (4096 ≤ page && base % page == 0)
  let oldAddr := oldOwner.vaddr.val + (oldOff - oldOwner.offset.val)
  let oldAddrEnd := oldAddr + (oldEnd - oldOff)
  guard (accessStable source oldOwner.flags page oldAddr oldAddrEnd)
  guard (source.all (fun h => pageDisjoint page oldAddr oldAddrEnd h ||
    (h.flags == oldOwner.flags && h.filesz.val != 0 &&
      h.vaddr.val + oldOff == oldAddr + h.offset.val && oldEnd ≤ h.offset.val+h.filesz.val)))
  return (base, page, oldOwner.flags)

def findPlacement (before : ElfFile) (pageSize? : Option Nat) (e : ElfFile) : Option { p : Placement // admissible e p } := do
  guard (e.header.phoff != before.header.phoff || e.phdrs.size != before.phdrs.size)
  let oldOff := before.header.phoff.val
  let (base, page, access) ← sourceCoordinates before.phdrs e.phdrs oldOff
    (oldOff + before.phdrs.size * phdrSize) pageSize?
  let endOff := e.header.phoff.val + e.phdrs.size * phdrSize
  guard (!e.phdrs.any (fun h => h.type == PhType.PT_LOAD && h.vaddr.val == base + h.offset.val &&
    h.offset.val ≤ e.header.phoff.val && endOff ≤ h.offset.val + h.filesz.val))
  e.phdrs.zipIdx.findSome? fun entry => do
    let p ← propose e base page access entry
    if h : admissible e p then return ⟨p,h⟩ else none

def chosen (before : ElfFile) (pageSize? : Option Nat) (e : ElfFile) : Placement :=
  match findPlacement before pageSize? e with
  | some p => p.val
  | none => ⟨e.header.phoff,e.phdrs⟩

/-- Prefer a single address for both interpretations of the moved table. -/
def place (before : ElfFile) (pageSize? : Option Nat) (e : ElfFile) : ElfFile :=
  realize e (chosen before pageSize? e)

theorem cases_chosen (before : ElfFile) (pageSize? : Option Nat) (e : ElfFile) :
    chosen before pageSize? e = ⟨e.header.phoff,e.phdrs⟩ ∨ admissible e (chosen before pageSize? e) := by
  unfold chosen; split
  · rename_i p _
    exact Or.inr p.property
  · exact Or.inl rfl

theorem valid (h : e.IsValid) : (place before pageSize? e).IsValid := by
  rcases cases_chosen before pageSize? e with eq | ok
  · simpa only [place,eq,realize] using h
  · have counts := h.header_counts
    refine ⟨?_,h.sections_wf,h.strtabs_wf,h.dynamic_wf,h.dynsym_wf,h.content_wf,h.types_distinct,h.names_unique⟩
    exact ⟨counts.1.trans ok.1.symm,counts.2⟩

theorem loadable (h : e.IsLoadable) : (place before pageSize? e).IsLoadable := by
  rcases cases_chosen before pageSize? e with eq | ok
  · simpa only [place,eq,realize] using h
  · obtain ⟨_,_,_,_,interp,dynamic,congruent⟩ := ok
    exact ⟨valid h.toIsValid,h.sections_nonoverlapping,interp,dynamic,congruent⟩

theorem disjoint (h : e.spliceRegionsDisjoint) : (place before pageSize? e).spliceRegionsDisjoint := by
  rcases cases_chosen before pageSize? e with eq | ok
  · simpa only [place,eq,realize] using h
  · obtain ⟨_,header,table,sections,_,_,_⟩ := ok
    exact ⟨h.sections_disjoint,header,h.hdr_shdr_disjoint,table,h.hdr_sec_disjoint,
      sections,h.shdr_sec_disjoint⟩

@[simp] theorem sections (before : ElfFile) (e : ElfFile) : (place before pageSize? e).sections = e.sections := rfl
@[simp] theorem ident (before : ElfFile) (e : ElfFile) : (place before pageSize? e).header.ident = e.header.ident := rfl
@[simp] theorem entry (before : ElfFile) (e : ElfFile) : (place before pageSize? e).header.entry = e.header.entry := rfl
end Patchelf.Elf.ProgramTablePlacement
