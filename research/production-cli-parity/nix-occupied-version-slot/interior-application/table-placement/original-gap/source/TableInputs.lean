import Patchelf.CLI
open Patchelf.Elf Patchelf.CLI
namespace Patchelf.Research.TablePlacement

def spanHits (start stop offset width : Nat) := width != 0 && offset < stop && start < offset+width
def owns (p : ProgramHeader) (s : Section) := s.encodedSize != 0 &&
  p.offset.val ≤ s.offset.val && s.offset.val+s.encodedSize ≤ p.offset.val+p.filesz.val

structure Bounds (e : ElfFile) where
  phdr : ProgramHeader
  elected : e.phdrs.filter (·.type == Layout.PhType.PT_PHDR) = #[phdr]
  table : (phdr.offset != e.header.phoff || phdr.filesz.val != e.phdrs.size*Layout.phdrSize ||
    phdr.memsz != phdr.filesz || phdr.paddr.val != phdr.vaddr.val) = false

def Bounds.width (_ : Bounds e) := (e.phdrs.size+1)*Layout.phdrSize
def Bounds.hits (b : Bounds e) := spanHits b.phdr.offset.val (b.phdr.offset.val+b.width)
def Bounds.notes (b : Bounds e) := e.phdrs.filter fun p => pathNoteProgram p &&
  b.hits p.offset.val p.filesz.val
def Bounds.section (b : Bounds e) (s : Section) := b.hits s.offset.val s.encodedSize || b.notes.any (owns · s)
def Bounds.growth (b : Bounds e) (edited : ElfFile) := edited.sections.mapIdx fun i s =>
  e.dynstrIdx == some i || b.hits s.offset.val s.encodedSize || b.notes.any (owns · s)
def Bounds.grown (b : Bounds e) (page : Option Nat) (edited : ElfFile) :=
  growEOFWith page (syncDtStrszInFile edited) (some (b.growth edited)) true
def Bounds.rows (b : Bounds e) (page : Option Nat) (edited : ElfFile) :=
  retargetPtPhdr (b.grown page edited).phdrs b.phdr.offset.val b.phdr.vaddr.val b.width

def overlap (p : ProgramHeader) (s : Section) := p.filesz.val != 0 &&
  p.offset.val < s.offset.val+s.encodedSize && s.offset.val < p.offset.val+p.filesz.val &&
  p.type != Layout.PhType.PT_LOAD
def Bounds.allowed (_ : Bounds e) (s : Section) (i : Nat) (p : ProgramHeader) :=
  (some i == e.interpIdx && p.type == Layout.PhType.PT_INTERP) ||
  (pathNoteProgram p && owns p s && p.paddr.val == p.vaddr.val &&
    p.vaddr.val+s.offset.val == s.addr.val+p.offset.val)
def Bounds.load (b : Bounds e) (p : ProgramHeader) :=
  p.type == Layout.PhType.PT_LOAD && p.flags &&& 4 != 0 &&
  p.offset.val ≤ b.phdr.offset.val && b.phdr.offset.val+b.width ≤ p.offset.val+p.filesz.val &&
  p.vaddr.val+b.phdr.offset.val == b.phdr.vaddr.val+p.offset.val &&
  b.phdr.vaddr.val+b.width ≤ p.vaddr.val+p.memsz.val

def firstNote (e : ElfFile) (p : ProgramHeader) := e.sections.zipIdx.find? fun (s,_) =>
  owns p s && s.offset == p.offset
def translated (p : ProgramHeader) (s : Section) : ProgramHeader :=
  {p with offset := s.offset, vaddr := s.addr, paddr := ⟨s.addr.val⟩}
def Bounds.skip (b : Bounds e) (edited : ElfFile) (p : ProgramHeader) :=
  !pathNoteProgram p || !(e.sections.zipIdx.any fun (s,i) => owns p s && (b.growth edited)[i]?.getD false)

def Bounds.target (b : Bounds e) (page : Option Nat) (edited : ElfFile) (p : ProgramHeader) :=
  if b.skip edited p then p else
    ((firstNote e p).bind (fun (_,i) => (b.grown page edited).sections[i]?)).elim p (translated p)

structure TableResources (page : Option Nat) (e edited : ElfFile) where
  bounds : Bounds e
  backed : e.phdrs.any bounds.load = true
  interp : ∀ a ∈ e.sections.zipIdx, bounds.section a.1 = true → (some a.2 == e.interpIdx) = true →
    ∃ ip, e.phdrs.filter (·.type == Layout.PhType.PT_INTERP) = #[ip] ∧
      (ip.offset == a.1.offset && ip.vaddr == a.1.addr && ip.filesz.val == a.1.encodedSize &&
        ip.paddr.val == ip.vaddr.val) = true
  other : ∀ a ∈ e.sections.zipIdx, bounds.section a.1 = true → (some a.2 == e.interpIdx) = false →
    (a.1.type == Layout.ShType.SHT_NOTE && bounds.notes.any (owns · a.1)) = true
  owners : ∀ a ∈ e.sections.zipIdx, bounds.section a.1 = true →
    ∀ p ∈ e.phdrs, overlap p a.1 = true → bounds.allowed a.1 a.2 p = true
  extra : (bounds.grown page edited).phdrs.size = e.phdrs.size+1
  unmoved : ∀ a ∈ e.sections.zipIdx, ((bounds.growth edited)[a.2]?.getD false) = false →
    ∃ s, (bounds.grown page edited).sections[a.2]? = some s ∧ (s.offset == a.1.offset && s.addr == a.1.addr) = true
  groups : ∀ p ∈ bounds.rows page edited, bounds.skip edited p = false →
    ∃ a first, firstNote e p = some a ∧ (bounds.grown page edited).sections[a.2]? = some first ∧
      ∀ x ∈ e.sections.zipIdx, owns p x.1 = true →
      ∃ s, (bounds.grown page edited).sections[x.2]? = some s ∧
        (first.offset.val+(x.1.offset.val-p.offset.val) != s.offset.val ||
         first.addr.val+(x.1.offset.val-p.offset.val) != s.addr.val) = false

def TableResources.placed (r : TableResources page e edited) :=
  let b := r.bounds
  let grown := b.grown page edited
  let backed := {grown with
    header := {grown.header with phoff := e.header.phoff}
    phdrs := (b.rows page edited).map (b.target page edited)}
  RelocateSymbols.apply (syncDtStrszInFile edited) (syncDtAddrTagsInFile backed (placedAddress e backed))

end Patchelf.Research.TablePlacement
