import Tables
open Patchelf.Elf Patchelf.Elf.Encoder Patchelf.Elf.Writer Patchelf.Elf.ClassView
namespace FirstStage

abbrev little : Format := ⟨true,false⟩
def headerWord (e : ElfFile) := little.field e.header.write little.header 0
def plannedPrograms (e : ElfFile) (f : Format) (base : Nat) :=
  f.field (writeArray ProgramHeader.write e.phdrs) f.program (base-e.header.phoff.val)
def plannedSections (e : ElfFile) (f : Format) (base : Nat) :=
  f.field (writeArray SectionHeader.write (e.sections.map toShdr)) f.sectionTable (base-e.header.shoff.val)
def sectionAt (e : ElfFile) :=
  sectionRow little (plannedSections e) e.header.shoff.val Layout.shdrSize

/-- These are field constraints and legal source-plan indices. No call to
    view, viewTables or firstPathMeaning appears in this qualifier. -/
structure ElectedGeometry (e : ElfFile) : Prop extends HeaderGeometry e where
  headerFits : little.header.size ≤ e.header.write.size
  type : headerWord e .kind = 2 ∨ headerWord e .kind = 3
  names : headerWord e .shstrndx < e.sections.size
  version : headerWord e .version = 1
  ehsize : headerWord e .ehsize = little.header.size
  windows : ∀ i < e.sections.size, (sectionAt e i).kind = 8 ∨ (sectionAt e i).file.within (encodedFileSize e) = true
  strings : let sections := rows e.sections.size (sectionAt e)
            let ns := headerWord e .shstrndx
            ∀ i (hi : i < sections.size), 0 < i → sections[i].name ≠ 0 →
              sections[i].name < (if ns == 0 then 0 else ((sections[ns]?).map (·.file.len)).getD 0)

def electedView (e : ElfFile) : View :=
  ⟨little,headerWord e .kind,headerWord e .shstrndx,⟨0,little.header.size⟩,
    ⟨e.header.phoff.val,e.phdrs.size*Layout.phdrSize⟩,⟨e.header.shoff.val,e.sections.size*Layout.shdrSize⟩,
    rows e.sections.size (sectionAt e),
    rows e.phdrs.size (programRow little (plannedPrograms e) e.header.phoff.val Layout.phdrSize)⟩

theorem original_tables (e : ElfFile) (h : ElectedGeometry e) :
    projected e = .ok (electedView e) := by
  have r := readTables e.header.write (encodedFileSize e) (plannedPrograms e) (plannedSections e) little h.format
  obtain ⟨po,so,pn,sn,ps,ss⟩ := h.counts
  dsimp only at r po so pn sn ps ss
  rw [po,so,pn,sn,ps,ss] at r
  exact r h.headerFits h.type (phdr_end_le_encodedFileSize e) (shdr_end_le_encodedFileSize e)
    rfl rfl h.names h.version h.ehsize h.windows h.strings

theorem elected (page : Option Nat) (src : ByteArray) (e edited : ElfFile) :
    let base := placed src e edited
    let t := syncDtStrszInFile base
    lostMappings e base = none → layoutAlreadyValid t = true →
    (∀ ds, base.dynstr = some ds → ds.bytes.size < UInt64.size) →
    t.spliceRegionsDisjoint → ElectedGeometry t →
    view (encodeEditWith page e edited (some src)) = .ok (electedView t) := by
  intro base t mask fits width separate geometry
  exact (fresh_view page src e edited mask fits width separate geometry.toHeaderGeometry).trans (original_tables t geometry)
end FirstStage
#print axioms FirstStage.elected
