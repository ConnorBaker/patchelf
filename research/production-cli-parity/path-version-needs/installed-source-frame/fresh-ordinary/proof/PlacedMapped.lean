import MappedWire
import MovedHeaders
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder Patchelf.Elf.Writer VersionSupport
namespace Patchelf.Research.MappedWire

abbrev phtWire (t : ElfFile) := writeArray ProgramHeader.write t.phdrs
def electedWorlds (b : ByteArray) := do
  let v ← view b
  phtWorlds v (fun i => v.format.field b v.format.program (v.phBase i)) .both

structure SectionWindow (t : ElfFile) (s : Span) (data : ByteArray) where
  i : Fin t.sections.size
  place : s = ⟨t.sections[i].offset.val,t.sections[i].encodedSize⟩
  content : data = t.sections[i].writeContent
  file : t.sections[i].type ≠ Layout.ShType.SHT_NOBITS
  active : t.sections[i].type ≠ Layout.ShType.SHT_NULL

theorem SectionWindow.exact (h : SectionWindow t s data) (coherent : t.dynStrszCoherent)
    (apart : t.spliceRegionsDisjoint) :
    s.pos+s.len ≤ (encodeBody t).size ∧ s.bytes (encodeBody t) = data := by
  rw [h.place,encodeBody_size_eq]
  exact ⟨section_end_le_encodedFileSize t h.i h.i.isLt h.file h.active,by
    rw [MovedHeaders.normalized t coherent apart]
    refine Eq.trans ?_ h.content.symm
    exact extract_encode_eq_section_writeContent t (syncDtStrszInFile_eq_id t coherent)
      (layoutAlreadyValid_of_spliceRegionsDisjoint t apart) apart h.i h.i.isLt h.file h.active⟩

theorem placed_role (t : ElfFile) (v : View) (coherent : t.dynStrszCoherent) (apart : t.spliceRegionsDisjoint)
    (fields : MovedHeaders.HeaderFields t) (parsed : MovedHeaders.projected t = .ok v)
    (base : v.pht = ⟨t.header.phoff.val,t.phdrs.size*Layout.phdrSize⟩)
    (width : v.segments.size*v.format.program.size ≤ v.pht.len)
    (planned : phtWorlds v (ph v (phtWire t)) .both = .ok worlds)
    (p : Plan v (phtWire t) layers) (d : SectionWindow t p.dynamic p.dynBytes)
    (s : SectionWindow t p.pool p.poolBytes) (origin : pos = v.pht.pos) :
    electedWorlds (encodeBody t) = .ok worlds ∧
    (do let w ← view (encodeBody t); w.mappedStringTable (encodeBody t) layers pos) =
      .ok (p.rows,p.addr,p.poolBytes) := by
  have head := (MovedHeaders.view_projected t coherent apart fields).trans parsed
  have fit : v.pht.pos+v.pht.len ≤ (encodeBody t).size := by
    rw [base,encodeBody_size_eq]; exact phdr_end_le_encodedFileSize t
  have raw : v.pht.bytes (encodeBody t) = phtWire t := by
    rw [base]; exact (MovedHeaders.headers t coherent apart).2.1
  have phases := (elections v _ _ (ph_fields v _ _ fit width raw)).1.trans planned
  have dyn := d.exact coherent apart
  have pool := s.exact coherent apart
  refine ⟨by simpa [electedWorlds,head,Bind.bind,Except.bind] using phases,?_⟩
  simpa only [origin,head,Bind.bind,Except.bind] using reopen v _ _ p head fit width raw dyn.1 dyn.2 pool.1 pool.2
end Patchelf.Research.MappedWire
#print axioms Patchelf.Research.MappedWire.placed_role
