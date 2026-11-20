import MovedPool
import TableProjection
open Patchelf.Elf Patchelf.Elf.Encoder Patchelf.Elf.Writer Patchelf.Elf.ClassView
namespace VersionSupport.MovedHeaders

theorem normalized (t : ElfFile) (coherent : t.dynStrszCoherent) (apart : t.spliceRegionsDisjoint) :
    encodeBody t = encode t := by
  simp only [encode_eq,syncDtStrszInFile_eq_id t coherent,
    prepLayoutForEncode_of_layoutAlreadyValid (layoutAlreadyValid_of_spliceRegionsDisjoint t apart)]

theorem headers (t : ElfFile) (coherent : t.dynStrszCoherent) (apart : t.spliceRegionsDisjoint) :
    (encodeBody t).extract 0 64 = t.header.write ∧
    (encodeBody t).extract t.header.phoff.val (t.header.phoff.val+t.phdrs.size*Layout.phdrSize) =
      writeArray ProgramHeader.write t.phdrs ∧
    (encodeBody t).extract t.header.shoff.val (t.header.shoff.val+t.sections.size*Layout.shdrSize) =
      writeArray SectionHeader.write (t.sections.map toShdr) := by
  rw [normalized t coherent apart]
  have sync := syncDtStrszInFile_eq_id t coherent
  have fits := layoutAlreadyValid_of_spliceRegionsDisjoint t apart
  exact ⟨extract_encode_eq_header_write t sync fits apart,extract_encode_eq_phdrs_writer t sync fits apart,
    extract_encode_eq_shdrs_writer t sync fits apart⟩

abbrev projected (t : ElfFile) := viewRows t.header.write (writeArray ProgramHeader.write t.phdrs)
  (writeArray SectionHeader.write (t.sections.map toShdr)) (encodedFileSize t) t.header.phoff.val t.header.shoff.val

def HeaderFields (t : ElfFile) : Prop :=
  let f := Format.mk true false
  let get := f.field t.header.write f.header 0
  identify t.header.write = .ok f ∧ get .phoff = t.header.phoff.val ∧ get .shoff = t.header.shoff.val ∧
  get .phnum = t.phdrs.size ∧ get .shnum = t.sections.size ∧
  get .phentsize = Layout.phdrSize ∧ get .shentsize = Layout.shdrSize

theorem view_projected (t : ElfFile) (coherent : t.dynStrszCoherent) (apart : t.spliceRegionsDisjoint)
    (fields : HeaderFields t) : view (encodeBody t) = projected t := by
  obtain ⟨head,prog,sects⟩ := headers t coherent apart
  obtain ⟨fmt,po,so,pn,sn,ps,ss⟩ := fields
  exact viewEncodedRows _ _ _ _ _ _ _ _ _ _ _ _ (encodeBody_size_eq t) head fmt (by decide)
    (encodedFileSize_ge_ehdr t) prog sects po so pn sn ps ss (by decide) (by decide)
end VersionSupport.MovedHeaders
#print axioms VersionSupport.MovedHeaders.view_projected
