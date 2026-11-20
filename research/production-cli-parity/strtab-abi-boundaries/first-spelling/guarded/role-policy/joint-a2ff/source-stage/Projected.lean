import EmittedWindow
import TableProjection
open Patchelf.Elf Patchelf.Elf.Encoder Patchelf.Elf.Writer Patchelf.Elf.ClassView
namespace FirstStage

/-- Coherence between the original-input layout's header words and its planned
    table coordinates. It does not parse any emitted file. -/
structure HeaderGeometry (e : ElfFile) : Prop where
  format : identify e.header.write = .ok ⟨true,false⟩
  counts : let f := Format.mk true false
           let at_ := f.field e.header.write f.header 0
           at_ .phoff = e.header.phoff.val ∧ at_ .shoff = e.header.shoff.val ∧
           at_ .phnum = e.phdrs.size ∧ at_ .shnum = e.sections.size ∧
           at_ .phentsize = Layout.phdrSize ∧ at_ .shentsize = Layout.shdrSize

def projected (t : ElfFile) :=
  viewRows t.header.write (writeArray ProgramHeader.write t.phdrs)
    (writeArray SectionHeader.write (t.sections.map toShdr)) (encodedFileSize t)
    t.header.phoff.val t.header.shoff.val

theorem fresh_view (page : Option Nat) (src : ByteArray) (e edited : ElfFile) :
    let base := placed src e edited
    let t := syncDtStrszInFile base
    lostMappings e base = none → layoutAlreadyValid t = true →
    (∀ ds, base.dynstr = some ds → ds.bytes.size < UInt64.size) →
    t.spliceRegionsDisjoint → HeaderGeometry t →
    view (encodeEditWith page e edited (some src)) = projected t := by
  intro base t mask fits width sep header
  have stable := syncDtStrszInFile_eq_id t (syncDtStrszInFile_establishes_dynStrszCoherent base width)
  have normal : encode base = encode t := by simp [encode_eq, stable, t]
  rw [direct_bytes page src e edited mask fits,normal]
  have size : (encode t).size = encodedFileSize t := by
    simp [encode_eq,stable,prepLayoutForEncode,prepLayoutForEncodeWith,fits,encodeBody_size_eq]
  obtain ⟨po,so,pn,sn,ps,ss⟩ := header.counts
  exact viewEncodedRows _ _ _ _ _ _ _ _ _ _ _ _ size
    (extract_encode_eq_header_write _ stable fits sep) header.format (by decide)
    (encodedFileSize_ge_ehdr t) (extract_encode_eq_phdrs_writer _ stable fits sep)
    (extract_encode_eq_shdrs_writer _ stable fits sep) po so pn sn ps ss (by decide) (by decide)
end FirstStage
#print axioms FirstStage.fresh_view
