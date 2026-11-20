import LocalReloc
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder Patchelf.CLI
namespace FirstStage
theorem emittedKind (page : Option Nat) (src : ByteArray) (e edit : ElfFile) (r : Direct src e edit) :
    let t := syncDtStrszInFile (placed src e edit); let v := electedView t
    let out := encodeEditWith page e edit (some src)
    ∀ i < v.segments.size, little.field out little.program (v.phBase i) .kind = plannedProgram t i .kind := by
  intro t v out i hi
  have stable := syncDtStrszInFile_eq_id t (syncDtStrszInFile_establishes_dynStrszCoherent _ r.width)
  have phdr := extract_encode_eq_phdrs_writer t stable r.fits r.separate
  have bound : i < t.phdrs.size := by simpa [v,electedView,rows] using hi
  have within : i*Layout.phdrSize + little.program.size ≤ t.phdrs.size*Layout.phdrSize := by
    change i*56+56 ≤ t.phdrs.size*56; omega
  change little.field out little.program (t.header.phoff.val+i*Layout.phdrSize) .kind = _
  have encoded : out = encode t := (direct_bytes page src e edit r.mask r.fits).trans (by change encode (placed src e edit) = encode t; simp only [encode_eq,stable]; rfl)
  rw [encoded,fieldExtract _ _ _ _ _ _ _ within,phdr]
  rfl

end FirstStage
