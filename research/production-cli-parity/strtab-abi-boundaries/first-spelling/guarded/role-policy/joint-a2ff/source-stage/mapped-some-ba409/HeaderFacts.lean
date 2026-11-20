import CompleteRows
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder FirstStage
namespace ChangedRole

theorem headerFacts (pg : Option Nat) (src : ByteArray) (e edited : ElfFile) (r : Direct src e edited) :
    let base := placed src e edited
    let t := syncDtStrszInFile base
    let out := encodeEditWith pg e edited (some src)
    identify (out.extract 0 16) = .ok little ∧ 64 ≤ out.size ∧
    ∀ k, little.field out little.header 0 k = headerWord t k := by
    intro base t out
    have stable := syncDtStrszInFile_eq_id t (syncDtStrszInFile_establishes_dynStrszCoherent base r.width)
    have normal : out = encode t := (direct_bytes pg src e edited r.mask r.fits).trans
      (by change encode base = encode t; simp only [encode_eq,stable]; rfl)
    have head := extract_encode_eq_header_write t stable r.fits r.separate
    change (encode t).extract 0 64 = t.header.write at head
    rw [←normal] at head
    have id : identify (out.extract 0 16) = .ok little := by
      rw [← show (out.extract 0 64).extract 0 16 = out.extract 0 16 by rw [ByteArray.extract_extract]; rfl,head,DormantFrame.identify_prefix]
      exact r.geometry.format
    have field (k) : little.field out little.header 0 k = headerWord t k := by
      rw [show little.field out little.header 0 k = little.field (out.extract 0 64) little.header 0 k from fieldExtract little out little.header 0 64 0 k (by decide),head]; rfl
    have size : 64 ≤ out.size := by
      rw [normal,encode_eq]; exact encodeBody_size_ge_ehdr _
    exact ⟨id,size,field⟩

end ChangedRole
